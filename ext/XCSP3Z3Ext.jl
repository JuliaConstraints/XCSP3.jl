module XCSP3Z3Ext

import XCSP3
import z3_jll

function _query(script, symbols, milliseconds, max_steps, mode, logic, tactic, cost)
    iszero(max_steps) && return (; status = :resource_limit, values = nothing)
    limit = min(max_steps, typemax(Int32))
    optimize = mode in (:minimize, :maximize)
    return open(`$(z3_jll.z3()) -in -smt2`, "r+") do process
        println(process, "(set-option :timeout ", milliseconds, ')')
        println(process, "(set-option :rlimit ", limit, ')')
        println(process, "(set-logic ", logic, ')')
        print(process, script)
        if optimize
            println(process, '(', mode, ' ', cost, ')')
        end
        if isnothing(tactic)
            println(process, "(check-sat)")
        else
            println(process, "(check-sat-using ", tactic, ')')
        end
        flush(process)
        answer = strip(readline(process))
        if answer == "sat" && !isempty(symbols)
            optimize && println(process, "(get-objectives)")
            println(process, "(get-value (", join(symbols, ' '), "))")
        elseif answer == "unknown"
            println(process, "(get-info :reason-unknown)")
        end
        # EOF ends this one-shot session after all requests have been sent.
        # Flushing after (exit) can race Z3 closing its input pipe.
        close(process.in)
        details = strip(read(process, String))
        if answer == "sat"
            startswith(details, "(error") && error("Z3 failed to extract an exact XCSP3 model: $details")
            return (; status = :feasible, values = isempty(symbols) ? nothing : details)
        elseif answer == "unsat"
            return (; status = :infeasible, values = nothing)
        elseif answer == "unknown"
            status = occursin("timeout", details) ? :time_limit :
                occursin("resource", details) ? :resource_limit : :unknown
            return (; status, values = nothing)
        end
        error("unexpected Z3 response for XCSP3 model: $answer")
    end
end

function XCSP3._polynomial_query(script, symbols, milliseconds, max_steps, mode)
    if mode === :quantified_path
        tactic = "(then simplify (using-params qe :qe-nonlinear true) smt)"
        return _query(script, symbols, milliseconds, max_steps, mode, "NRA", tactic, XCSP3._POLYNOMIAL_COST)
    end
    tactic = mode in (:minimize, :maximize) ? nothing : "qfnra-nlsat"
    return _query(script, symbols, milliseconds, max_steps, mode, "QF_NRA", tactic, XCSP3._POLYNOMIAL_COST)
end

function XCSP3._affine_integer_query(script, symbols, milliseconds, max_steps, mode;
    quantified=false, nonlinear=false, cost=XCSP3._AFFINE_INTEGER_COST)
    theory = nonlinear ? "NIA" : "LIA"
    logic = quantified ? theory : "QF_" * theory
    return _query(script, symbols, milliseconds, max_steps, mode, logic, nothing, cost)
end

const _REPLY_END = "xcsp3_z3_reply_end"

function _framed_reply(process)
    println(process, "(echo \"", _REPLY_END, "\")")
    flush(process)
    lines = String[]
    while !eof(process)
        line = strip(readline(process))
        line in (_REPLY_END, "\"" * _REPLY_END * "\"") && return join(lines, '\n')
        startswith(line, "(error") && error("Z3 failed to return an exact XCSP3 model: $line")
        push!(lines, line)
    end
    throw(EOFError())
end

function _stream_integer_query(process, script, symbols, milliseconds, max_steps, mode, cost)
    println(process, "(set-option :timeout ", milliseconds, ')')
    println(process, "(set-option :rlimit ", min(max_steps, typemax(Int32)), ')')
    println(process, "(set-logic QF_LIA)")
    print(process, script)
    optimize = mode in (:minimize, :maximize)
    optimize && println(process, '(', mode, ' ', cost, ')')
    println(process, "(check-sat)")
    flush(process)
    eof(process) && throw(EOFError())
    answer = strip(readline(process))
    if answer == "sat"
        isempty(symbols) && return (; status = :feasible, values = nothing)
        optimize && println(process, "(get-objectives)")
        println(process, "(get-value (", join(symbols, ' '), "))")
        return (; status = :feasible, values = _framed_reply(process))
    elseif answer == "unsat"
        return (; status = :infeasible, values = nothing)
    elseif answer == "unknown"
        println(process, "(get-info :reason-unknown)")
        details = _framed_reply(process)
        status = occursin("timeout", details) ? :time_limit :
            occursin("resource", details) ? :resource_limit : :unknown
        return (; status, values = nothing)
    end
    error("unexpected Z3 response for XCSP3 model: $answer")
end

function XCSP3._with_affine_integer_query(f, started, seconds, max_steps)
    expired_query(_; kwargs...) = (; status = :time_limit, values = nothing)
    remaining = seconds - (time_ns() - started) / 1e9
    remaining > 0 || return f(expired_query)
    process = open(`$(z3_jll.z3()) -in -smt2`, "r+")
    expired = Ref(false)
    # Each query also retains the native Int32 millisecond cap. Only two finite
    # scalar queries use this runner, so their combined maximum bounds the timer.
    delay = clamp(seconds - (time_ns() - started) / 1e9, 0.0, 2.0 * typemax(Int32) / 1000)
    watchdog = Timer(delay) do _
        expired[] = true
        process_running(process) && kill(process, Base.SIGKILL)
    end
    ready = false
    function run(script; symbols = String[], mode = :decision, quantified = false,
        cost = XCSP3._AFFINE_INTEGER_COST)
        quantified && return XCSP3._smt_integer_run(script, started, seconds, max_steps;
            symbols, mode, quantified, cost)
        milliseconds = XCSP3._smt_integer_milliseconds(started, seconds)
        (expired[] || iszero(milliseconds)) && return (; status = :time_limit, values = nothing)
        try
            ready && println(process, "(reset)")
            ready = true
            return _stream_integer_query(process, script, symbols, milliseconds, max_steps, mode, cost)
        catch error
            expired[] && error isa Union{EOFError,Base.IOError} &&
                return (; status = :time_limit, values = nothing)
            rethrow()
        end
    end
    completed = false
    try
        result = f(run)
        completed = true
        return result
    finally
        try
            !completed && process_running(process) && kill(process, Base.SIGKILL)
            isopen(process.in) && close(process.in)
        finally
            try
                wait(process)
            finally
                close(watchdog)
                close(process)
            end
        end
    end
end

end
