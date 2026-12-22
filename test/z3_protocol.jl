module Z3ProtocolTests
using Test, XCSP3
import z3_jll

# Separate input and output make partial replies deterministic without racing a timer.
struct Session <: Base.AbstractPipe
    input::IOBuffer
    output::IOBuffer
end
Session(reply) = Session(IOBuffer(reply), IOBuffer())
Base.pipe_reader(s::Session) = s.input
Base.pipe_writer(s::Session) = s.output

@testset "Z3 reply framing and failure propagation" begin
    ext = Base.get_extension(XCSP3, :XCSP3Z3Ext)
    query(s) = ext._stream_integer_query(s, "", String[], 1000, 100, :decision, "")
    for (reason, status) in (("timeout", :time_limit), ("resource limits", :resource_limit),
                             ("incomplete", :unknown))
        session = Session("unknown\n(:reason-unknown \"$reason\")\n$(ext._REPLY_END)\n")
        @test query(session) == (; status, values=nothing)
        @test occursin("(get-info :reason-unknown)", String(take!(session.output)))
    end
    @test_throws EOFError query(Session("unknown\npartial\n"))
    @test_throws "unexpected Z3 response" query(Session("invalid\n"))
    # A legal echo before check-sat intentionally breaks the expected reply order.
    script = "(echo \"unexpected\")\n"
    @test_throws "unexpected Z3 response" XCSP3._affine_integer_query(script, String[], 1000, 100, :decision)
    @test_throws "unexpected Z3 response" XCSP3._with_affine_integer_query(time_ns(), 30, 100) do run
        run(script)
    end
end
end
