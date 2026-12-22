# XCSP3

[![Build Status](https://github.com/JuliaConstraints/XCSP3.jl/actions/workflows/CI.yml/badge.svg?branch=main)](https://github.com/JuliaConstraints/XCSP3.jl/actions/workflows/CI.yml?query=branch%3Amain)
[![Coverage](https://codecov.io/gh/JuliaConstraints/XCSP3.jl/branch/main/graph/badge.svg)](https://codecov.io/gh/JuliaConstraints/XCSP3.jl)
[![Aqua](https://raw.githubusercontent.com/JuliaTesting/Aqua.jl/master/badge.svg)](https://github.com/JuliaTesting/Aqua.jl)

[XCSP3](https://xcsp.org/) is an XML format for exchanging constraint satisfaction
and optimization problems. It describes the variables, their domains, the constraints
they must satisfy and, when applicable, the objective to minimize or maximize.

**XCSP3.jl** lets you read and write XCSP3 instances in Julia and check solutions
without installing a solver. See the [Julia Constraints documentation](https://juliaconstraints.github.io/dev/)
for examples and optional integrations with JuMP and MathOptInterface.
