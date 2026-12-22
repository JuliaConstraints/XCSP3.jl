using Documenter, XCSP3

makedocs(;
    root = @__DIR__,
    sitename = "XCSP3.jl",
    remotes = nothing,
    format = Documenter.HTML(prettyurls = false, edit_link = nothing, repolink = nothing),
    pages = ["Model exchange" => "index.md", "Coverage and performance" => "coverage.md",
        "Optional interfaces" => "extensions.md", "Public API" => "api.md"],
)
