# check=skip=FromPlatformFlagConstDisallowed
# Pinned Rocq toolchain for checking the proofs in this repository.
#
# Two stages, so the Rocq version is pinned in one place:
#   check  the official Rocq image, pinned by digest; enough to run check.sh.
#          CI and the Quick start use it.
#   dev    adds the language server for the VsRocq VS Code extension;
#          the devcontainer uses it.
#
# The official Rocq images are linux/amd64 only (on Apple Silicon, Docker
# Desktop runs them under emulation).
#
# Check all proofs:
#   docker build --platform linux/amd64 --target check -t minilang-rocq .
#   docker run --rm --platform linux/amd64 -v "$PWD":/workdir minilang-rocq
FROM --platform=linux/amd64 rocq/rocq-prover:9.3.1@sha256:7040d7895affeebbfcce685391f0117d9be590f732410da7fd750b7739e2eb96 AS check
# memprof-limits is an optional dependency of rocq-runtime and a required one
# of vsrocq-language-server, so installing it recompiles Rocq. Doing that here
# rather than in `dev` gives both stages the same Rocq build, so each accepts
# the other's .vo files. No `opam update`: the package list that ships with
# the image keeps Rocq at the pinned version.
RUN opam install -y memprof-limits && opam clean -a -c -s --logs
WORKDIR /workdir
CMD ["./check.sh"]

# The digest test fails the build if installing the language server
# recompiled Rocq after all (say, through a new optional dependency).
FROM check AS dev
RUN prelude="$(opam exec -- rocq c -where)/theories/Init/Prelude.vo" \
 && before="$(sha256sum "$prelude")" \
 && opam install -y vsrocq-language-server \
 && test "$before" = "$(sha256sum "$prelude")" \
 && opam clean -a -c -s --logs
