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
WORKDIR /workdir
CMD ["./check.sh"]

FROM check AS dev
RUN opam update && opam install -y vsrocq-language-server && opam clean -a -c -s --logs
