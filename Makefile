# Thin wrapper around the Makefile that `rocq makefile` generates from _CoqProject.
# Usage: make                      build every file
#        make theories/Progress.vo build one file and its dependencies
#        make clean
# To check the proofs, run ./check.sh, which also checks for axioms and Admitted.

all: Makefile.rocq
	+$(MAKE) -f Makefile.rocq all

clean: Makefile.rocq
	+$(MAKE) -f Makefile.rocq cleanall
	rm -f Makefile.rocq Makefile.rocq.conf

Makefile.rocq: _CoqProject
	rocq makefile --no-rocq-package-warning -f _CoqProject -o Makefile.rocq

_CoqProject Makefile: ;

%: Makefile.rocq
	+$(MAKE) -f Makefile.rocq $@

.PHONY: all clean
