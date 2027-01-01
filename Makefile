PYTHON ?= python3
JOBS ?= 4

.PHONY: help check extended integer paper source figures lean history
help:
	@printf '%s\n' 'check      Standard-library tests and checksums' \
		'extended   Walk, series and precision checks with uv' \
		'integer    Recompute 225 integer traces with a C++17 compiler' \
		'paper      Typeset the preprint into build/paper/main.pdf' \
		'source     Build the source-only ZIP into build/ising-source.zip' \
		'figures    Regenerate the three numerical figures in build/numerics/figures' \
		'lean       Replay 652 Lean modules and check their dependencies' \
		'history    Assemble early experiments in build/history'

check:
	$(PYTHON) scripts/check.py

extended:
	$(PYTHON) scripts/check.py --extended

integer:
	$(PYTHON) scripts/check.py --integer

paper:
	mkdir -p build/paper
	cd manuscript && latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir=../build/paper main.tex

source:
	$(PYTHON) scripts/export.py source

figures:
	$(PYTHON) scripts/export.py figures

lean:
	cd proofs/lean && lake exe cache get
	cd proofs && $(PYTHON) -u research/field/verify.py --jobs $(JOBS)
	cd proofs && $(PYTHON) -u research/field/check_closure.py

history:
	$(PYTHON) scripts/export.py history
