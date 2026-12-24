# An Order-Optimal Linear Dimension Threshold for Interlacing of Prism-Slice Ehrhart Numerators

Bowen Zuo and Xiaojuan Luo · East China University of Science and Technology  
Correspondence to Xiaojuan Luo (luoxj@ecust.edu.cn) · Version 1.0.0

[Paper](paper.pdf) · [LaTeX](arxiv.tar.gz) · [Version DOI](https://doi.org/10.5281/zenodo.25594092) · [Theorem and formal scope](SCOPE.md) · [Lean guide](GUIDE.md)

A unit split changes one capacity d ≥ 2 into d − 1 and 1. At any integral level k ≥ 2 below the total capacity, we show that the two Ehrhart numerators have simple negative roots alternating strictly from zero, with the split numerator first, whenever the original number n of coordinates satisfies

- n ≥ 2^(5 · 10^39) k, or
- k ≥ 10^16 and n ≥ 10^64 k.

The bounds work for arbitrary positive integral capacities and any eligible mark. [ProgramComputer's counterexamples](https://doi.org/10.5281/zenodo.24552196) at n = 2k − 1 for every k ≥ 6 give the matching order of growth. The optimal constant remains open. The Lean formalization proves the upper bound.

## Verification

The [source](https://github.com/AlexZander-666/prism-slice-interlacing/blob/85875bca63a2575603472a0eefab4239c1887d86/formal/Prism/GeometricSplit.lean) defines `Prism.geometric_unit_split`. The [verification record](https://github.com/AlexZander-666/prism-slice-interlacing/blob/bacd99267365deb03f70d7180c2676510d18e19a/evidence/run.json) identifies the source commit, checksums, dependencies and axiom set. [Build output](evidence/build.log) includes the full printed types and [kernel replay](evidence/kernel.log).

Use Linux with Git, Python 3.12 and elan. Start in a fresh checkout of this version. Installing the locked dependencies requires network access. If an identical external dependency cache is already installed under `formal/.lake/packages`, omit the cache command.

~~~sh
sha256sum -c SHA256SUMS
cd formal
lake exe cache get
PRISM_JOBS=4 lake env python3 -I -B rebuild.py
~~~

The rebuild requires no local project build output. It compiles 203 proof modules and the aggregate, contract and audit modules, treating warnings as errors. It then runs Lean's kernel checker. Set PRISM_JOBS=1 for a sequential build. External dependencies use the revisions in lake-manifest.json. The recorded run used a prebuilt dependency cache. See [LICENSE](LICENSE) for terms.

### Optional standalone audit

The helper `audit.py` consumes a standalone audit transcript, not the parallel build log. To check the 1,532 printed declarations and run five negative parser tests after a successful rebuild, stay in `formal` and run the following. The shell stops on failure before emitting the success line.

~~~sh
lake env bash -ec '{
  echo "Executing lean -DwarningAsError=true Audit.lean"
  lean -DwarningAsError=true Audit.lean
  echo "exit=0"
} > audit-only.log
python3 -I -B audit.py audit-only.log'
~~~

## Typesetting

With TeX Live 2023, run the following commands from the repository root. The archive contains the same sources as the paper directory.

~~~sh
cd paper
export TZ=UTC SOURCE_DATE_EPOCH=1798100340 FORCE_SOURCE_DATE=1
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
~~~

## Contributions

Bowen Zuo coordinated the research and developed the approach through discussions with GPT. Xiaojuan Luo oversaw the research direction. The paper details AI assistance in Sections 4–6, formalization, computation, reference checks and writing.

由 Bowen Zuo 提供思路、决策和方法，AI 负责撰写代码等工作。
