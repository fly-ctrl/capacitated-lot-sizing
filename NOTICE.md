# Authorship, scope and third-party notices

**AI-authored by OpenAI Codex**  
**Pengfei Lian (fly-ctrl)**  
Project Organizer and Repository Maintainer

OpenAI Codex carried out the mathematical investigation, proof development, software, tests, literature review, experiments, internal audit and writing. The organizer set the project direction and manages the repository. No human derivation, verification or independent peer review is attributed to the organizer.

## Terms

See [licensing, attribution and exceptions](LICENSE.md) and the [citation](CITATION.bib).

## Sources and dependencies

- The comparison implementations in [experiments/legacy](experiments/legacy/) come from earlier work in this research project. The [background note](review/ORIGINS.md) records the relationship to the paper and to earlier methods. Third-party research papers are cited, not redistributed here.
- The three vector illustrations in [paper/assets](paper/assets/) use embedded subsets of Bitstream Vera from ReportLab. Keep the [Vera copyright and license text](paper/assets/bitstream-vera-license.txt) with those assets. The main PDF also uses fonts supplied by the TeX installation, including Latin Modern and AMS symbols. Font notices and terms remain those of their respective providers.
- The Lean compiler and Mathlib are external. The [lockfile](lean/lake-manifest.json) identifies the expected dependencies. Dependency sources, caches and toolchains are excluded from the repository archives. Preparing the toolchain is separate from proof replay.
- The numerical solvers and deterministic verification scripts use Python's standard library or C++20. Optional figure and page checks have the dependencies listed in the [reproduction guide](REPRODUCING.md). The generated measurements concern synthetic inputs.
