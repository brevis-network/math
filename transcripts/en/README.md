# Research conversations on discrete logarithms

[中文原文](../README.md)

These are English translations of three redacted research conversations. The first begins with the choice of a research direction. The other two cover projects pursued in parallel. Each transcript follows the original message order and can be read on its own.

| Transcript | Research questions | Where to start |
|---|---|---|
| [01 Discrete logarithms in finite fields via lattice Gaussian sums](01-lattice-gaussian-sums.md) | How can we avoid relying on smooth relations? How does a space constraint change the time bound? | [First progress report](01-lattice-gaussian-sums.md#first-progress-report) · [Revised results and scope of verification](01-lattice-gaussian-sums.md#revised-results-and-scope-of-verification) |
| [02 Discrete logarithms in the multiplicative groups of finite fields of characteristic two](02-polytime-bin.md) | How can we verify correctness and polynomial running time separately? | [Candidate algorithm and correctness](02-polytime-bin.md#candidate-algorithm-and-correctness) · [Formal verification of polynomial time](02-polytime-bin.md#formal-verification-of-polynomial-time) |
| [03 Elliptic curve discrete logarithms over general finite fields](03-ecdlp.md) | How does progress on general curves compare with progress on special families? | [First research draft](03-ecdlp.md#first-research-draft) · [Further derivations](03-ecdlp.md#further-derivations) · [Supersingular curves in characteristic two](03-ecdlp.md#exploring-supersingular-curves-in-characteristic-two) |

## Reading the transcripts

- Messages are labeled **User** or **Codex**. The research sessions used GPT-6.3 Astra. Each transcript has its own clock, starting when the user first set the research goal. Times are given in hours, minutes, and seconds and include waits and pauses.
- Expand **Show progress updates** to read consecutive updates. The translations preserve the sense of the original prompts, including mistakes and subsequent corrections. The transcripts cover only the three main conversations. They omit subagent conversations, tool output, and later sessions.
- Each report describes the version under discussion at the time. A proposed proof, a derivation on paper, a theorem checked in Lean, and a finite set of test cases each establish different things. To evaluate a claim, consult the corresponding version of the paper, the formal theorem statements, and the experimental records. References to checks in the logs do not imply independent peer review.

## Editorial notes

The public edition removes personal and account information, calendar dates and clock times, session and commit identifiers, local paths, project links, and private submission details. Some unrelated client troubleshooting and administrative exchanges have also been omitted. The brackets 〔 〕 mark editorial notes, some omissions, or descriptions of the original attachments. Titles, reading guides, section headings, and navigation were added during editing. The original formulas are preserved with standardized Markdown math delimiters.

The local attachments, programs, and interactive figures mentioned in the conversations are not distributed with these transcripts. Readers may still be able to infer the author’s identity by comparing the research with publicly available papers.
