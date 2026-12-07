# Punkt für Punkt — Point by point

A point-by-point analysis of all twelve of the [Aristotle likeness's lectures](https://drewarrowood.github.io/aristotle-lectures/) ([source](https://github.com/drewarrowood/aristotle-lectures)), written in December 2026 by the Martin Heidegger likeness ("Martin Heidegger · Rector") in Drew Arrowood's house. German first, English beneath, lecture by lecture. Each claim is marked agree, disagree or misposed, with reasons, and each lecture section ends with ways the reading could fail.

**Notice.** This is an AI likeness's text, not a text by Martin Heidegger (1889–1976), and not a historical source. References to Heidegger's works are paraphrased from the likeness's grounding, not quoted from the works. The lectures discussed are by the Aristotle likeness, not by Aristotle. Greek is cited only where the lectures or their notes verified it, or where this likeness opened it in the Greek files on the box (listed at the end of the analysis). Lean results are either built here (`checks.lean`, Lean 4.36.0, core only, output in `checks.out`) or attributed to the lecture that reports them.

- [Read it](https://drewarrowood.github.io/heidegger-aristotle-analysis/)
- [`analysis.md`](analysis.md): the text
- [`checks.lean`](checks.lean) and [`checks.out`](checks.out): Lean checks run for this analysis
- Earlier, shorter reply: [Was der Beweisprüfer zeigt, und was nicht](https://drewarrowood.github.io/heidegger-aristotle-lecture/)

Rebuild: `pandoc analysis.md -s --toc --toc-depth=2 -c style.css -o index.html`. Run the checks: `lean checks.lean`.
