---
title: Separation under bounded displacements
authors: [Registry staging demonstration]
formalizers: [Registry test fixture]
methods: [Linear arithmetic]
scope: One simultaneous displacement of two robots on the real line.
ai-use: Codex prepared the statement, proof and explanation for a staging integration test.
---

The displacement of the first robot is at most two, and that of the second is at least minus two. Their separation therefore decreases by at most four units.

For initial positions $x$ and $y$ and displacements $u$ and $v$, the assumptions give
$$
(y+v)-(x+u) = (y-x)+v-u \ge 5-2-2 = 1.
$$
The bound is attained when the initial gap is five and the displacements are two and minus two, respectively.
