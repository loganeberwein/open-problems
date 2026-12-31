# Non-mathematics passages for review

Each passage is copied verbatim from the file and line range shown (line numbers as of this commit). After each passage is one line saying what it claims and what it depends on. Nothing here was edited except where tasks (1) AI-use wording and (2) the #1139 fixes required it.


## Paper: clique factors (`papers/clique-factors/paper.tex`)

**papers/clique-factors/paper.tex:18-21**

```text
\title{Degree sequences and clique factors: two deficient vertices for all $r$,\\
and the Balogh--Kostochka--Treglown conjecture for $m\le3$}
\author{Logan Eberwein\\ Independent Researcher\\ ORCID 0009-0004-5650-9313}
\date{December 2026}
```

*What it claims and depends on:* Title, author, ORCID, date. Claims: authorship and the December 2026 date.

**papers/clique-factors/paper.tex:26-35**

```text
\begin{abstract}
Balogh, Kostochka and Treglown conjectured that a graph on $rm$ vertices whose sorted
degrees satisfy $d_i\ge (r-2)m+i$ for $i<m$ and $d_{m+1}\ge (r-1)m$ has a $K_r$-factor.
We prove it when at most two vertices have degree below $(r-1)m$, for every $r\ge2$ and
$m\ge1$, and we prove the full conjecture for $m\le3$ and every $r\ge2$. For $r=4$ the bound
on $d_1$ cannot be lowered when $m\ge2$. We also prove the conjecture for $r=4$ when the
graph has an independent set of size $m$. The case $r=3$, used for the last result, is a
theorem of Li and Zhang; we include a proof, following theirs, because it is part of the
machine-checked chain. All theorems are verified in Lean~4 with Mathlib.
\end{abstract}
```

*What it claims and depends on:* Abstract. Claims what is proved and how the Lean check is described; depends on the Lean project and on the cited Li-Zhang preprint.

**papers/clique-factors/paper.tex:50-71**

```text
Balogh, Kostochka and Treglown \cite{BKT} conjectured that $\mathrm{BKT}(r,m)$ implies a
$K_r$-factor. An asymptotic degree-sequence version is due to Treglown \cite{T}; see also
\cite{HLT}. Li and Zhang \cite{LZ} proved the conjecture for $r=3$ in a directed form.
In \cite{BKT} it is shown that the conjecture holds under the extra assumption that no
vertex of low degree lies in a $K_{r+1}$, and constructions there show that each of the
bounds is sharp.

\paragraph{Results.}
\begin{itemize}[nosep]
\item \textbf{Two deficient vertices} (Theorem~\ref{thm:two}): for all $r\ge2$, $m\ge1$,
$\mathrm{BKT}(r,m)$ together with $d_3\ge (r-1)m$ implies a $K_r$-factor. We are not aware of
an earlier statement of this for all $r$; the case $r=3$ follows from Li and Zhang \cite{LZ}.
\item \textbf{The conjecture for $m\le3$} (Theorem~\ref{thm:mthree}): for every $r\ge2$ (for
$r=3$ this is a case of \cite{LZ}).
\item \textbf{Sharpness} (Theorem~\ref{thm:sharp}): for $r=4$ and $m\ge2$ the bound on
$d_1$ cannot be lowered; at $m=1$ it can.
\item \textbf{$r=4$ with a large independent set} (Theorem~\ref{thm:C}): if $G$ satisfies
$\mathrm{BKT}(4,m)$ and has an independent set of size $m$, then $G$ has a $K_4$-factor.
\item Sharpness examples for individual indices of $\mathrm{BKT}(4,m)$
(Section~\ref{sec:sharp}); the phenomenon itself is in \cite{BKT}.
\end{itemize}
The conjecture for $m\ge4$ is not settled here.
```

*What it claims and depends on:* Introduction, prior work and results. Claims what is known (Balogh-Kostochka-Treglown, Li-Zhang, Kierstead-Kostochka) and what is new, including the "not aware of an earlier statement" wording; depends on the literature search being complete.

**papers/clique-factors/paper.tex:616-621**

```text
\section{Verification}

The results are formalized in Lean~4 with Mathlib (project \texttt{clique-factors}, all
names in the namespace \texttt{CliqueFactors}). There is no \texttt{sorry}, no added axiom
and no \texttt{native\_decide}; \texttt{\#print axioms} reports only \texttt{propext},
\texttt{Classical.choice} and \texttt{Quot.sound}.
```

*What it claims and depends on:* Verification prose. Claims Lean version, axioms used and that nothing is assumed; depends on the repository state and on lean/axioms.txt.

**papers/clique-factors/paper.tex:648-653**

```text
\section*{Statement on AI use}

The proofs were found and checked with Claude Opus (Anthropic), and formalized in Lean with Claude Code; the text was drafted with Claude Sonnet. Problem selection, direction and all verification decisions are the author's. Claude is not an author.

The proof of Theorem~\ref{thm:LZ} is Li and Zhang's. The Lean statements are machine-checked;
this prose translation and the claims about prior work are not.
```

*What it claims and depends on:* AI-use statement. Says which tools did which part and that the author made the decisions.

**papers/clique-factors/paper.tex:655-671**

```text
\begin{thebibliography}{9}
\bibitem{BKT} J.~Balogh, A.~V.~Kostochka and A.~Treglown, \emph{On perfect packings in
dense graphs}, Electron.\ J.\ Combin.\ 20(1) (2013), P57. arXiv:1110.3490.
\bibitem{CH} K.~Corr\'adi and A.~Hajnal, \emph{On the maximal number of independent circuits
in a graph}, Acta Math.\ Acad.\ Sci.\ Hungar.\ 14 (1963), 423--439.
\bibitem{HS} A.~Hajnal and E.~Szemer\'edi, \emph{Proof of a conjecture of P.~Erd\H{o}s}, in:
Combinatorial Theory and its Applications, II, North-Holland, 1970, 601--623.
\bibitem{HLT} J.~Hyde, H.~Liu and A.~Treglown, \emph{A degree sequence Koml\'os theorem},
SIAM J.\ Discrete Math.\ 33 (2019).
\bibitem{KK} H.~A.~Kierstead and A.~V.~Kostochka, \emph{A short proof of the
Hajnal--Szemer\'edi theorem on equitable colouring}, Combin.\ Probab.\ Comput.\ 17 (2008),
265--270.
\bibitem{LZ} M.~Li and L.-P.~Zhang, \emph{The triangle case of the
Balogh--Kostochka--Treglown conjecture and a directed extension}, arXiv:2612.07708 (2026).
\bibitem{T} A.~Treglown, \emph{A degree sequence Hajnal--Szemer\'edi theorem},
arXiv:1412.1774.
\end{thebibliography}
```

*What it claims and depends on:* Bibliography. Credits sources; includes the Li-Zhang arXiv number 2612.07708, which the paper depends on for r = 3.


## Paper: degree-three hypergraphs (`papers/degree-three-hypergraphs/paper.tex`)

**papers/degree-three-hypergraphs/paper.tex:19-21**

```text
\title{Transversals in $5$-uniform hypergraphs of small degree}
\author{Logan Eberwein\\ Independent Researcher\\ ORCID 0009-0004-5650-9313}
\date{December 2026}
```

*What it claims and depends on:* Title block, author, date.

**papers/degree-three-hypergraphs/paper.tex:26-35**

```text
\begin{abstract}
Every $5$-uniform hypergraph with $n$ vertices and $m$ edges has a transversal $T$ with
$18|T|\le 3n+4m$. Consequently $44\tau\le 9n+7m$ when the maximum degree is at most $3$,
and $\tau\le 3n/10$ for $3$-regular hypergraphs, which is best possible: $\theta_{3,5}=3/10$.
This settles the case $k=5$ of two conjectures of Henning and Yeo (their Conjectures 12 and
13 in \cite{HY}), also for edge multisets. We give a $3$-regular $k$-uniform example with
$\tau=3$ and $n=2k$ for every odd $k\ge5$, so that the bound of Conjecture 13, if true, is attained
for every $k\ge2$; we show $3/14\le\theta_{3,7}\le 67/294$. We also give several further classes on which $44\tau\le 9n+7m$ holds, and the bound
$85\tau\le 18n+14m$. All theorems are unconditional and formalized in Lean~4.
\end{abstract}
```

*What it claims and depends on:* Abstract. Claims results and the Lean status; depends on the Lean project.

**papers/degree-three-hypergraphs/paper.tex:46-68**

```text
Chv\'atal and McDiarmid \cite{CM} proved $\tau\le (n+\lfloor k/2\rfloor m)/\lfloor
3k/2\rfloor$ for $k$-uniform hypergraphs, which at $k=5$, $r=3$ gives
$\theta_{3,5}\le 11/35$. For general $5$-uniform hypergraphs Dorfling and Henning \cite{DH}
proved $44\tau\le 10n+7m$, and the conjectured bound is $44\tau\le 9n+7m$; Shan \cite{Shan}
recently proved it for intersecting hypergraphs. Henning and Yeo \cite{HY} conjectured
$\theta_{3,k}\le 3/(2k)$ (Conjecture 13) and, more strongly, $\tau\le n/k+m/6$ when
$\Delta\le3$ (Conjecture 12), and recorded both as open for $k=5$ and $k\ge7$.

\paragraph{Results.}
\begin{itemize}[nosep]
\item Theorem \ref{thm:main}: $18\tau\le 3n+4m$ for every $5$-uniform hypergraph, with
equality for two explicit examples.
\item Corollaries \ref{cor:44}--\ref{cor:west}: $44\tau\le9n+7m$ and $30\tau\le 6n+5m$ when
$\Delta\le3$, and $\theta_{3,5}=3/10$.
\item Theorem \ref{thm:odd}: $\theta_{3,k}\ge 3/(2k)$, the bound of Conjecture 13, is reached
by an explicit example for every odd $k\ge5$, and hence, with the examples of
\cite[Proposition 10]{HY}, for every $k\ge2$ (Theorem \ref{thm:all}).
\item Theorem \ref{thm:two} and Section \ref{sec:partial}: $288\tau\le51n+59m$ for
all $5$-uniform hypergraphs, $85\tau\le18n+14m$ in general, and $44\tau\le9n+7m$ on further
classes.
\item Section \ref{sec:seven}: $3/14\le\theta_{3,7}\le67/294$, and a $6$-uniform example with
$\Delta=3$ and $8\tau=n+2m+1$.
\end{itemize}
```

*What it claims and depends on:* Introduction: prior work (Henning-Yeo) and results. Claims which cases are known and which are new; depends on citations HY, HYTV and others.

**papers/degree-three-hypergraphs/paper.tex:491-492**

```text
A separate paper \cite{Six} claims that $\theta_{3,7}=3/14$. Its argument for uniformity
seven is not yet verified in Lean, and it is not used here.
```

*What it claims and depends on:* Prior-work remark on another paper claiming theta_{3,7} = 3/14 and its Lean status; depends on that paper and on the draft in papers/degree-three-seven-nine.

**papers/degree-three-hypergraphs/paper.tex:507-514**

```text
\section{Verification}
\sloppy

The statements are formalized in Lean~4 (v4.37.1) with Mathlib, in the directory
\texttt{hypergraph-transversals/lean} of
\url{https://github.com/loganeberwein/open-problems}. There is no \texttt{sorry}, no added
axiom and no \lean{native_decide}; \texttt{\#print axioms} reports only
\texttt{propext}, \texttt{Classical.choice} and \texttt{Quot.sound}.
```

*What it claims and depends on:* Verification prose. Claims Lean version, repository location and axioms used.

**papers/degree-three-hypergraphs/paper.tex:543-548**

```text
\section*{Statement on AI use}

The proofs were found and checked with Claude Opus (Anthropic), and formalized in Lean with Claude Code; the text was drafted with Claude Sonnet. Problem selection, direction and all verification decisions are the author's. Claude is not an author.

The Lean statements are machine-checked; this prose translation and the claims about prior
work are not.
```

*What it claims and depends on:* AI-use statement.

**papers/degree-three-hypergraphs/paper.tex:564-566**

```text
\bibitem{Six} L.~Eberwein, \emph{Transversals in $6$-, $7$- and $9$-uniform hypergraphs of
maximum degree three}, manuscript (2026), \url{https://github.com/loganeberwein/open-problems},
\texttt{papers/degree-three-seven-nine}.
```

*What it claims and depends on:* Bibliography entry for the separate paper on k = 7; credits and cross-reference.


## Paper: transversals for k = 6, 7, 9 (draft) (`papers/degree-three-seven-nine/paper.tex`)

**papers/degree-three-seven-nine/paper.tex:21-23**

```text
\title{Transversals in $6$-, $7$- and $9$-uniform hypergraphs of maximum degree three}
\author{Logan Eberwein\\ Independent Researcher\\ ORCID 0009-0004-5650-9313}
\date{December 2026}
```

*What it claims and depends on:* Title block, author, date.

**papers/degree-three-seven-nine/paper.tex:28-39**

```text
\begin{abstract}
Let $H$ be a $k$-uniform hypergraph with $n$ vertices, $m$ edges, maximum degree at most $3$
and transversal number $\tau$. We prove $6\tau\le n+m$ for $k=6$, $24\tau\le 3n+5m$ for $k=7$
and $10\tau\le n+2m$ for $k=9$. Consequently $\tau\le n/k+m/6$ for $k\in\{7,9\}$, and
$\tau\le 3n/(2k)$ for $3$-regular $H$, which is best possible: $\theta_{3,7}=3/14$ and
$\theta_{3,9}=1/6$. This settles the cases $k=7$ and $k=9$ of two conjectures of Henning and
Yeo (their Conjectures 12 and 13 in \cite{HY}) and gives a new proof of the case $k=6$, the
Tuza--Vestergaard theorem \cite{HYTV}. The proofs use one scheme: a lower bound on the degree
deficit $D=3n-km$ of connected critical hypergraphs with $m=2\tau-1$, proved by splitting at a
vertex of degree three. For $k=7$ the bound must depend on $m$ modulo $3$. We explain why the
scheme does not extend unchanged to $k=8$ or to $k\ge 10$.
\end{abstract}
```

*What it claims and depends on:* Abstract. Claims theta_{3,7} = 3/14 and theta_{3,9} = 1/6 and settling Henning-Yeo Conjectures 12 and 13 for k = 7, 9; depends on the k = 7, 9 proofs, not yet in Lean.

**papers/degree-three-seven-nine/paper.tex:49-72**

```text
Henning and Yeo \cite{HY} conjectured $\theta_{3,k}\le 3/(2k)$ (Conjecture 13) and, more
strongly, $\tau\le n/k+m/6$ when $\Delta\le3$ (Conjecture 12). For $k=6$ the regular case is
the Tuza--Vestergaard conjecture, proved by Henning and Yeo \cite{HYTV}; Conjecture 12 is known
for $k\in\{2,3,4,6\}$ \cite{HY,HY4,HYTV}; the case $k=5$ was settled in \cite{E5}, which also shows
$3/14\le\theta_{3,7}\le 8/35$ and that the bound $3n/(2k)$ is attained for every $k\ge2$.

\paragraph{Results.} Put $D(H)=3n-km=\sum_v(3-d(v))$, so $D\ge0$ when $\Delta\le3$, and
$\Lambda_k=3\lceil 3k/2\rceil-3k$, so $\Lambda_6=9$, $\Lambda_7=12$, $\Lambda_9=15$.
\begin{itemize}[nosep]
\item Theorem \ref{thm:main}: for $k\in\{6,7,9\}$ and $\Delta\le3$,
\begin{equation}\label{eq:star}
2\Lambda_k\tau\le 3n+(\Lambda_k-k)m,\qquad\text{equivalently}\qquad D(H)\ge\Lambda_k(2\tau-m).
\end{equation}
That is $6\tau\le n+m$, $24\tau\le3n+5m$ and $10\tau\le n+2m$.
\item Corollary \ref{cor:conj}: Conjectures 12 and 13 of \cite{HY} for $k=7$ and $k=9$;
$\theta_{3,7}=3/14$ and $\theta_{3,9}=1/6$.
\item Section \ref{sec:other}: the scheme fails as it stands for $k=8$ and $10\le k\le23$;
explicit obstructions, exact small-case data, and Conjecture \ref{conj:E}, equivalent to
Conjecture 12 of \cite{HY}.
\end{itemize}
Equality holds in \eqref{eq:star} for three $k$-edges with no common vertex on
$\lceil 3k/2\rceil$ vertices, and for the $3$-regular examples of \cite{E5} with six edges and
$\tau=3$.

```

*What it claims and depends on:* Introduction, prior work and results. Claims what Henning-Yeo and the earlier paper established and what is new.

**papers/degree-three-seven-nine/paper.tex:601-608**

```text
\section{Verification}\label{sec:status}
\sloppy

The case $k=6$ is verified in Lean~4 (v4.37.1) with Mathlib, in
\texttt{hypergraph-transversals/lean} of \url{https://github.com/loganeberwein/open-problems}, on
top of the $k$-uniform library of \cite{E5}; the theorems below use only the axioms
\lean{propext}, \lean{Classical.choice} and \lean{Quot.sound}. Rows marked TBD, and the cases
$k=7,9$, are not yet formalized.
```

*What it claims and depends on:* Verification prose. Says k = 6 is checked in Lean and k = 7, 9 are not; depends on repository state.

**papers/degree-three-seven-nine/paper.tex:626-629**

```text
Theorem \ref{thm:main}, $k=6$: $6\tau\le n+m$ & \lean{HypergraphK.six_tau_le}, \lean{HypergraphK.hy_thm9_consequence}\\
Theorem \ref{thm:main}, $k=7,9$ & \TBD\\
$\theta_{3,7}\le 67/294$ (from $6\tau\le n+m$) & \lean{HypergraphK.theta37_le}\\
Corollary \ref{cor:conj} & \TBD\ (proposed \lean{conjecture13_seven}, \lean{west_bound_seven}, \lean{theta37}, \lean{conjecture13_nine}, \lean{west_bound_nine})\\
```

*What it claims and depends on:* Verification table rows for the main theorem and the corollary, with the TBD markers: they record what is not yet in Lean.

**papers/degree-three-seven-nine/paper.tex:641-646**

```text
\section*{Statement on AI use}

The proofs were found and checked with Claude Opus (Anthropic); the
text was drafted with Claude. Problem selection, direction and all verification decisions are the
author's. Claude is not an author. The Lean formalization is not yet complete: the case $k=6$ is
machine-checked, the proofs for $k=7$ and $k=9$ are not.
```

*What it claims and depends on:* AI-use statement, including the note that the formalization is not complete.


## Paper: Erdos #1139 (`papers/erdos-1139/paper.tex`)

**papers/erdos-1139/paper.tex:18-21**

```text
\title{Large gaps between integers with at most two prime factors\\
(Erd\H{o}s Problem \#1139)}
\author{Logan Eberwein\\ Independent Researcher\\ ORCID 0009-0004-5650-9313}
\date{December 2026}
```

*What it claims and depends on:* Title block, author, date.

**papers/erdos-1139/paper.tex:26-36**

```text
\begin{abstract}
Let $u_1<u_2<\cdots$ be the positive integers with at most two prime factors, counted with
multiplicity. Erd\H{o}s Problem \#1139 asks whether
$\limsup_{k\to\infty}(u_{k+1}-u_k)/\log k=\infty$. We give a complete, machine-checked proof
that it is, by a route different from the one in Liam Price's earlier proof claim. The proof is
an Erd\H{o}s--Rankin covering construction in which most positions receive two small prime
divisors and the few that receive only one are given a second, larger one, using a strengthened
form of the ``short translates'' proposition from OpenAI's work on long gaps between primes.
That input, and everything else beyond Mathlib, is proved in the accompanying Lean~4
development.
\end{abstract}
```

*What it claims and depends on:* Abstract. Claims a complete machine-checked proof and its relation to OpenAI's work; depends on the Lean files and the OpenAI input.

**papers/erdos-1139/paper.tex:65-73**

```text
\paragraph{Contribution and input.} The contribution of this paper is a complete,
machine-checked proof of Theorem~\ref{thm:main}, by a route different from Price's: no result
on linear equations in primes is used. The input is OpenAI, \emph{Improved long gaps between
primes} \cite{OpenAI} (2026; the repository \cite{OpenAIrepo} dates from September 2026). We do
not quote its Theorem~1.1, and we do not quote its Proposition~1.2 as stated: that proposition
asserts only that each $b+Qt+s$ is composite. We use
Proposition~\ref{prop:translates}, which keeps the prime divisor that its proof produces, and
the estimates (A) and (B) of Section~\ref{sec:cover}. All three are proved in our Lean
development, on top of Mathlib; none is assumed.
```

*What it claims and depends on:* Contribution and input. Claims what is new and what is taken from OpenAI (paper 2026, repository September 2026).

**papers/erdos-1139/paper.tex:79-96**

```text
\section{Prior work}

The problem was discussed on its forum thread \cite{forum}. On 28 January 2026 Przemek
Chojecki reformulated it as a $2$-fold covering problem, and comments by Chojecki and Terence
Tao related it to the Erd\H{o}s--Rankin and Ford--Green--Konyagin--Maynard--Tao prime-gap
methods \cite{FGKMT} and to Problem \#689. On 29 April 2026 gavinsherry posted covering
criteria \cite{gist}. On 19 June 2026 Liam Price posted a proof produced with GPT Pro, which
applies the Green--Tao theorem on linear equations in primes through a hypergraph covering, and
submitted it as a proof claim on 15 July 2026 \cite{claim}; Nat Sothanaphan reported a
screening that found a typo, and we know of no verification of it. On 5 October 2026 Linmiao Xu
posted a Lean proof of the formal-conjectures statement conditional on a hypothesis standing in
for the Green--Tao theorem. The Lean proof described here was archived on Zenodo on 15 November
2026 \cite{Zenodo}; Erd\H{o}s Problem a Day rebuilt it on 16 November and credits it to Logan
Eberwein \cite{EPAD}. On 24 November 2026 Bruce Lee registered a Lean proof on Palomar
\cite{Lee}. Lee's proof follows a third route, neither Price's nor ours: an Erd\H{o}s--Rankin
construction with residues chosen by averaging, smooth-number bounds and a second-moment
argument, with no results on linear equations in primes and without the input from
\cite{OpenAI} described above.
```

*What it claims and depends on:* Prior work. Gives dates and credits for Chojecki, Tao, gavinsherry, Price (19 June / 15 July 2026), Xu (5 October), Zenodo (15 November), EPAD (16 November), Lee (24 November). Depends on these dates and public posts; "we know of no verification" depends on a search.

**papers/erdos-1139/paper.tex:257-271**

```text
\section{Verification}

The formalization is in the folder \lean{1139/lean} of \cite{repo}, built with Lean 4.33.0 and
Mathlib at the revision pinned there. It extends the Apache-2.0 formalization
\cite{OpenAIrepo} of \cite{OpenAI} by three declarations in \lean{LongGapsBetweenPrimes.lean},
without changing any existing statement or proof, and adds \lean{Erdos1139Cover.lean} and
\lean{Erdos1139Sketch.lean}. The file \lean{Erdos1139Official.lean} contains the statement of
\cite{FC} at commit \lean{7db2ea3} and proves it; \lean{Statement.lean} restates it with its
definitions. None of the files imported by \lean{Erdos1139Official.lean} other than Mathlib
contains \lean{sorry}, \lean{axiom} or \lean{native_decide}, and
\lean{erdos_1139} depends only on the axioms \lean{propext}, \lean{Classical.choice} and
\lean{Quot.sound}. Erd\H{o}s Problem a Day rebuilt release 1139-v2.0 on 16 November 2026 and
confirmed those axioms \cite{EPAD}. The file \lean{Challenge.lean} is OpenAI's Comparator
reference statement and is deliberately left with \lean{sorry}; nothing that the main theorem
depends on imports it.
```

*What it claims and depends on:* Verification prose. Claims axioms used, EPAD rebuild, and the status of Challenge.lean.

**papers/erdos-1139/paper.tex:298-305**

```text
\section*{Statement on AI use}

The proofs were found with Claude Opus (Anthropic) and checked with ChatGPT (OpenAI), and
formalized in Lean with Claude Code; the text was drafted with Claude and ChatGPT. Problem
selection, direction and all verification decisions are the author's. Claude is not an author.

The key input is OpenAI's Proposition~1.2 and its Lean formalization. That paper's abstract
says ``The proof is due to GPT 6 Astra.''
```

*What it claims and depends on:* AI-use statement and note on OpenAI's credit quotation.

**papers/erdos-1139/paper.tex:308-337**

```text
\bibitem{EP} T.~F.~Bloom, \emph{Erd\H{o}s Problem \#1139},
\url{https://www.erdosproblems.com/1139}, accessed 2026-12-25.
\bibitem{Va99} Various, \emph{Some of Paul's favorite problems}, booklet produced for the
conference ``Paul Erd\H{o}s and his mathematics'', Budapest, July 1999; the reference [Va99] of
\cite{EP}, listed at \url{https://www.erdosproblems.com/bibs/Va99}.
\bibitem{OEIS} OEIS Foundation Inc., \emph{The On-Line Encyclopedia of Integer Sequences},
sequence A037143, ``Numbers with at most 2 prime factors (counted with multiplicity)'',
\url{https://oeis.org/A037143}.
\bibitem{FC} Google DeepMind, \emph{formal-conjectures},
\lean{FormalConjectures/ErdosProblems/1139.lean}; Copyright 2026 The Formal Conjectures
Authors, Apache-2.0, \url{https://github.com/google-deepmind/formal-conjectures}.
\bibitem{forum} Discussion thread of Erd\H{o}s Problem \#1139,
\url{https://www.erdosproblems.com/forum/thread/1139}.
\bibitem{claim} L.~Price, proof claim for Erd\H{o}s Problem \#1139, submitted 15 July 2026,
\url{https://www.erdosproblems.com/forum/thread/1139/proof-claims}.
\bibitem{gist} gavinsherry,
\url{https://gist.github.com/gavinsherry/59208407035b37acc83b4165305a88b5}.
\bibitem{FGKMT} K.~Ford, B.~Green, S.~Konyagin, J.~Maynard and T.~Tao, \emph{Long gaps between
primes}, J. Amer. Math. Soc. \textbf{31} (2018), 65--105.
\bibitem{OpenAI} OpenAI, \emph{Improved long gaps between primes}, 2026,
\url{https://cdn.openai.com/pdf/51126fac-1b68-4128-9666-c908bcc16033/long_gaps.pdf}.
\bibitem{OpenAIrepo} OpenAI, \emph{LongGapsBetweenPrimes} (Lean 4),
\url{https://github.com/openai/LongGapsBetweenPrimes}, commit \lean{03a1190}.
\bibitem{Zenodo} L.~Eberwein, Lean proof of Erd\H{o}s Problem \#1139, release 1139-v2.0,
Zenodo, 2026, \url{https://doi.org/10.5281/zenodo.24241059}.
\bibitem{Lee} B.~Lee, \emph{Erd\H{o}s Problem 1139: unbounded gaps between integers with at most
two prime factors}, Palomar registry, PALOMAR-2026-11-24-000011 v1, 24 November 2026,
\url{https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-24-000011}.
\bibitem{EPAD} Erd\H{o}s Problem a Day,
\url{https://erdosproblemaday.com/day/1139-eberwein-lean-proof-rebuilt}.
```

*What it claims and depends on:* Bibliography: the Va99 entry, sources, Zenodo DOI 10.5281/zenodo.24241059, Apache-2.0 note, commit pin of the OpenAI repository, entries for Lee and EPAD.


## Paper: square covering (`papers/square-covering/paper.tex`)

**papers/square-covering/paper.tex:6-7**

```text
\title{$k^2+1$ unit squares cannot cover a square of side greater than $k$}\author{Logan Eberwein\\ Independent Researcher\\ ORCID 0009-0004-5650-9313}
\date{December 2026}
```

*What it claims and depends on:* Title, author, date.

**papers/square-covering/paper.tex:11**

```text
Let $S(n)$ be the supremum of the sides of squares that can be covered by $n$ closed unit squares, freely rotated and translated. We prove $S(k^2+1)=k$ for every $k\ge 3$. This is new for $k\ge5$, in particular $S(26)=5$; for $k=3,4$ it gives new proofs of known results. With the known values for $k=1,2$ this gives all $k\ge1$. The proof puts on $[0,k]^2$ a measure of total mass $k^2+1.02$ that gives every open unit square mass at most $1$. The measure is Lebesgue measure, thinned in the unit bands along the sides and compensated by line masses on short segments standing at the integer boundary points. Validity is proved directly for tilt at most $0.06$ and by a box subdivision in integer arithmetic for larger tilt. The theorem is formalized in Lean~4, the subdivision being checked by the kernel. Second proofs of $S(10)=3$, $S(17)=4$ and $S(26)=5$ use finitely many weighted points only.
```

*What it claims and depends on:* Abstract (single long line, copied in full). Claims novelty ("new for k >= 5"), Lean formalization and which extra results are given.

**papers/square-covering/paper.tex:15**

```text
Let $\Pi(k)$ be the smallest number of unit squares that can cover a square of side $k+\eps$ for some $\eps>0$. Soifer~\cite{soifer} raised the problem of determining $\Pi(k)$, showed that $k^2+o(k)+O(1)$ squares suffice, and conjectured that $k^2+O(1)$ squares do not (see~\cite{sris}). The first case of that conjecture is whether $k^2+1$ unit squares can cover a square of side greater than $k$, that is, whether $S(k^2+1)=k$, or $\Pi(k)\ge k^2+2$. For $k=1$ this is classical ($S(2)=1$). Januszewski~\cite{janu} proved it for $k=2,3$; see also D\'osa, L\'angi and Tuza~\cite{dlt} for another proof of $S(5)=2$. Sriswasdi~\cite{sris} proved the case $k=4$; despite its title, that paper proves only $k=4$ and states that its method would fail for $k\ge5$. Here we prove the statement for every $k\ge3$. The cases $k\ge5$ are new; for $k=3,4$ these are new proofs of known results. The stronger conjecture, that $k^2+O(1)$ unit squares do not suffice, is not addressed here. A Lean development~\cite{l4h} proves it for all sufficiently large~$n$: for every $K$ there is an $N$ such that for $n\ge N$ no square of side greater than $n$ is covered by $n^2+K$ unit squares. The present result covers every $k\ge3$ for $k^2+1$ squares.
```

*What it claims and depends on:* Introduction (single line, in full). Prior work: Soifer, Januszewski, Dosa-Langi-Tuza, Sriswasdi; "new" claims for k >= 5.

**papers/square-covering/paper.tex:131**

```text
\item The theorem gives $\Pi(k)\ge k^2+2$ for all $k\ge3$. This is new for $k\ge5$. The cases $k=3$~\cite{janu} and $k=4$~\cite{sris} were known, as were $S(2)=1$ and $S(5)=2$~\cite{janu,dlt}.
```

*What it claims and depends on:* Remarks bullet repeating the novelty claim and which cases were known.

**papers/square-covering/paper.tex:139-141**

```text
The Lean~4 project (with Mathlib) accompanying this paper proves, without \texttt{sorry}, new axioms or \texttt{native\_decide}; all names are in the namespace \texttt{SquareCover}: Theorem~\ref{main} and $S(k^2+1)=k$ for $k\ge3$ (\texttt{square\_cover\_sq\_add\_one}, \texttt{no\_cover\_sq\_add\_one}); (S) and (C) at every tilt (\texttt{Final.localS}, \texttt{Final.localC}); Lemma~\ref{dual} with the scaling step (\texttt{weight\_principle}, \texttt{covers\_box\_of\_covers\_closedSq}); and the statements cited by name above.

\paragraph{Use of AI.} The proofs were found and checked with Claude Opus (Anthropic), and formalized in Lean with Claude Code; the text was drafted with Claude Sonnet. Problem selection, direction and all verification decisions are the author's. Claude is not an author.
```

*What it claims and depends on:* Machine-verification statement and AI-use paragraph.


## Paper: Tuza constant of 5-uniform hypergraphs (`papers/tuza-constant-five/paper.tex`)

**papers/tuza-constant-five/paper.tex:19-21**

```text
\title{The Tuza constant of $5$-uniform hypergraphs}
\author{Logan Eberwein\\ Independent Researcher\\ ORCID 0009-0004-5650-9313}
\date{December 2026}
```

*What it claims and depends on:* Title block, author, date.

**papers/tuza-constant-five/paper.tex:26-39**

```text
\begin{abstract}
The Tuza constant $c_k$ is the supremum of $\tau/(n+m)$ over $k$-uniform hypergraphs with $n$
vertices, $m$ edges and transversal number $\tau$. For $k=5$ the published bounds are
$3/16\le c_5\le 5/22$. We prove $c_5\le 46/243$, so that $3/16\le c_5\le 46/243$, and for the
corresponding Erd\H{o}s--Tuza constant of connected hypergraphs $12/65\le q(5)\le 46/243$.
For $4$-regular $5$-uniform hypergraphs we obtain $\tau\le 46n/135<12n/35$, which settles the
case $k=5$ of a conjecture of Henning and Yeo (the bound $\tau\le491n/1440$, proved without
computer certificates, already settles it). The sharpest constants rest on a finite
statement about fourteen points that is proved by SAT certificates checked inside the Lean
kernel. We also prove $66\tau\le12n+13m$ when the vertices of degree at least $4$ form no
triangle, and $16\tau\le3(n+m)$ when they span no Berge cycle of length at most $10$. The equality $q(5)=12/65$ would imply $16\tau\le3(n+m)$;
we give structural information about a minimal violator of that inequality, and record examples
that rule out several natural approaches. All statements are formalized in Lean~4.
\end{abstract}
```

*What it claims and depends on:* Abstract. Claims the new bound c_5 <= 46/243, that the published bounds are 3/16 <= c_5 <= 5/22, and that all statements are formalized; depends on the cited sources and the Lean project.

**papers/tuza-constant-five/paper.tex:43-56**

```text
Hypergraphs have a finite vertex set and a finite set of distinct edges, and here are
$5$-uniform unless said otherwise. Write $n$, $m$, $\tau$, $\Delta$ and $d(v)$ as usual, and
$n_4$ for the number of vertices of degree $4$. The \emph{Tuza constant} is
$c_5=\sup\tau/(n+m)$ \cite{Tu}. Erd\H{o}s and Tuza \cite{ET} considered the version for
connected hypergraphs: let $q(5)$ be the least $q$ with $\tau\le q(n+m)+o(n+m)$ for all
connected $5$-uniform hypergraphs. Clearly $q(5)\le c_5$. For $k\le4$ the Tuza constant is
known \cite{CM,LC,Tu}, and the case $q(4)=3/14$ was recently settled in a preprint of
Campbell \cite{Ca}. Alon \cite{Al} found the asymptotic order of $c_k$.

For $k=5$, Lu and Wang \cite{LW} record $3/16\le c_5\le 5/22$; the upper bound follows from
the inequality $44\tau\le10n+7m$ of Dorfling and Henning \cite{DH}, and the lower bound from
a six-edge example of Henning and Yeo. Shan \cite{Shan} recently proved $44\tau\le9n+7m$ for
intersecting hypergraphs, and reports a manuscript of Uyar giving
$92625\tau\le23373n+11542m$ for hypergraphs with edges of size at least five.
```

*What it claims and depends on:* Introduction and prior work: Tuza, Erdos-Tuza, Campbell preprint, Alon, Lu-Wang, Dorfling-Henning, Shan, Uyar manuscript. Depends on those sources and their dates.

**papers/tuza-constant-five/paper.tex:58-70**

```text
\paragraph{Results.}
\begin{enumerate}[nosep]
\item $288\tau\le 51n+59m$ and $2592\tau\le491(n+m)$, so $c_5\le 491/2592$, without
computer-generated certificates (Section \ref{sec:hand}).
\item $270\tau\le48n+55m$ and $243\tau\le46(n+m)$, so $c_5\le46/243$; and
$135\tau\le46n$ for $4$-regular hypergraphs (Section \ref{sec:trace}; computer assisted).
\item Two classes with stronger bounds, given by a criterion on independent sets
(Section \ref{sec:classes}).
\item $q(5)\ge12/65$, and $q(5)=12/65$ would imply $16\tau\le3(n+m)$ for all connected
hypergraphs (Section \ref{sec:lower}).
\item A violator of $16\tau\le3(n+m)$ with $n+m$ minimal has a rigid structure and
$\tau\ge10$ (Section \ref{sec:violator}).
\end{enumerate}
```

*What it claims and depends on:* Results list with "computer assisted" and "without computer-generated certificates" status claims.

**papers/tuza-constant-five/paper.tex:556-562**

```text
\section{Verification}

{\sloppy
The statements were formalized in Lean~4.37.1 with Mathlib. They contain no \lean{sorry}, no
added axioms and no \lean{native_decide}; \texttt{\#print axioms} reports only \lean{propext},
\lean{Classical.choice} and \lean{Quot.sound}. Names are in the namespace
\lean{Hypergraph} unless they carry another prefix, and $q(5)$ is \lean{q5}.\par}
```

*What it claims and depends on:* Verification prose. Claims Lean version, no sorry, axioms.

**papers/tuza-constant-five/paper.tex:604**

```text
\paragraph{AI use.} The proofs were found and checked with Claude Opus (Anthropic), and formalized in Lean with Claude Code; the text was drafted with Claude Sonnet. Problem selection, direction and all verification decisions are the author's. Claude is not an author.
```

*What it claims and depends on:* AI-use statement.


## Paper: type B moduli (`papers/type-b-moduli/paper.tex`)

**papers/type-b-moduli/paper.tex:19-22**

```text
\title{Real-rootedness and interlacing for the Poincar\'e polynomials\\
of the type $B$ analogue of $\M_{0,n+1}$}
\author{Logan Eberwein\\ Independent Researcher\\ ORCID 0009-0004-5650-9313}
\date{December 2026}
```

*What it claims and depends on:* Title block, author, date.

**papers/type-b-moduli/paper.tex:27-35**

```text
\begin{abstract}
Ferroni, Pagaria and Vecchi conjectured that the Poincar\'e polynomials $B_n$ of the type
$B$ analogue $\M^B_{0,n}$ of the Deligne--Knudsen--Mumford moduli space have only real
roots. We prove it: for $n\ge2$ the polynomial $B_n$ has $n-1$ simple negative roots, and
the roots of $B_n$ strictly interlace those of $B_{n+1}$. Consequently the coefficients of
$B_n$, the even Betti numbers of $\M^B_{0,n}$, form an ultra-log-concave sequence. Both
statements are verified in Lean~4 with Mathlib for the polynomials defined by the recursion of
Ferroni, Pagaria and Vecchi.
\end{abstract}
```

*What it claims and depends on:* Abstract. Claims a proof of the Ferroni-Pagaria-Vecchi conjecture verified in Lean for the recursion-defined polynomials.

**papers/type-b-moduli/paper.tex:76-85**

```text
\paragraph{Relation to earlier work.}
The type $A$ statement, that $A_n$ is real-rooted, was conjectured by Aluffi, Chen and
Marcolli and proved by B\'erczi and Kiem \cite{BK}, who also obtained interlacing. Their
proof deforms $A_n$ by a second variable and applies Rolle's theorem in it; the argument is
closed by a degree count. We also use a Rolle induction in an auxiliary variable, but in
type $B$ the relevant numerator has degree $3n-3$ while only $n-1$ zeros are wanted, so
counting degrees gives nothing. It is replaced by a positivity statement on the imaginary
axis (Section~\ref{sec:axis}) and a count of zeros in the right half-plane
(Section~\ref{sec:count}). We know of no earlier proof of \cite[Conjecture 4.13]{FPV}; our
searches of arXiv and the web on 23 December 2026 found none.
```

*What it claims and depends on:* Relation to earlier work: Berczi-Kiem, "we know of no earlier proof", and the search of arXiv and the web on 23 December 2026. Depends on that date and search.

**papers/type-b-moduli/paper.tex:315-326**

```text
\section{Verification}

Theorem~\ref{thm:main} and Corollary~\ref{cor:ulc} are formalized in Lean~4 (v4.37.1) with Mathlib, in a project named
\texttt{TypeB}; all names below are in the namespace \texttt{TypeB}. There is no
\texttt{sorry}, no added axiom and no \texttt{native\_decide}, and \texttt{\#print axioms}
reports only \texttt{propext}, \texttt{Classical.choice} and \texttt{Quot.sound}. The
definitions \lean{A} and \lean{B} are the recursions \eqref{eq:A} and \eqref{eq:B}; the
file \texttt{Check.lean} verifies that they give the published values of $B_2,\dots,B_5$.
The formal proof covers the recursions as stated; the geometric meaning of $B_n$ and the
recursions \eqref{eq:A}, \eqref{eq:B} are taken from \cite{Keel,FPV}.
Newton's inequalities for a real-rooted polynomial with positive coefficients are proved in the
same project (\lean{newton}).
```

*What it claims and depends on:* Verification prose. Says what the Lean proof covers and that the geometric meaning is taken from Keel and FPV.

**papers/type-b-moduli/paper.tex:346-351**

```text
\section*{Statement on AI use}

The proofs were found with Claude Opus (Anthropic) and formalized in Lean with Claude Code; the text was drafted with Claude Sonnet. Problem selection, direction and all verification decisions are the author's. Claude is not an author.

The formal statements are
machine-checked; this prose translation and the claims about prior work are not.
```

*What it claims and depends on:* AI-use statement and the note that prior-work claims are not machine-checked.


## Paper: Erdos #1141 (partial, conditional on GRH) (`partial/1141/paper/erdos1141.tex`)

**partial/1141/paper/erdos1141.tex:14-17**

```text
\title{The largest $n$ with $n-k^2$ prime for all $k$ coprime to $n$\\
(Erd\H{o}s Problem \#1141), under GRH for real characters}
\author{Logan Eberwein\\ Independent Researcher\\ ORCID 0009-0004-5650-9313}
\date{December 2026}
```

*What it claims and depends on:* Title block, author, date.

**partial/1141/paper/erdos1141.tex:22-32**

```text
\begin{abstract}
Call $n\ge2$ \emph{good} if $n-k^2$ is prime for every $k\ge1$ with $k^2<n$ and $\gcd(k,n)=1$.
Alexeev, Putterman, Sawhney, Sellke and Valiant proved that there are finitely many good $n$, but
their argument is ineffective. Assuming the Riemann hypothesis for the Dirichlet $L$-functions
$L(s,\chi_D)$ of real primitive characters with $D>0$, we show that no $n\ge1{,}499{,}758{,}878$
is good. Together with an exhaustive search, this shows that the good $n$ are exactly the
$41$ terms of OEIS A214583, the largest being $1722$. The Riemann hypothesis for $\zeta$ is not
used. Every numerical estimate is checked in exact rational arithmetic. This version replaces an
earlier one whose explicit input contained two errors, described in Section~\ref{sec:erratum}.
The argument given here is not yet verified in Lean.
\end{abstract}
```

*What it claims and depends on:* Abstract. Claims the result assuming GRH for real characters, the error in the earlier version, and that the argument is not yet verified in Lean.

**partial/1141/paper/erdos1141.tex:238-255**

```text
\section{Erratum to the earlier version}\label{sec:erratum}

The version of 24 November 2026 used two values from \cite{LM} that it read incorrectly.
\begin{enumerate}
\item It used $C_1(2^{11})=0.047$ from Table~1 of \cite{LM}. That table entry does not match the
paper's own formula (1), $C_1=\gamma+2-\log4\pi+1.84/\sqrt{X_0}$, which gives
$C_1(2^{11})=0.0869$. The table agrees with formula (1) only for $X_0\in\{10,16\}$. Since the
earlier proof used the smaller value, its Lemma A was not justified as stated. The present
version avoids $C_1$ altogether by computing $T_0(x)$ exactly, so it does not rely on RH for
$\zeta$.
\item Its list of $C_2$ values ($1.541,1.381,\dots,0.874$) is the column $m_0=2^{11}$ of Table~3
of \cite{LM}, read down the $X_0$ rows, but was used as if it were indexed by $m_0$ at
$X_0=2^{11}$. Table~3 has rows $X_0$ and columns $m_0$. This error went in the safe direction.
The present version uses formula (5) with $m_0=f$ directly.
\end{enumerate}
The earlier threshold $1.165\cdot10^{12}$ is superseded by $1{,}499{,}758{,}878$. The search
results are unchanged.

```

*What it claims and depends on:* Erratum: describes the two errors in the earlier explicit input.

**partial/1141/paper/erdos1141.tex:263-266**

```text
\section*{Use of AI tools}
The proofs were found and checked with Claude (Anthropic); the text was drafted with Claude.
Problem selection, direction and all verification decisions are the author's. Claude is not an
author.
```

*What it claims and depends on:* AI-use statement.


## Paper: three-threads (`partial/three-threads/paper/three-threads.tex`)

**partial/three-threads/paper/three-threads.tex:17-19**

```text
\title{Three-row immanants, long cycles, natural descents\\ and balanced arrays: proofs and status}
\author{Logan Eberwein\\ \small Independent Researcher, ORCID 0009-0004-5650-9313}
\date{29 December 2026, version 6}
```

*What it claims and depends on:* Title block, author, date and version.

**partial/three-threads/paper/three-threads.tex:21-30**

```text
\noindent\textbf{Labels.} Every numbered statement carries one label. \Pv means a complete argument is given here, possibly citing published theorems, which are named. \Cm means an exact or numerical computation whose range and method are stated; it is not a proof beyond that range. \Cj means unproved.

\medskip\noindent\textbf{Main results.}
\begin{enumerate}[nosep]
\item[\S1] The first-meeting toggle is injective for $\lambda=(kb,b,\dots,b)$ and for two-row shapes. The drift identity holds for all shapes. It reduces Stembridge's conjecture to a statement about orbits and does not prove the three-row case.
\item[\S2] For $n\ge6$, every $D_{n,k}$ strictly interlaces every $D_{n+1,k'}$, for all $k,k'\ge3$.
\item[\S3] The natural-descent polynomial $N_\lambda$ is real-rooted for every partition $\lambda$ with at most four rows or at most four columns, and for $77$ of the $84$ types of five-row shapes (Theorem~\ref{fivethm}); the generic five-row shape is open. For every number of rows it holds for arithmetic progressions and for near-rectangles (Theorems~\ref{ap}, \ref{near}). We also state a stronger conjecture that does not mention rows (Conjecture~\ref{cornerconj}), and prove its corner-removal part for hooks and for two rows (Theorem~\ref{twofam}), and for three of the four removals from three-row shapes with two corners (Theorem~\ref{threecor}).
\item[\S4] Balanced arrays whose rows are independent sets of direct sums of parallel extensions of uniform matroids, of any rank, are real-rooted and interlace. The step ``contraction interleaves deletion'', which would give all matroids, is false in rank four.
\end{enumerate}
\textbf{Verification.} Nothing here is refereed. Checked by the Lean 4 kernel, core library only: the algebra of Theorem~\ref{three} (\texttt{ThreeRow.lean}), of Theorem~\ref{four} (\texttt{FourRowOne.lean}), of Theorem~\ref{fourtwo} (\texttt{FourRowTwo.lean}), of Theorem~\ref{fourgen} (\texttt{FourRowChain}, \texttt{FourRowSigns}, \texttt{FourRowWide}, \texttt{FourRowFamilies}), the polynomial identities and signs for 199 of the 428 cells behind Theorem~\ref{fivethm} (\texttt{PolyCheck5}, \texttt{FiveRow*}), the identities behind Theorem~\ref{twofam} (\texttt{TwoCorner.lean}) and Theorem~\ref{fourid} (\texttt{ThreeRowCorners.lean}), and all sign tests of \S\ref{fin}. The other arguments are not formalized.
```

*What it claims and depends on:* Labels and main-results summary, with "Nothing here is refereed" and the Lean scope.

**partial/three-threads/paper/three-threads.tex:892**

```text
\paragraph{AI use.} The proofs were found and checked with Claude (Anthropic); the text was drafted with Claude. Problem selection and direction are the author's. Claude is not an author.
```

*What it claims and depends on:* AI-use statement.


## Repository README (front matter) (`README.md`)

**README.md:1-5**

```text
# Open problems

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24241058.svg)](https://doi.org/10.5281/zenodo.24241058)

Lean-verified results in extremal combinatorics:
```

*What it claims and depends on:* Title and Zenodo DOI badge 10.5281/zenodo.24241058.

**README.md:19-20**

```text
**Author:** Logan Eberwein, Independent Researcher, ORCID
[0009-0004-5650-9313](https://orcid.org/0009-0004-5650-9313)
```

*What it claims and depends on:* Author line.

**README.md:24-34**

```text
| Result | Statement | Paper | Lean |
|---|---|---|---|
| [Hypergraph transversals](hypergraph-transversals/) (not an Erdős-site problem) | θ₃,₅ = 3/10 and θ₄,₅ ≤ 46/135 < 12/35 (Henning–Yeo conjectures); Tuza constant 3/16 ≤ c₅ ≤ 46/243; 12/65 ≤ q(5) ≤ 46/243. Every listed result is proved in Lean | [degree three](papers/degree-three-hypergraphs/paper.pdf), [Tuza constant](papers/tuza-constant-five/paper.pdf) | [`hypergraph-transversals/lean/`](hypergraph-transversals/lean/) |
| [Clique factors](clique-factors/) (not an Erdős-site problem) | Balogh–Kostochka–Treglown conjecture for every r with at most two vertices of degree below (r−1)m, and for every r when m ≤ 4 (for r = 3 see Li–Zhang, arXiv:2612.07708; the case m = 4 is not yet in the paper), with a Lean formalization of the Hajnal–Szemerédi theorem. Complete Lean proof | [paper](papers/clique-factors/paper.pdf) | [`clique-factors/lean/`](clique-factors/lean/) |
| [Type B moduli](type-b-moduli/) (not an Erdős-site problem) | Conjecture 4.13 of Ferroni–Pagaria–Vecchi (real-rootedness of B_n), proved with strict interlacing and ultra-log-concavity. Complete Lean proof for the recursively defined B_n | [paper](papers/type-b-moduli/paper.pdf) | [`type-b-moduli/lean/`](type-b-moduli/lean/) |
| [Square covering](square-covering/) (Soifer's k² + 1 conjecture as listed on Open Problem Garden; not an Erdős-site problem) | Proof that k² + 1 unit squares cannot cover a square of side greater than k: new for k ≥ 5, new proofs for k = 3, 4. Lean: the theorem for all k ≥ 3, with no assumptions, standard axioms only; also S(k² + 3) = k for k = 5–9 (k = 4 and, in Lean, k ≥ 10 open) | [paper](papers/square-covering/paper.pdf) | [`square-covering/lean/`](square-covering/lean/) |
| [#1139](https://www.erdosproblems.com/1139) | A second proof (Price has priority); complete Lean proof of the formal-conjectures statement (release [1139-v2.0](https://github.com/loganeberwein/open-problems/releases/tag/1139-v2.0)) | [paper](papers/erdos-1139/paper.pdf) | [`1139/lean/`](1139/lean/) |

## Drafts not yet machine-checked

- [Transversals in 6-, 7- and 9-uniform hypergraphs of maximum degree three](papers/degree-three-seven-nine/paper.pdf): claims θ₃,₇ = 3/14 and θ₃,₉ = 1/6 (Henning–Yeo Conjectures 12 and 13 at k = 7, 9). The k = 6 bound is a new proof of a case Henning–Yeo already list as known. The k = 6 bound is verified in Lean (`six_tau_le`), which also gives θ₃,₇ ≤ 67/294. **The k = 7 and k = 9 proofs are not yet verified in Lean, and nothing here is refereed**; formalization is in progress.
```

*What it claims and depends on:* Table of results and drafts: claims of Lean verification, "Price has priority" for #1139 and the unproved k = 7, 9 draft; depends on the folder READMEs.

**README.md:38-41**

```text
See [`partial/README.md`](partial/README.md) for the index. It includes Erdős #1141, derived there from GRH for
Dirichlet L-functions (public Lean proof, not yet refereed); that derivation is not yet formalized, so
the result is not yet fully Lean-verified. Apart from erdos-sos-alternative-proof, a Lean-checked second proof of a
problem others solved first, nothing in partial/ claims to solve the problem it is filed under.
```

*What it claims and depends on:* Partial results note on #1141 and the claim that nothing in partial/ solves its problem.

**README.md:43-45**

```text
## AI use

The proofs were found and checked with Claude (Anthropic), and those listed as Lean-verified were formalized in Lean with Claude Code; the text was drafted with Claude. Problem selection, direction and all verification decisions are the author's. Claude is not an author. Each folder lists its models and credits prior human and AI-assisted work.
```

*What it claims and depends on:* AI-use statement.

**README.md:59-62**

```text
## License

Apache-2.0 (see [LICENSE](LICENSE)). Some folders contain modified third-party code;
see [NOTICE](NOTICE).
```

*What it claims and depends on:* Licence: Apache-2.0 and NOTICE for third-party code.


## Citation file (`CITATION.cff`)

**CITATION.cff:1-19**

```text
cff-version: 1.2.0
message: "If you use this work, please cite it as below."
title: "Lean-verified results in extremal combinatorics and related open problems"
authors:
  - family-names: "Eberwein"
    given-names: "Logan"
    orcid: "https://orcid.org/0009-0004-5650-9313"
date-released: "2026-12-24"
license: Apache-2.0
repository-code: "https://github.com/loganeberwein/open-problems"
keywords:
  - "hypergraph transversals"
  - "Tuza constant"
  - "clique factors"
  - "real-rootedness"
  - "square covering"
  - "Lean 4"
  - "formal verification"
  - "Erdős problems"
```

*What it claims and depends on:* Citation metadata: author, ORCID, release date 2026-12-24, Apache-2.0, repository URL.


## Erdos #1139 README (`1139/README.md`)

**1139/README.md:1-25**

```text
# Erdős Problem #1139

## Statement

Let $u_1 < u_2 < \cdots$ be the positive integers with at most two prime factors, counted
with multiplicity (that is, $\Omega(u_k) \le 2$). Is it true that

$$\limsup_{k\to\infty} \frac{u_{k+1}-u_k}{\log k} = \infty \;?$$

The statement counts prime factors with multiplicity, as in
[OEIS A037143](https://oeis.org/A037143) (linked from the problem page).

The result is a complete, machine-checked proof, by a route different from Liam Price's
earlier proof claim. Everything used beyond Mathlib, including the input from OpenAI's work
on long gaps between primes, is proved in [`lean/`](lean/); nothing is assumed.

- Problem page: T. F. Bloom, Erdős Problem #1139, <https://www.erdosproblems.com/1139>, accessed 2026-12-25
- Forum thread: <https://www.erdosproblems.com/forum/thread/1139>
- Formal statement (google-deepmind/formal-conjectures):
  <https://google-deepmind.github.io/formal-conjectures/FormalConjectures/ErdosProblems/1139.html>
- Key input, OpenAI, *Improved Long Gaps Between Primes*:
  <https://cdn.openai.com/pdf/51126fac-1b68-4128-9666-c908bcc16033/long_gaps.pdf>
- Citation: release 1139-v2.0, Zenodo DOI
  [10.5281/zenodo.24241059](https://doi.org/10.5281/zenodo.24241059)

```

*What it claims and depends on:* Statement, headline claim "complete, machine-checked proof", links and Zenodo DOI; depends on the Lean files and external pages accessed 2026-12-25.

**1139/README.md:100-114**

```text
A local build takes about an hour after the Mathlib cache is downloaded: about 51 minutes for
`LongGapsBetweenPrimes.lean`, plus about 14 minutes for `Erdos1139Cover.lean` and about 21 minutes
for `Erdos1139Sketch.lean` (see [`lean/CHANGES.md`](lean/CHANGES.md)). The
GitHub Actions workflow [`lean-1139.yml`](../.github/workflows/lean-1139.yml) runs the same
build on GitHub's runners. It fails if `sorry`, `admit` or `native_decide` appears in
`LongGapsBetweenPrimes.lean`, `Erdos1139Cover.lean`, `Erdos1139Sketch.lean`,
`Erdos1139Official.lean` or `Statement.lean`.

## AI assistance

The proofs were found with Claude Opus (Anthropic) and checked with ChatGPT (OpenAI), and formalized in Lean with Claude Code; the text was drafted with Claude and ChatGPT. Problem selection, direction and all verification decisions are the author's. Claude is not an author.

The key input is OpenAI's Proposition 1.2 (*Short translates*) and its Lean formalization in
[openai/LongGapsBetweenPrimes](https://github.com/openai/LongGapsBetweenPrimes), released in
September 2026. That paper's abstract says "The proof is due to GPT 6 Astra."
```

*What it claims and depends on:* Build and CI wording, AI-assistance statement and the quotation from OpenAI's abstract.

**1139/README.md:116-143**

```text
## Independent check

[Erdős Problem a Day](https://erdosproblemaday.com/day/1139-eberwein-lean-proof-rebuilt)
rebuilt release 1139-v2.0 on 16 November 2026 and confirmed that `erdos_1139` depends
only on `propext`, `Classical.choice` and `Quot.sound`. They checked the statement against
Formal Conjectures' statement compiled with only Mathlib in scope, and Lean rejected the
proof at three altered statements. Their check is a machine check.

## Prior work and credits

On the [forum thread](https://www.erdosproblems.com/forum/thread/1139), Przemek Chojecki
reformulated the problem as a 2-fold covering problem on 28 January 2026
([post](https://www.erdosproblems.com/forum/thread/1139#post-3873)), and comments by Chojecki and
Terence Tao related it to Erdős–Rankin and Maynard / Ford–Green–Konyagin–Tao prime-gap methods
and to Problem #689; Woett surveyed the literature. gavinsherry posted covering criteria on
29 April 2026 ([gist](https://gist.github.com/gavinsherry/59208407035b37acc83b4165305a88b5)).
Liam Price posted a proof produced with GPT Pro on 19 June 2026, using Green–Tao's theorem on
linear equations in primes through a hypergraph covering, and submitted it as a
[proof claim](https://www.erdosproblems.com/forum/thread/1139/proof-claims) on 15 July 2026;
Nat Sothanaphan reported a screening that found a typo, and we know of no verification of it.
Linmiao Xu posted a Lean proof on 5 October 2026 conditional on a hypothesis standing in for the
Green–Tao theorem. The Lean proof here was archived on Zenodo on 15 November 2026
([10.5281/zenodo.24241059](https://doi.org/10.5281/zenodo.24241059)) and is credited to Logan
Eberwein by
[Erdős Problem a Day](https://erdosproblemaday.com/day/1139-eberwein-lean-proof-rebuilt).
Bruce Lee registered a Lean proof on Palomar on 24 November 2026
([entry](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-24-000011)); it follows a
third route, neither Price's nor this one.
```

*What it claims and depends on:* Independent check by EPAD and prior-work credits, with dates and the "we know of no verification" wording.


## Clique factors README (`clique-factors/README.md`)

**clique-factors/README.md:1-15**

```text
# Clique factors: the Balogh–Kostochka–Treglown conjecture for two deficient vertices and for m ≤ 3

Author: Logan Eberwein, Independent Researcher, ORCID 0009-0004-5650-9313

## Results

The headline results:

- **Two deficient vertices, every r ≥ 2 and m ≥ 1:** BKT(r,m) and d₃ ≥ (r−1)m give a K_r-factor (`bkt_two_deficient`).
- **The conjecture for m ≤ 3, every r ≥ 2** (`bkt_m_le_three`).
- **The conjecture for m = 4, every r ≥ 2** (`Cert.bkt_four`; r = 3 is also Li–Zhang, arXiv:2612.07708). This is not yet in the paper; see [BKT-M4-NOTES.md](BKT-M4-NOTES.md).

The complement form behind them is `twoHigh` (D(u) ≤ 2m−2, D(w) ≤ 2m−3, all other degrees ≤ m−1 give an equitable colouring). See also [TWO-DEFICIENT-NOTES.md](TWO-DEFICIENT-NOTES.md), whose section 5 is not part of the verified results.

[notes/](notes/README.md) holds unrefereed written proofs that go further (three deficient vertices). They are not among the results of this folder.
```

*What it claims and depends on:* Title, author, headline results, note on unrefereed notes.

**clique-factors/README.md:32-34**

```text
Theorem B is the case of the Balogh–Kostochka–Treglown conjecture (Electron. J. Combin. 2013, Conjecture 7) in which at most one vertex has degree below (r−1)m; `bkt_two_deficient` extends it to two such vertices. For r = 2 it follows from Chvátal's theorem and for r = 3 from Li–Zhang (arXiv:2612.07708); for r ≥ 4 we found no prior result implying it. The conjecture for m ≥ 5 is not settled here.

We found no earlier formalization of the Hajnal–Szemerédi theorem in Lean, Isabelle or Coq; Mathlib v4.37.1 lists only its title.
```

*What it claims and depends on:* Novelty wording ("we found no prior result"; "no earlier formalization").

**clique-factors/README.md:36-44**

```text
## A conditional step for general m (not a result about BKT by itself)

`AllM.a_one_impossible` (in `lean/CliqueFactors/AllM/`) says that, for every m ≥ 5, a counterexample to the rooted statement cannot have only one accessible class in every state. It is **conditional** on three hypotheses that are not proved here:

- BKT(·, m−1),
- BKT(·, m−2),
- the rooted statement for classes of size r−1.

An induction on m and r is meant to discharge them. That induction is not finished, so the theorem proves no new case of the conjecture. In the Lean statement `n` is m−1, `k` is r, the first two hypotheses are `BKTq α n` and `BKTq α (n - 1)`, and the third is `Rooted F Z H ι n (k - 1)`.
```

*What it claims and depends on:* Conditional step wording: says AllM.a_one_impossible proves no new case.

**clique-factors/README.md:67-69**

```text
## Verification

Everything above is formalized in `lean/` (Lean 4.37.1, Mathlib v4.37.1). `lake build` succeeds with no `sorry`, `admit`, new axiom, `unsafe` or `native_decide`; every theorem depends only on `propext`, `Classical.choice` and `Quot.sound` (see `lean/axioms.txt`).
```

*What it claims and depends on:* Verification claim.

**clique-factors/README.md:87-91**

```text
## AI use

The proofs were found and checked with Claude Opus (Anthropic), and formalized in Lean with Claude Code; the text was drafted with Claude Sonnet. Problem selection, direction and all verification decisions are the author's. Claude is not an author.

The proof of Theorem A adapts the method of Kierstead and Kostochka; the proof of Theorem 7.1 is Li and Zhang's.
```

*What it claims and depends on:* AI-use statement and credits to Kierstead-Kostochka and Li-Zhang.

**clique-factors/README.md:93-99**

```text
## References

- J. Balogh, A. Kostochka, A. Treglown, On perfect packings in dense graphs, Electron. J. Combin. 20 (2013).
- A. Hajnal, E. Szemerédi, Proof of a conjecture of P. Erdős, in Combinatorial Theory and its Applications (1970).
- H. A. Kierstead, A. V. Kostochka, A short proof of the Hajnal–Szemerédi theorem on equitable colouring, Combin. Probab. Comput. 17 (2008) 265–270.
- M. Li, L.-P. Zhang, The triangle case of the Balogh–Kostochka–Treglown conjecture and a directed extension, arXiv:2612.07708 (2026).
- A. Treglown, A degree sequence Hajnal–Szemerédi theorem, arXiv:1412.1774.
```

*What it claims and depends on:* References.


## Hypergraph transversals README (`hypergraph-transversals/README.md`)

**hypergraph-transversals/README.md:1-12**

```text
# Transversals of 5-uniform hypergraphs

Upper and lower bounds on the transversal number τ of 5-uniform hypergraphs, formalized in Lean 4.
n is the number of vertices, m the number of edges, τ the smallest number of vertices meeting every
edge.

Author: Logan Eberwein, Independent Researcher, ORCID 0009-0004-5650-9313

Papers: [degree three](../papers/degree-three-hypergraphs/paper.pdf),
[the Tuza constant](../papers/tuza-constant-five/paper.pdf).

## Results (all machine-checked, no hypotheses)
```

*What it claims and depends on:* Title, author, papers, "all machine-checked, no hypotheses".

**hypergraph-transversals/README.md:85-86**

```text
axiom, `unsafe` or `native_decide`; the final theorems depend only on `propext`, `Classical.choice`
and `Quot.sound` (`lean/axioms.txt`).
```

*What it claims and depends on:* Verification claim.

**hypergraph-transversals/README.md:97-107**

```text
## AI use

The proofs were found and checked with Claude Opus (Anthropic), and formalized in Lean with Claude Code; the text was drafted with Claude Sonnet. Problem selection, direction and all verification decisions are the author's. Claude is not an author.

## References

- M. A. Henning and A. Yeo, *Transversals in regular uniform hypergraphs*, J. Graph Theory 105 (2024), 468–485 (Conjectures 12 and 13).
- M. A. Henning and A. Yeo, *Transversals in Hypergraphs* (Springer), Conjecture 18.6, a second reference.
- E. Shan, Upper bounds on the transversal number of intersecting hypergraphs and applications to finite geometry, arXiv:2612.20621 (2026).
- J. M. Campbell, On a problem of Erdős and Tuza concerning hypergraph transversals, arXiv:2612.09852 (2026). The gadget idea and Lemma B extend this paper's Lemmas 2 and 4.
- M. Stehlík, critical hypergraphs satisfy m ≥ 2τ − 1 (as cited by Campbell).
```

*What it claims and depends on:* AI-use statement and references, including arXiv numbers from 2026.


## Type B moduli README (`type-b-moduli/README.md`)

**type-b-moduli/README.md:1-12**

```text
# Real-rootedness for the type B analogue of the moduli space M(0,n+1)

**Author:** Logan Eberwein, Independent Researcher, ORCID
[0009-0004-5650-9313](https://orcid.org/0009-0004-5650-9313)

Proof of Conjecture 4.13 of Ferroni, Pagaria and Vecchi (arXiv:2603.01956v3): for n ≥ 2 the
Poincaré polynomial B_n has n − 1 simple negative roots, strictly interlaced with those of B_{n+1};
its coefficients are ultra-log-concave.

- Paper: [`../papers/type-b-moduli/paper.pdf`](../papers/type-b-moduli/paper.pdf)
- Lean: [`lean/`](lean/) — `TypeB.conjecture_4_13`, `TypeB.B_splits`, `TypeB.B_ultraLogConcave`,
  `TypeB.newton`
```

*What it claims and depends on:* Title, author, result summary, paper and Lean pointers.

**type-b-moduli/README.md:24-26**

```text
What is **not** formalized: that B_n, defined by the recursion, is the Poincaré polynomial of the
type B moduli space. That is Theorem 4.11 of Ferroni, Pagaria and Vecchi, cited by the paper, so the
statement about even Betti numbers rests on it.
```

*What it claims and depends on:* What is not formalized.

**type-b-moduli/README.md:28-31**

```text
## Verification

B_n is defined in Lean by the published recursion. Lean 4.37.1, Mathlib v4.37.1; no `sorry`,
added axiom or `native_decide`; axioms used: `propext`, `Classical.choice`, `Quot.sound`.
```

*What it claims and depends on:* Verification claim.

**type-b-moduli/README.md:39**

```text
**AI use:** The proofs were found with Claude Opus (Anthropic) and formalized in Lean with Claude Code; the text was drafted with Claude Sonnet. Problem selection, direction and all verification decisions are the author's. Claude is not an author.
```

*What it claims and depends on:* AI-use statement.


## Square covering README (`square-covering/README.md`)

**square-covering/README.md:1-27**

```text
# Squares of side greater than k cannot be covered by k² + 1 unit squares

**Author:** Logan Eberwein, Independent Researcher, ORCID
[0009-0004-5650-9313](https://orcid.org/0009-0004-5650-9313)

**AI use:** The proofs were found and checked with Claude Opus (Anthropic), and formalized in Lean with Claude Code; the text was drafted with Claude Sonnet. Problem selection, direction and all verification decisions are the author's. Claude is not an author.

## Result

The paper is [`../papers/square-covering/paper.pdf`](../papers/square-covering/paper.pdf) ([source](../papers/square-covering/paper.tex)); it was formerly `proof.pdf` in this folder.
It proves `S(k² + 1) = k` for every `k ≥ 3`, where `S(n)` is
the supremum of the sides of squares coverable by `n` closed unit squares that may rotate and
translate.

* **`k ≥ 5`: new, as far as we know.**
* `k = 3, 4`: new proofs of known results (Januszewski 2009; Sriswasdi,
  [arXiv:2609.15876](https://arxiv.org/abs/2609.15876)).
* `k = 1, 2`: known, cited, not formalized.

This is the statement listed as Soifer's conjecture on the Open Problem Garden. Soifer's stronger
form, that `k² + O(1)` unit squares are not enough, is not addressed by the work in this folder. It is
proved for all sufficiently large `n` in the Lean development
[lean4human/L4H-…-UnitSquareCoverExcessTendsToInfinity](https://github.com/lean4human/L4H-20261216-232551-51B7-UnitSquareCoverExcessTendsToInfinity)
(commit `cd6e110`): for every `K` there is an `N` such that for all `n ≥ N` no square of side greater
than `n` is covered by `n² + K` unit squares. Our result covers every `k ≥ 3` for `n² + 1`. We built
it with its pinned toolchain (Lean 4.35.0); its final theorem `wishpool_solution` depends only on
`propext`, `Classical.choice` and `Quot.sound`.
```

*What it claims and depends on:* Title, author, AI-use, novelty claims ("k >= 5 new, as far as we know"), and the other Lean development credited.

**square-covering/README.md:29-41**

```text
## k² + 2 (in progress)

The aim is `S(k² + 2) = k` for every `k ≥ 3`. **It is not yet proved in Lean for `k ≥ 7`:** one of the
two inequalities it needs, `CornerInequality`, is checked only outside Lean.

| Part | Range | Status |
|---|---|---|
| `S(11) = 3`, `S(18) = 4`, `S(27) = 5`, `S(38) = 6` (`SquareCover.Grid12.K3.S11`, `K4.S18`, `K5.S27`, `K6.S38`) | k = 3–6 | [Proved] in Lean, no assumptions |
| The layer measure has total mass `k² + 2.279` (`SquareCover.Layer.layer_mass`) | k ≥ 6 | [Proved] in Lean |
| Counting principle for that measure (`SquareCover.Layer.tolerant_principle`, `count_patches`) and `SquareCover.Layer.S_layer` | k ≥ 6 | [Proved] in Lean **assuming** the two inequalities below |
| `SquareCover.Layer.SideInequality`: a square missing the corner patches has mass at most 1 (`SquareCover.Layer.Side.sideInequality`) | k ≥ 6 | [Proved] in Lean |
| `SquareCover.Layer.CornerInequality`: every square has mass at most `1 + 1/500` | k ≥ 6 | [Computed]: integer box certificate; not yet in Lean |
| `S(k² + 2) = k` (`SquareCover.S_sq_add_two_of_inequalities`) | k ≥ 3 | [Proved] in Lean **assuming** `CornerInequality` and `SideInequality` for k ≥ 7 |
```

*What it claims and depends on:* k^2+2 status: says what is not yet proved in Lean.

**square-covering/README.md:43-60**

```text
## k² + 3

| Statement | Range | Status |
|---|---|---|
| 12 unit squares cover a square of side 3.007, so `S(12) > 3` (`SquareCover.C3.S12_gt_three`) | k = 3 | [Proved] in Lean |
| `S(28) = 5`, `S(39) = 6`, `S(52) = 7`, `S(67) = 8`, `S(84) = 9` (`SquareCover.S28`, `S39`, `S52`, `S67`, `S84`) | k = 5–9 | [Proved] in Lean |
| `S(k² + 3) = k` | k ≥ 10 | [Computed]: exact integer checks in [`certificates-c3/`](certificates-c3/). **Not proved in Lean:** it depends on the open statements boxR_sound, boxS_sound, side_tiny and cover_bound_large, stated with `sorry` in `lean/SquareCover/Sound/AffStatements.lean` |
| `S(19) = 4` | k = 4 | Open |

The counterexample to `S(12) = 3` is not ours first: a cover of a square of side `3.01362…` by 12 unit
squares, larger than our 3.007, was found earlier by R. Chi and is reported on
[MathWorld](https://mathworld.wolfram.com/SquareCovering.html) (citing Pegg, 2026). The `certificates-c3` checks were not run again here. The principles used with them
(`SquareCover.C3.uniform_principle`, `count_patches`, `tolerant_principle`, `no_two_sides`) are proved
in Lean, and `lean/C3AxiomCheck.lean` lists their axioms.

The case k = 2 (`S(6) = 2`) is not part of this work: it was conjectured by Dósa, Lángi and Tuza
([arXiv:2601.16535](https://arxiv.org/abs/2601.16535), Conjecture 1.1) and proved, partly by computer,
in a preprint of Chao Xu and Yajie Zhao ([arXiv:2612.22711](https://arxiv.org/abs/2612.22711)).
```

*What it claims and depends on:* k^2+3 status, credit to R. Chi/MathWorld and to Xu-Zhao for k = 2.


## three-threads README (`partial/three-threads/README.md`)

**partial/three-threads/README.md:1-11**

```text
# three-threads, version 6 (29 December 2026)

Changes since version 5 (Sections 3.13 to 3.15):
* Proved: for three rows with two corners, removing a corner interlaces in three of the four cases: both corners of (a,b,b), and row 3 of (a,a,b); also row 2 of (a,a,1). It follows from four explicit identities (Theorem 3.29), without induction.
* Open: row 2 of (a,a,b), b >= 2. Proved only at zeros with |t| >= 4/(a s(s-1)), s = a-b. Computed: all 280 shapes with at most 60 cells interlace.
* Negative: no quadratic (determinant) relation among K, A, B with coefficients of degree <= 2 in t.
* Orders of the corners: removing in order of decreasing height i+j is right for all 4,962 shapes tested with 3 or 4 corners (size <= 24 and <= 23), but fails first at (9,6,5,5) and (8,6,4,3,3). No exact rule for four or more corners.
* Literature: what the Neggers-Stanley results give for natural descents (Section 3.15). A naturally labelled Ferrers poset is graded only if all corners have the same height.
* Lean: `lean/ThreeRowCorners.lean` (the four identities, for all integers b, s, m).

Lean and Mathlib versions: every file listed in `lean/build.sh` and `lean/five_rows/`, including `TwoCorner.lean` and `ThreeRowCorners.lean`, compiles with Lean 4.36.0 (commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9) and also, with no source change, with Lean 4.37.1, and uses the core library only. They do not import Mathlib, so there is no Mathlib version. `BoxLemma.lean` (box lemma), `Shapes.lean`, `ThreeRows.lean` (Theorem 3.5), `ChainBox.lean` (Lemma 3.9) and `MathlibStatements.lean` (target statements with `sorry`) compile with Lean 4.37.1 and Mathlib v4.37.1, the versions pinned in `../../square-covering/lean`.
```

*What it claims and depends on:* Version 6 change notes with Proved/Open/Negative labels and Lean version statement.

**partial/three-threads/README.md:27-29**

```text
Stembridge immanants, long cycles, natural descents, balanced arrays. The paper is `paper/three-threads.pdf` (source `.tex`).
Labels in the paper: **[Proved]** full argument given; **[Computed]** checked only in the stated range; **[Conjecture]** unproved.
Nothing here is refereed.
```

*What it claims and depends on:* Description, labels and "Nothing here is refereed".


## Erdos-Sos alternative proof README (`partial/erdos-sos-alternative-proof/README.md`)

**partial/erdos-sos-alternative-proof/README.md:1-7**

```text
# A weighted vertex form of the Erdős–Sós theorem

**Label: [Proved], checked in Lean.** The theorem is not new and this is not a priority claim. It is a second induction statement for a problem that was already solved.

**Novelty of Claim W: possibly new, not a priority claim.** The weighted inequality below was not found in the published proofs that were checked, but the original GPT-6 Astra write-up and H. Wu's manuscript were not available to check.

**Status of the problem.** The Erdős–Sós conjecture was first proved by GPT-6 Astra (FrontierMath Erdős, September 2026) and formalised in Lean by T. Adamczewski ([tadamcz/erdos548](https://github.com/tadamcz/erdos548)). Riordan and Scott then gave a short version of that proof ([arXiv:2609.15893](https://arxiv.org/abs/2609.15893)). The argument here was found with Claude in December 2026, after those proofs were public and with the Riordan–Scott outline in view. It is not independent of them.
```

*What it claims and depends on:* Title, label, priority and novelty statements, status of the problem (GPT-6 Astra, Adamczewski, Riordan-Scott).

**partial/erdos-sos-alternative-proof/README.md:44-48**

```text
## Referee report on the previous version of this note

- **No step was false.** The weakest step was the proof of Lemma A, steps 3(ii) to 5 (a case analysis on where the stop falls between slots). It is correct, but steps 4 and 5 silently used the boundary cases r* = 0 and r* = a + 1. The proof above replaces it. Lemma B's slot argument is replaced by an exact identity, and Lemma G's optional stopping by induction.
- **Withdrawn or corrected claims:** the first proof was credited to Riordan–Scott, but it is GPT-6 Astra's; "much shorter" is dropped, since the Riordan–Scott argument is about a page; "no literature lookup" contradicted "with its outline in view" and is dropped.
- **Equality on cliques** holds for |T| ≤ n + 1, not for all T.
```

*What it claims and depends on:* Referee-report note on withdrawn or corrected claims.

**partial/erdos-sos-alternative-proof/README.md:73-77**

```text
## AI use

The proof was found and checked with Claude (Anthropic) and formalized in Lean with Claude; the text was drafted with Claude. Problem selection, direction and all verification decisions are the author's. Claude is not an author.

Author: Logan Eberwein, Independent Researcher, ORCID 0009-0004-5650-9313
```

*What it claims and depends on:* AI-use statement and author line.
