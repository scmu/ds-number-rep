\section{Introduction}
\label{sec:intro}

Every introductory course to functional programming should mention that (cons)-lists are closely related to the unary representation of natural numbers.
Recall their definitions:\\[-0.8\baselineskip]
\begin{minipage}[t]{0.45\textwidth}
\begin{code}
  data ℕ : Set where
    Zero  : ℕ
    Suc   : ℕ → ℕ {-"~~,"-}
\end{code}
\end{minipage}
\begin{minipage}[t]{0.45\textwidth}
\begin{code}
  data List (a : Set) : Set where
    Nil   : List a
    Cons  : a → List a → List a {-"~~."-}
\end{code}
\end{minipage}
\\
The type |List a| is obtained by ornamenting the |Suc| constructor of |ℕ| with a value of type |a|;
by traversing a list, replacing |Nil| and |Cons| respectively by |Zero| and |Suc|, and removing the ornament, we get an |ℕ| back, which is also the length of the list.
Many operations on lists have their natural-number counterparts: |tail| is decrementing by one, and list |append| is addition.
By indexing lists by unary natural numbers, we get the type |Vec| --- length-constrained lists, whose |append| operation has only one ``reasonable'' definition enforced by its type.

This correspondence extends to other representations of natural numbers.
As noted by \citet{Okasaki:99:Purely}, data structures resembling numerical representations are surprisingly common, but the connection is not often made explicit.
Okasaki devoted an entire chapter to such data structures and presented several implementations of one-sided random-access lists, based on different representations of binary numbers, that support |cons|, |head|, and |tail| in $O(1)$ worst-case time, and |lookup| in $O(\log n)$ worst-case time.
% \citet{KaplanTarjan:99:Purely} presented a deque that supports |push| and |pop| on both ends, as well as concatenation, all in $O(1)$ time (albeit having a rather large constant factor), but without |lookup|.
% The initial development of the deque was inspired by a redundant binary representation of numbers, before evolving into a much more complex construction.
Knowing that a container data structure corresponds to a number representation allows us to understand the former at a more abstract level.
Implementations of its operations often follow the patterns of corresponding operations on numbers, and inherit their time complexities.
Therefore, complex operations can be understood in terms of their numerical counter parts, and the question of how to efficiently implement, for example, |append|, might be answered by thinking about how to design a representation that allows efficient addition of two numbers.

Finger tree \cite{HinzePaterson:06:Finger} is a very versatile data structure for sequences, supporting amortised $O(1)$ access to both ends, $O(\log n)$ |lookup|, and $O(\log n)$ concatenation and splitting --- most of the operations one needs to manipulate a sequence, with a reasonable constant time factor.
It is used in the implementation of {\tt Data.Sequence} in the {\tt containers} library of Haskell.
Meanwhile, finger trees are complicated enough that a number of efforts (e.g \citet{Claessen:20:Finger}) has been made to explain it.
Most of these attempts rationalised the development of finger trees as a series of design decisions on the data structure itself.
Meanwhile, in a paper of \citet{HinzeSwierstra:22:Calculating} where they calculated a series of data structures from number representations, they commented that
``If we trieify a suitable index type based
on [a symmetric number system], we obtain so-called finger trees. But that’s a story to be told elsewhere.''
Do finger trees correspond to some number representation?
And does this correspondence provide an alternative, clear way to understand finger trees?

This pearl attempts to tell the untold story of \citet{HinzeSwierstra:22:Calculating}.
A spoiler: our punchline is that \emph{finger trees arise from a zeroless, redundant, symmetrical representation of binary numbers with mixed-fractional digits}.
The ideas of zeroless, redundant, and symmetric binary representations have been presented before,
while using mixed fractions in digits is a novel idea that we propose.
To make sense of these, however, we will have to give the reader a tour of these concepts in turns.
A zeroless and redundant representation of binary numbers, and the sequence data structure it induces, will be reviewed in Section~\ref{sec:binary}.
A symmetric representation that induces a deque will be discussed in Section~\ref{sec:sym-binary},
before we introduce mixed-fractional digits and explain how that relates to finger trees in Section~\ref{sec:fractional}.
For completeness, we will discuss indexing in Section~\ref{sec:indexing}, before we conclude.
Agda code and proofs are submitted as supplement to this pearl.
