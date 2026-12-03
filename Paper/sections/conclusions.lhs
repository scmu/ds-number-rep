\section{Conclusions}

By allowing mixed fractions in a binary number, we have included the finger tree into the family of container data structures that correspond to number representations.

This pearl was inspired by that of \citet{HinzeSwierstra:22:Calculating}, where they
\todo{compare their treatment of indexes and ours}.

\todo{temporary}
\citet{KaplanTarjan:99:Purely} presented a deque that supports |push| and |pop| on both ends, as well as concatenation, all in $O(1)$ time (albeit having a rather large constant factor), but without |lookup|.
The development of the deque was inspired by a redundant binary representation of numbers, before evolving into a construction so complex that the world has to wait for 25 years to see the first actual implementation and proof by \citet{Viennot:26:Verified}.
Having worked hard to decypher the data structure, they commented that ``in the end, the connection between the numeral system and the data structure appears somewhat loose. In particular, a data structure that represents a sequence of $n$ elements does not have the same shape as a representation of the number $n$.''
