\section{Conclusions}

By allowing mixed fractions in a binary number, we have assimilated the finger tree into the family of container data structures that correspond to number representations.
Zerolessness and redundancy in number representation allow amortised constant-time complexity of |cons|, |head|, and |tail|, while using a symmetric representation enables these operations to efficiently operate on both sides.
Mixed-factional digits allow digit-by-digit, logarithm-time implementations of addition and |append|.

This pearl was inspired very much by the work of \citet{HinzeSwierstra:22:Calculating}.
The routes we took turn out to be slightly different, however.
\citet{HinzeSwierstra:22:Calculating} presented algebraic rules that generate, from a representation of numbers, a data type representing indices (positions) --- in other words, calculating a type for |Fin n| from a representation of |n|.
A sequence having size |n| with element type |A| is isomorphic to functions of type |Fin n -> A|.
By \emph{trieifying} this function, one construct the container data type and its |lookup| function together.
Operations such as |cons|, |head|, etc., are discussed afterwards.
By varying number representations (all of them one-sided), they calculated data types including one-two trees, Braun trees, and a type for random-access array.
Near the end of the paper they briefly hinted that finger trees can be derived by starting from a symmetric representation of its size, and trieifying a ``suitable index type''.

We were curious to find out whether that works, and it turns out that, in addition to symmetricity, we need fractional digits to explain the structure of finger trees in terms of numbers.
While it is possible to calculate a type of positions that corresponds to such numbers, the resulting type is rather complex and not easily comprehensible as numerical indices.
Instead, we find it easier to skip the position type and explain |lookup| in by comparison of sizes.
The development of finger tree is driven by wanting to efficiently implement its operations, and discussion of |lookup| comes later.

In this aspect our work follows a style similar to that of \citet{Claessen:20:Finger}, who gave a comprehensive explanation of finger trees. Starting from regular lists, alterations are successively applied, usually motivated by trying to improve the efficiency of certain operations, until we end up with finger trees.
The development of \citet{Claessen:20:Finger} proceeded without references to number representations.
They found that, by employing an operation |chop| that moves elements around, they do not need the digit |D4| to gain amortised constant-time complexity for mixed |cons| and |tail|.
In contrast, with numbers be the main focus of this pearl, we find the explanation easier with the presence of digit |D4|.
\todo{explain this better, or cut it.}

\todo{temporary}
\citet{KaplanTarjan:99:Purely} presented a deque that supports |push| and |pop| on both ends, as well as concatenation, all in $O(1)$ time (albeit having a rather large constant factor), but without |lookup|.
The development of the deque was inspired by a redundant binary representation of numbers, before evolving into a construction so complex that the world has to wait for 25 years to see the first actual implementation and proof by \citet{Viennot:26:Verified}.
Having worked hard to decypher the data structure, they commented that ``in the end, the connection between the numeral system and the data structure appears somewhat loose. In particular, a data structure that represents a sequence of $n$ elements does not have the same shape as a representation of the number $n$.''
