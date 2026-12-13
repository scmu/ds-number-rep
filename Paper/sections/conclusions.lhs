\section{Conclusions}

By allowing mixed fractions in a binary number, we have assimilated finger trees into the family of container data structures that correspond to number representations.
Zerolessness in number representation allows constant-time |head|, and redundancy allows amortised constant-time |cons| and |tail|, while using a symmetric representation enables efficient operations on both sides of the sequence.
Mixed-fractional digits allow digit-by-digit, logarithmic-time implementations of addition and |append|.

This pearl was inspired very much by the work of \citet{HinzeSwierstra:22:Calculating}.
The route we took turns out to be slightly different, however.
Hinze and Swierstra presented algebraic rules (referred to as \emph{index transformations}) that generate, from a representation of cardinal numbers (the size of the sequence), a data type representing ordinal indices (positions) --- in other words, calculating a type for |Fin n| from a representation of |n|.
A sequence having size |n| with element type |A| is isomorphic to functions of type |Fin n -> A|.
By \emph{trieifying} this function, one constructs the sequence type and its |lookup| function together.
Operations such as |cons|, |head|, etc., arise afterwards.
By varying number representations, they calculated data types including one-two trees, Braun trees, and a type for random-access lists.
% WYC: One-two trees and Braun trees are based on the same number representations with different index, should we make a distinction?
Near the end of the paper they briefly hinted that finger trees can be derived by starting from a symmetric representation of its size, and trieifying a ``suitable index type''.

We were curious to figure out the details. It turns out that, by allowing fractional digits in a symmetric representation, we can explain the structure of finger trees in terms of cardinal numbers.
While it is possible to calculate, using index transformations, a type of positions, it turns out to be quite awkward to interpret the resulting, rather complex type as ordinal numbers.
Instead, we find it easier to skip the position type and explain |lookup| in by comparison of sizes.
The development of finger tree is driven by wanting to efficiently implement its operations, and discussion of |lookup| comes later.

In this aspect, the style of our work is similar to that of \citet{Claessen:20:Finger}, who gave a comprehensive explanation of finger trees. Starting from regular lists, alterations to the data structure were successively applied, usually motivated by trying to improve the efficiency of certain operations, until finger trees emerge.
\citet{Claessen:20:Finger} employed a symmetric representation much earlier.
He used constructor names like |One|, |Two|, and |Three|, but did not attempt to view the structure as a number representation.
The introduction of |Two|, for example, was motivated by needing a cache to keep enough elements to |cons| into a sublist, which stores pairs.
Claessen discovered that, by employing an operation |chop|, one does not need a |Four| to gain amortised constant-time complexity for mixed |cons| and |tail|.
On our view, the function |chop| helps to break a $1\frac{1}{2}$ into the first $\frac{1}{2}$ and a remaining $1$.
However, we find our explanations easier with the presence of |D4|, and thus decided to keep it.

More examples of data structures that correspond to number representations can be seen in the works of \citet{Okasaki:99:Purely} and Hinze (\citeyear{Hinze:99:Explaining, Hinze:01:Manufacturing}).
\citet{KaplanTarjan:99:Purely} presented a deque that supports |push| and |pop| on both ends, as well as concatenation, all in $O(1)$ time (albeit having a rather large constant factor).
The development of the deque was inspired by a redundant binary representation of numbers, before evolving into rather complex constructions.
The first actual implementation and proof was published around 25 years later by \citet{Viennot:26:Verified},
who commented that ``in the end, the connection between the numeral system and the data structure appears somewhat loose. In particular, a data structure that represents a sequence of $n$ elements does not have the same shape as a representation of the number $n$.''
With our choice of number representation, however, a finger tree does have the same shape as a representation of its size --- just as a cons-list does.