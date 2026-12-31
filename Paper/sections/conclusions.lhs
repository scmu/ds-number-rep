\section{Conclusions}

By allowing mixed fractions in a binary number, we have assimilated finger trees into the family of container data structures that correspond to number representations.
Zerolessness in number representation allows constant-time |head|, redundancy allows amortised constant-time |cons| and |tail|, and using a symmetric representation enables efficient operations on both sides of the sequence.
Mixed-fractional digits allow digit-by-digit, logarithmic-time implementations of addition and |append|.

This pearl was inspired very much by the work of \citet{HinzeSwierstra:22:Calculating}.
The route we took turns out to be slightly different, however.
Hinze and Swierstra presented algebraic rules (referred to as \emph{index transformations}) that generate, from a representation of cardinal numbers (the size of the sequence), a data type representing ordinal indices --- in other words, calculating a type for |Fin n| from a representation of |n|.
A sequence having size |n| with element type |A| is isomorphic to functions of type |Fin n -> A|.
By \emph{trieifying} this function, the sequence type and its |lookup| function can be constructed hand-in-hand.
Operations such as |cons|, |head|, etc., arise afterwards.
By varying number representations and interpretations of indices, Hinze and Swierstra calculated data types including one-two trees, Braun trees, and a type for random-access lists.
% WYC: One-two trees and Braun trees are based on the same number representations with different index, should we make a distinction?
% SCM: slightly modified.
Near the end of the paper they briefly hinted that finger trees can be derived from a symmetric representation of its size and trieifying a ``suitable index type''.

We were curious to figure out the details. It turns out that we can explain the structure of finger trees in terms of a symmetric representation of cardinal numbers, if we add the final, missing ingredient --- mixed-fractional digits.
While it is possible to calculate, using Hinze and Swierstra's approach, a type for indices from the fractional number representation, it turns out to be quite awkward to interpret the resulting, rather complex type as ordinal numbers.
Instead, we find it easier to skip the type for indices and explain |lookup| by comparison of sizes.
The development of finger tree is driven by wanting to efficiently implement its operations, and discussion of |lookup| comes later.

In this aspect, the style of our work is similar to that of \citet{Claessen:20:Finger}, who gave a comprehensive explanation of finger trees. Starting from regular lists, alterations to the data structure were successively applied, usually motivated by trying to improve the efficiency of certain operations, until finger trees emerge.
\citet{Claessen:20:Finger} employed a symmetric representation much earlier.
He used constructor names like |One|, |Two|, and |Three|, but did not attempt to view the structure as a number representation.
The introduction of |Two|, for example, was motivated by needing a cache to keep enough elements to |cons| into a sublist, which stores pairs.
Claessen discovered that, by employing an operation |chop|, one does not need a |Four| to gain amortised constant-time complexity for mixed |cons| and |tail|.
From our point of view, we see |chop| as a function that breaks a $1\frac{1}{2}$ into the first $\frac{1}{2}$ and a remaining $1$.
However, we find our explanations easier with the presence of |D4|, and thus decided to keep it.

Plenty of data structures inspired by number representations were proposed.
\citet{KaplanTarjan:99:Purely} presented a deque that supports |push| and |pop| on both ends, as well as concatenation, all in $O(1)$ time (albeit having a rather large constant factor).
The development of the deque was inspired by a redundant binary representation of numbers, before evolving into rather complex constructions.
The first implementation and detailed verification was published around 25 years later by \citet{Viennot:26:Verified},
who commented, however, that ``the connection between the numeral system and the data structure appears somewhat loose.''
% who commented that ``in the end, the connection between the numeral system and the data structure appears somewhat loose. In particular, a data structure that represents a sequence of $n$ elements does not have the same shape as a representation of the number $n$.''
More data structures that correspond to number representations can be seen in the works of \citet{Okasaki:99:Purely} and Hinze (\citeyear{Hinze:99:Explaining, Hinze:01:Manufacturing}).

% With our choice of number representation, however, a finger tree does have the same shape as a representation of its size --- just as a cons-list does.
% SCM: Hmm... I don't think this comparison is necessary. I don't want to make it look like we are challenging Tarjan. :)
%   In fact, I am not sure we need to mention Kaplan & Tarjan. Initially I cited them because I thought
%   we need more examples of data structures that are like numbers. Now I don't think we need them
%   anymore. I still cited Kaplan & Tarjan mainly because I think Viennot et al did some hard work
%   and want to cite them.
