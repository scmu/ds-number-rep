\section{Conclusions}

By allowing mixed fractions in a binary number, we have assimilated the finger tree into the family of container data structures that correspond to number representations.
The zerolessness and redundancy in number representation allow amortised constant-time complexity of |cons|, |head|, and |tail|.
Using a symmetric representation generalised the data structure to a deque.
Mixed-factional digits allow an digit-by-digit, logarithm-time implementation of addition, as well as |append|.

This pearl was inspired by that of \citet{HinzeSwierstra:22:Calculating}, where
they discussed algebraic rules that, from a number representation, give rise to a data type representing indices (positions) --- that is, calculating a type for |Fin n| from the representation of |n|.
Once we have the type for positions, by \emph{trieifying} the |lookup| function, we get a container data structure.
With varying number representations and decisions on creating the position type, they covered data types including one-two trees, Braun trees, and a type for random-access array.
Near the end of the paper they hinted at the possibility of extending the discussion to finger trees.
For this pearl, we find it easier to explain |lookup| in terms of arithmetic operations on the positions, and thus omitted discussions on the type for |Fin n|.
\citet{Claessen:20:Finger} gave a comprehensive explanation of finger trees without references to number representations.
They found that, by employing, in the definition of |tail|, an operation |chop| that moves elements around, they do not need the digit |D4| to gain amortised constant-time complexity.
In constrast, with numbers be the main focus, we find the explanation easier with the presence of digit |D4|.
\todo{explain this better, or cut it.}

\todo{temporary}
\citet{KaplanTarjan:99:Purely} presented a deque that supports |push| and |pop| on both ends, as well as concatenation, all in $O(1)$ time (albeit having a rather large constant factor), but without |lookup|.
The development of the deque was inspired by a redundant binary representation of numbers, before evolving into a construction so complex that the world has to wait for 25 years to see the first actual implementation and proof by \citet{Viennot:26:Verified}.
Having worked hard to decypher the data structure, they commented that ``in the end, the connection between the numeral system and the data structure appears somewhat loose. In particular, a data structure that represents a sequence of $n$ elements does not have the same shape as a representation of the number $n$.''
