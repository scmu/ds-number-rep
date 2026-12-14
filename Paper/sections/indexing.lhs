\section{Indexing}
\label{sec:indexing}

We return to the lookup problem postponed in Section~\ref{sec:redundant-binary}.
For all the data structures in this pearl, we count elements left-to-right, starting from zero.
Our |lookup| function has the following interface:
\begin{spec}
  lookup : ∀ {A b} → BList A b → Fin (toN b) → A {-"~~,"-}
\end{spec}
where |b| is a numeral indicating the size of the given structure, and the position to be looked up has type |Fin (toN b)|, the type of finite set |{0 ... toN b - 1}|.
In practice, the type for positions is often implemented by some built-in type that supports constant-time arithmetic operations that include at least addition and subtraction, integer division, parity check, and comparison, thus we also assume so when we discuss time complexity.
For clarity, we omit a number of details in the code presented, such as proofs that positions stay within bounds.
The actual definitions can be found in the supplementary code.

\subsection{Lookup in one-sided binary lists}
\label{sec:binary-index}

In a zeroless binary list |one x ∷ xs|, the element |x| is at position |0|.
The tail |xs| contains pairs, and if a pair |(y{-"\!"-}, z)| is located in position |j| in |xs|, |y| and |z| are respectively said to be elements in positions |1 + 2 * j| and |2 + 2 * j| of |one x ∷ xs|.
Therefore, to fetch the element at position |i| where |i /= 0|, we fetch the pair at position |(i - 1) div 2| and use the parity of |i - 1| to select its first or second element.
The situation with |two x y ∷ xs| is similar:
positions |0| and |1| are immediately available, and to look up into the tail the offset is |2| (that is, the |i|th element is in the pair at position |(i - 2) div 2| of the tail):
\begin{spec}
  lookup (one x ∷ xs) 0 = x
  lookup (one _ ∷ xs) i
    | even  (i - 1) = proj₁ (lookup xs ((i - 1) div 2))
    | odd   (i - 1) = proj₂ (lookup xs ((i - 1) div 2))
  lookup (two x y ∷ xs) 0 = x
  lookup (two x y ∷ xs) 1 = y
  lookup (two _ _ ∷ xs) i
    | even  (i - 2) = proj₁ (lookup xs ((i - 2) div 2))
    | odd   (i - 2) = proj₂ (lookup xs ((i - 2) div 2)) {-"~~."-}
\end{spec}
% SCM: Not quite sure about the purpose of this. Commenting it out.
% If the digit holds |d| elements and the tail holds |m| pairs, the list has |d + 2 * m| positions, so every remaining offset is below |2 * m| and its quotient by two is below |m|.

% SCM: either we use a larger example or save some space. Temporarily commenting this out.
% For example, the list
% \begin{spec}
%   one a ∷ two (b , c) (d , e) ∷ nil
% \end{spec}
% represents the sequence |[ a , b , c , d , e ]|.
% To look up position |4|, subtract one at the front digit, leaving offset |3|.
% The recursive lookup at |3 div 2 = 1| returns the pair |(d , e)| from the tail's |two| digit.
% Since |3| is odd, |proj₂| selects |e|.

% Selecting a local element or projecting a pair takes constant time, and each recursive call visits a tail with at most half as many positions.
% Thus lookup in a list of size |N| takes $O(\log N)$ time in the worst case.

% \subsection{Lookup in redundant binary lists}
% \label{sec:redundant-index}

To adapt to the redundant list of Section~\ref{sec:redundant-binary}, we only need to add the clauses for |three|, which contains the elements at positions |0|, |1|, and |2|, and thus the positions in the tail have offset |3|:
\begin{spec}
  lookup (three x y z ∷ xs) 0 = x
  lookup (three x y z ∷ xs) 1 = y
  lookup (three x y z ∷ xs) 2 = z
  lookup (three _ _ _ ∷ xs) i
    | even  (i - 3) = proj₁ (lookup xs ((i - 3) div 2))
    | odd   (i - 3) = proj₂ (lookup xs ((i - 3) div 2)) {-"~~."-}
\end{spec}

In both cases, selecting a local element or projecting a pair takes constant time, and each recursive call reduces the position by half.
Thus lookup in a list of size |N| takes $O(\log N)$ time in the worst case.
Another way to understand the speed up is seeing that the pairs in the tail of the list get successively larger, thus each time we descend into the tail, we can skip elements twice as fast.



%The same bound calculation applies with |d = 3|, and the worst-case cost remains $O(\log N)$.
% Redundancy allows the same sequence to be grouped in different ways; lookup simply follows the grouping of the given list.

\subsection{Lookup in double-ended queues}
\label{sec:symmetric-index}

Extending our discussion to the deque in Section~\ref{sec:sym-binary},
consider, for example, |two x y ⟨ xs ⟩ two w z|, and assume that its size is |N|.
We have immediate access to elements at positions |0| and |1|, namely |x| and |y|, as well as |w| and |z|, elements at  positions |N - 2| and |N - 1|.
Define |opposite k = N - 1 - k|.
The positions of |w| and |z| are respectively |opposite 1| and |opposite 0|.

Let us define |lookup| for deques.
The only position in |[ x ]| is |0|.
Given a deque |f ⟨ xs ⟩ r|, we may immediately fetch elements from the left end:
\begin{spec}
lookup [ x ] 0 = x
lookup (one x ⟨ xs ⟩ r) 0 = x
lookup (two x y ⟨ xs ⟩ r) 0 = x
lookup (two x y ⟨ xs ⟩ r) 1 = y
lookup (three x y z ⟨ xs ⟩ r) 0 = x
lookup (three x y z ⟨ xs ⟩ r) 1 = y
lookup (three x y z ⟨ xs ⟩ r) 2 = z {-"~~,"-}
\end{spec}
as well as the right end:
\begin{spec}
lookup (f ⟨ xs ⟩ one x) (opposite 0) = x
lookup (f ⟨ xs ⟩ two x y) (opposite 0) = y
lookup (f ⟨ xs ⟩ two x y) (opposite 1) = x
lookup (f ⟨ xs ⟩ three x y z) (opposite 0) = z
lookup (f ⟨ xs ⟩ three x y z) (opposite 1) = y
lookup (f ⟨ xs ⟩ three x y z) (opposite 2) = x {-"~~."-}
\end{spec}
In the actual code we cannot use |opposite _| as patterns.
Instead we employed a view-pattern to convert the position to another data structure to be matched.

We recurse in the final clause, where we have to look up into the middle, |xs|.
Let |size f| denotes, for a digit |f|, the number of elements it contains ---
for our |Digit| type it is either |1|, |2|, or |3|.
With |p = size f| and |q = size r|, |xs| contains |(N - p - q) div 2| pairs,
and we are left with those positions |i| such that |p ≤ i < N - q|.
The final clause of |lookup| is given by:
\begin{spec}
  lookup (f ⟨ xs ⟩ r) i  | even  (i - p) = proj₁ (lookup xs ((i - p) div 2))
                         | odd   (i - p) = proj₂ (lookup xs ((i - p) div 2))
    where p = size f {-"~~."-}
\end{spec}
As in the one-sided case, lookup takes $O(\log N)$ time in the worst case.


% SCM: shall we mention that the middle contains |(N - p - q) div 2| pairs? Shall we mention that the last case applies to |i| such that |size f ≤ i < N - size r|?
% WYC: I think we shall, updated above.

% For example, |one a ⟨ [ (b , c) ] ⟩ two d e| has |p = 1|, |q = 2|, and |N = 5|.
% Position |0| selects |a| from the front digit.
% Position |1| is the first middle position: subtracting |p| leaves |0|, so the recursive lookup returns the pair |(b , c)| and |proj₁| selects |b|; position |2| similarly selects |c|.
% Position |3 = opposite 1| returns |d| from the rear digit, and position |4 = opposite 0| returns |e|.

% Selection in either outer digit takes constant time, and each recursive call visits a middle with at most half as many positions.


\subsection{Lookup in finger trees}
\label{sec:finger-index}

The inner parts of all the data structures in this section so far contains successively larger pairs, thus each time we descend, we may skip elements twice as fast.
That is why in the definitions of |lookup|, the position passed to the recursive calls is divided by |2| after subtracting an offset.
The main feature of the finger tree, however, is that the middle part need not store an even number of elements --- there could be pairs and triples.
To locate an element, we need more complex calculation on the sizes to determine how many elements we have skipped.

In the discussion below, |size| is an overloaded function |size| that applies to |Tree|, |Some|, and |FingerTree|, which counts the number of elements in the structure.
For example, |size t = sizeS f| for |t : Tree A n f|.
The function |lookupT| locates the element in a given position in a |Tree|.
On non-leaf nodes, it determines which subtree to descend into by comparing the position |i| against the sizes of subtrees:
\begin{spec}
  lookupT : ∀ {A n f} → Tree A n f → Fin (sizeS f) → A
  lookupT (leaf x) 0 = x
  lookupT (node2 t u) i
    | i < size t           = lookupT t i
    | otherwise            = lookupT u (i - size t)
  lookupT (node3 t u v) i
    | i < size t           = lookupT t i
    | i < size t + size u  = lookupT u (i - size t)
    | otherwise            = lookupT v (i - size t - size u) {-"~~."-}
\end{spec}
The function |lookupS : ∀ {A n d} → Some A n d → Fin (sizeD d) → A| selects a tree within a |Some|-structure in the same way before calling |lookupT|.
Finally, |lookup| on |FingerTree| is defined by:
\begin{spec}
  lookup : ∀ {A n b} → FingerTree A n b → Fin (sizeB b) → A
  lookup [ t ] i = lookupT t i
  lookup (xf ⟨ xs ⟩ xr) i
    | i < size xf            = lookupS xf i
    | i < size xf + size xs  = lookup xs (i - size xf)
    | otherwise              = lookupS xr (i - size xf - size xs) {-"~~."-}
\end{spec}
The offset |i - size xf| is no longer divided by |2|, since positions in the middle still count elements of type |A|.

To efficiently perform the size comparisons, we need to assume that the sizes are cached in every tree node and every level of the spine of |FingerTree|, as in the random-access sequences of \citet{HinzePaterson:06:Finger}.
The size of a newly constructed node or digit can be computed in constant time from the sizes of its components, maintaining these cached sizes does not affect the asymptotic time complexities of the operations discussed earlier.
Each step of |lookup| and |lookupT| thus takes constant time.
A tree at depth |n| holds at least $2^n$ elements, so both the spine and the selected tree have depth $O(\log N)$, and |lookup| takes $O(\log N)$ time in the worst case.
