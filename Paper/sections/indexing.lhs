\section{Indexing}
\label{sec:indexing}

We return to the lookup problem postponed in Section~\ref{sec:redundant-binary}.
For all the data structures in this pearl, we count elements left-to-right, starting from zero.
Our |lookup| function has the following interface:
\begin{spec}
  lookup : ∀ {A b} → BList A b → Fin (toN b) → A {-"~~,"-}
\end{spec}
where |b| is a numeral indicating the size of the given structure, and the position to be looked up has type |Fin (toN b)|, the type of finite set |{0 ... toN b - 1}|.
In practice, the type for positions is often implemented by some built-in type that supports constant-time arithmetic operations that include at least addition and subtraction of small numbers, integer division, and parity check, thus we also assume so.
For clarity, we omit a number of details in the code presented, such as proofs that positions stay within bounds.
The actual definitions can be found in the supplementary code.

\subsection{Lookup in one-sided binary lists}
\label{sec:binary-index}

In a zeroless binary list |one x ∷ xs|, |x| is the element at position |0|.
The list |xs| contains pairs, and if a pair |(y{-"\!"-}, z)| is located in position |j| in |xs|, |y| and |z| are respectively considered in positions |1 + 2 * j| and |2 + 2 * j| of |one x ∷ xs|.
Therefore, to fetch the element at position |i| where |i /= 0|, we first fetch the pair at position |(i - 1) div 2| and then use parity of |i| to select its first or second element.
The situation with |two x y ∷ xs| is similar, with the offset being |i - 2|:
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

To adapt to the redundant list of Section~\ref{sec:redundant-binary}, we only need to add the clauses for |three|, which contains the elements at positions |0|, |1|, and |2|, and thus the positions in the tail have offset |i - 3|:
\begin{spec}
  lookup (three x y z ∷ xs) 0 = x
  lookup (three x y z ∷ xs) 1 = y
  lookup (three x y z ∷ xs) 2 = z
  lookup (three _ _ _ ∷ xs) i
    | even  (i - 3) = proj₁ (lookup xs ((i - 3) div 2))
    | odd   (i - 3) = proj₂ (lookup xs ((i - 3) div 2)) {-"~~."-}
\end{spec}

In both cases, selecting a local element or projecting a pair takes constant time, and each recursive call visits a tail with at most half as many positions.
Thus lookup in a list of size |N| takes $O(\log N)$ time in the worst case.

%The same bound calculation applies with |d = 3|, and the worst-case cost remains $O(\log N)$.
% Redundancy allows the same sequence to be grouped in different ways; lookup simply follows the grouping of the given list.

\subsection{Lookup in double-ended queues}
\label{sec:symmetric-index}

The deque in Section~\ref{sec:sym-binary}, induced by |SBinary|,
is either empty (|nil|), a singleton (|[ x ]|), or |f ⟨ xs ⟩ r|, with front digit |f|, rear digit |r|, and a middle |xs| of pairs.
Zero is the only position in |[ x ]|.
From the left end of |f ⟨ xs ⟩ r|, we might be able to fetch the |0|th, |1|st, and |2|nd elements, depending on what digit |f| is:
\begin{spec}
lookup [ x ] 0 = x
lookup (one x ⟨ xs ⟩ r) 0 = x
lookup (two x y ⟨ xs ⟩ r) 0 = x
lookup (two x y ⟨ xs ⟩ r) 1 = y
lookup (three x y z ⟨ xs ⟩ r) 0 = x
lookup (three x y z ⟨ xs ⟩ r) 1 = y
lookup (three x y z ⟨ xs ⟩ r) 2 = z {-"~~."-}
\end{spec}
Meanwhile, the elements on the right end of |f ⟨ xs ⟩ r| are immediately available too.
Let the size of the deque be |N|, and let |opposite k = N - 1 - k|, that is, the position of the rightmost element is |opposite 0|, and the position of the second to last element is |opposite 1|, etc.
The following cases allows us to fetch elements with the largest positions:
\begin{spec}
lookup (f ⟨ xs ⟩ one x) (opposite 0) = x
lookup (f ⟨ xs ⟩ two x y) (opposite 0) = y
lookup (f ⟨ xs ⟩ two x y) (opposite 1) = x
lookup (f ⟨ xs ⟩ three x y z) (opposite 0) = z
lookup (f ⟨ xs ⟩ three x y z) (opposite 1) = y
lookup (f ⟨ xs ⟩ three x y z) (opposite 2) = x {-"~~."-}
\end{spec}

The final clause of |lookup| applies to positions in the middle, that is, positions |i| such that |p ≤ i < N - q|:
\begin{spec}
  lookup (f ⟨ xs ⟩ r) i
    | even  (i - p) = proj₁ (lookup xs ((i - p) div 2))
    | odd   (i - p) = proj₂ (lookup xs ((i - p) div 2))
    where p = size f {-"~~."-}
\end{spec}
Here |size f| denotes, for a digit |f|, the number of elements it contains ---
for this data structure it is either |1|, |2|, or |3|.
As before, to perform |lookup| in the middle, we subtract the front digit's size to obtain |j = i - p|, look up pair |j div 2|, and select an element by the parity of |j|.

% SCM: shall we mention that the middle contains |(N - p - q) div 2| pairs?

For example, |one a ⟨ [ (b , c) ] ⟩ two d e| has |p = 1|, |q = 2|, and |N = 5|.
Position |0| selects |a| from the front digit.
Position |1| is the first middle position: subtracting |p| leaves |0|, so the recursive lookup returns the pair |(b , c)| and |proj₁| selects |b|; position |2| similarly selects |c|.
Position |3 = opposite 1| returns |d| from the rear digit, and position |4 = opposite 0| returns |e|.

% Selection in either outer digit takes constant time, and each recursive call visits a middle with at most half as many positions.
As in the one-sided case, lookup takes $O(\log N)$ time in the worst case.

\subsection{Lookup in finger trees}
\label{sec:finger-index}

In the containers above, the tail or middle stores pairs, so lookup locates a pair by halving the offset and selects within it by parity.
In a finger tree, the components have varying sizes: a |Tree A n f| holds |sizeS f| elements, as determined by its fraction |f|.
Halving and parity are therefore replaced by comparisons against these sizes.
We extend |size| to trees, digits, and finger trees, counting elements of type |A|; thus |size t = sizeS f| for |t : Tree A n f|.
Within a tree, lookup descends into the child whose range contains the position:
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
A function |lookupS : ∀ {A n d} → Some A n d → Fin (sizeD d) → A| selects a tree within a digit in the same way and continues with |lookupT|.
Along the spine, the position is compared against the sizes of the front digit and the middle:
\begin{spec}
  lookup : ∀ {A n b} → FingerTree A n b → Fin (sizeB b) → A
  lookup [ t ] i = lookupT t i
  lookup (xf ⟨ xs ⟩ xr) i
    | i < size xf            = lookupS xf i
    | i < size xf + size xs  = lookup xs (i - size xf)
    | otherwise              = lookupS xr (i - size xf - size xs) {-"~~."-}
\end{spec}
Unlike the earlier definitions, the offset into the middle is not halved: the middle holds deeper trees, and its positions still count elements of type |A|.

Computing a size such as |sizeS f| by traversing the fraction |f| takes time linear in the number of elements.
We therefore assume that sizes are available in constant time, for instance by caching the size in every tree node and at every level of the spine, as in the random-access sequences of \citet{HinzePaterson:06:Finger}.
Each step along the spine or down a tree then takes constant time.
A tree at depth |n| holds at least $2^n$ elements, so both the spine and the selected tree have depth $O(\log N)$, and lookup takes $O(\log N)$ time in the worst case.
