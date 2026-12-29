\section{Fractional digits}
\label{sec:fractional}

What if we allow mixed fractions in digits?

In decimal representation, the digits are integers in $\{0..9\}$, and $987$, for example, denotes $9 \times 10^2 + 8 \times 10 + 7$.
In a decimal number $d_2 d_1 d_0$, the contribution of the two most significant digits is always a multiple of $10$,
just like in |d ⟨ b ⟩ c| in Section~\ref{sec:sym-binary} where the value contained in |b| is always a multiple of $2$.
But if we allow a mixed fraction, say $8\frac{3}{10}$, to be a digit, the same number $987$ could be written $9\,8\frac{3}{10}\,4$, denoting $9 \times 10^2 + 8\frac{3}{10} \times 10 + 4$ --- the two most significant digits now represent $983$!
Pushing it a bit further, $9\frac{21}{100}\, 6\frac{3}{10}\,3$ is yet another representation of $987$.
%
Note that we still want every prefix, with its digits weighted as before, to represent a whole number.
Therefore, the most significant digit in $9\frac{21}{100}\, 6\frac{3}{10}\,3$ may have $100$ as its denominator, while the second digit may only use $10$, not $100$.

Our view is that \emph{Finger trees arise
from symmetrical, redundant, zeroless binary numbers with mixed fractional digits}.
Consider again |m = | |D2 ⟨ D2 ⟨ D1 ⟨ B0 ⟩ D1 ⟩ D1 ⟩ D1| (decimal $17$).
Let |k = D2 ⟨ B0 ⟩ D1| (decimal $3$).
The result of |add m k| can be:
\begin{spec}
   D2 ⟨ D2 ⟨ D1 ⟨ B0 ⟩ D1 ⟩ D2{-"\!\frac{1}{2}"-} ⟩ D1 {-"~~,"-}
\end{spec}
which represents $20$.
The leftmost |D2| and the rightmost |D1| are respectively inherited from |m| and |k|,
while |D2 ⟨ D1 ⟨ B0 ⟩ D1 ⟩ D2{-"\!\frac{1}{2}"-}| in the middle represents $17$.
Let |n = D2 ⟨ D1 ⟨ B0 ⟩ D1 ⟩ D1| (decimal $7$), the result of |add m n| can be:
\begin{spec}
 D2 ⟨ D2 ⟨ D1 ⟨ B0 ⟩ D2{-"\!\frac{3}{4}"-} ⟩ D1 ⟩ D1 {-"~~,"-}
\end{spec}
which represents $24$.
The two |D2|'s on the left are taken from |m| and the two |D1|'s on the right from |n|.
Where is the $15+6$ that we wanted to put in the middle now?
The innermost |D1 ⟨ B0 ⟩ D2{-"\!\frac{3}{4}"-}| contributes $(1+2\frac{3}{4})\times 2^2 = 15$.
Counting also the two digits at depth $1$, we have $15+(2+1)\times 2=21$, as desired.
One can imagine the possibility of a digit-by-digit implementation of |add| that traverses the structures of |m| and |n| while constructing the result.

As in the decimal example, we want the part of the number remaining at each depth to contribute a whole number.
We may thus have halves at depth $1$, quarters at depth $2$, and, in general, multiples of $1/2^n$ at depth $n$.

These ideas will be made precise in the next few sections.

\subsection{Representing fractional digits}

How shall we represent a fractional digit?
The following datatype |Sesq| represents a ``one'' possibly trailed by a fraction number (we loosely adopt the Latin prefix \emph{sesqui} that means ``one and a half'').
The type |Sesq n| is a non-empty tree whose internal nodes may have two or three children, and every leaf, |sone|, sits at the same depth |n|.%
\footnote{The constructor |sone| is written in serif font, to be distinguished from an abstrat number $1$, a constructor in a number representation ($\mathbf{1}$) and in a container type ($\mathbb{1}$).}
\begin{code}
  data Sesq : ℕ → Set where
    sone       : Sesq 0
    [_+_]/2    : ∀ {n} → Sesq n → Sesq n → Sesq (suc n)
    [_+_+_]/2  : ∀ {n} → Sesq n → Sesq n → Sesq n → Sesq (suc n) {-"~~."-}
\end{code}
The intention is that |Sesq n| is a mixed fraction that may appear at depth |n| in a symmetric binary number.
The leaf |sone| is the only ``one'' that may appear at depth $0$ --- no fractions allowed.
At depth |1|, we may have |[ sone + sone ]/2 : Sesq 1|, which corresponds to a digit $1$ in binary representation.
It accommodates two |sone|'s, since the weight of a digit doubles each time we descend a level.
But how shall we accommodate an odd number of |sone|'s?
It is the third constructor that comes into play:
we may also have |[ sone + sone + sone ]/2 : Sesq 1| at depth $1$, which represents $\frac{3}{2} = 1\frac{1}{2}$.

More generally, let the function |sizeS| count the number of |sone|'s in a tree:
\begin{code}
  sizeS : ∀ {n} → Sesq n → ℕ
  sizeS sone             = 1
  sizeS [ f + g ]/2      = sizeS f + sizeS g
  sizeS [ f + g + h ]/2  = sizeS f + sizeS g + sizeS h {-"~~."-}
\end{code}
A tree |f| having type |Sesq n| denotes the dyadic rational |sizeS f / {-"2^n"-}|.
Since such a tree has between $2^n$ and $3^n$ leaves, this value lies between $1$ and $(3/2)^n$.
At depth $1$ it is either $1$ or $1\frac{1}{2}$, but deeper down it may exceed $2$:
with |t = [ sone + sone + sone ]/2|, the tree |[ t + t + t ]/2 : Sesq 2| has $9$ leaves and denotes $\frac{9}{4} = 2\frac{1}{4}$.

\subsection{The symmetric fractional binary}

Compared with Section~\ref{sec:sym-binary}, we allow one more digit, |D4|, for a reason that will become clear when we define decrement.
Each of the digits |D1| to |D4| is indexed by the depth where it may appear, and contains the corresponding number of |Sesq|s:
\begin{code}
  data Digit : ℕ → Set where
    D1 : ∀ {n} → Sesq n                             → Digit n
    D2 : ∀ {n} → Sesq n → Sesq n                    → Digit n
    D3 : ∀ {n} → Sesq n → Sesq n → Sesq n           → Digit n
    D4 : ∀ {n} → Sesq n → Sesq n → Sesq n → Sesq n  → Digit n {-"~~,"-}
  data Binary : ℕ → Set where
    B0     : ∀ {n} → Binary n
    B1     : ∀ {n} → Sesq n → Binary n
    _⟨_⟩_  : ∀ {n} → Digit n → Binary (suc n) → Digit n → Binary n {-"~~."-}
\end{code}
The depth |n| increments as we descend towards the middle.
A whole number is a |Binary 0|.
Its value is obtained by summing the fractional contributions:
\begin{code}
  sizeB : ∀ {n} → Binary n → ℕ
  sizeB B0             = 0
  sizeB (B1 f)         = sizeS f
  sizeB (df ⟨ b ⟩ dr)  = sizeD df + sizeB b + sizeD dr {-"~~,"-}

  toN : Binary 0 → ℕ
  toN = sizeB {-"~~,"-}
\end{code}
where |sizeD : ∀ {n} → Digit n → ℕ| sums up the mixed fractions of a digit.

The function |incL|, which increments a number by $1$ at the left end,
is now a special case of |incL'|, which adds a |Sesq| to a number at the left end:
\begin{code}
  incL : Binary 0 → Binary 0
  incL b = incL' sone b {-"~~,"-}

  incL' : ∀ {n} → Sesq n → Binary n → Binary n
  incL' f B0                     = B1 f
  incL' f (B1 g)                 = D1 f ⟨ B0 ⟩ D1 g
  incL' f (D1 g ⟨ b ⟩ dr)        = D2 f g ⟨ b ⟩ dr
  incL' f (D2 g h ⟨ b ⟩ dr)      = D3 f g h ⟨ b ⟩ dr
  incL' f (D3 g h i ⟨ b ⟩ dr)    = D4 f g h i ⟨ b ⟩ dr
  incL' f (D4 g h i j ⟨ b ⟩ dr)  = D3 f g h ⟨ incL' [ i + j ]/2 b ⟩ dr {-"~~."-}
\end{code}
The last case of |incL'| is the crucial one.
When the leftmost digit is saturated (|D4 g h i j|), we keep |D3 f g h|, pair up the overflowing |i| and |j| into a single next-depth fraction |[ i + j ]/2|, and carry \emph{that} inward with a recursive |incL'|.
The function |incR'|, which adds a |Sesq| at the right end, is defined symmetrically.

While |incL' f| adds a |Sesq| to a number, |decL| removes the leftmost |Sesq| from a number:
\begin{code}
  decL : ∀ {n} → Binary n → Binary n
  decL B0                            = B0
  decL (B1 f)                        = B0
  decL (D2 f g ⟨ b ⟩ dr)             = D1 g ⟨ b ⟩ dr
  decL (D3 f g h ⟨ b ⟩ dr)           = D2 g h ⟨ b ⟩ dr
  decL (D4 f g h i ⟨ b ⟩ dr)         = D3 g h i ⟨ b ⟩ dr
  decL (D1 f ⟨ B0 ⟩ D1 g)            = B1 g
  decL (D1 f ⟨ B1 [ g + h ]/2 ⟩ dr)  = D2 g h ⟨ B0 ⟩ dr
  decL (D1 f ⟨ m@(D1 [ g + h ]/2 ⟨ _ ⟩ _) ⟩ dr) = D2 g h ⟨ decL m ⟩ dr
  {-"\mbox{(... other cases omitted.)}"-}
\end{code}
The cases for |B0|, |B1|, |D2|, |D3|, and |D4| are relatively trivial.
The more interesting cases are those where the leftmost digit is |D1|, where we have to borrow: from the opposite digit if the middle is |B0|, and otherwise by splitting the leftmost |Sesq| of the middle.
This is where |D4| is needed.
Suppose that, instead of |[ g + h ]/2|, we borrowed |[ g + h + i ]/2|.
Splitting it leaves us with |D3 g h i|. Had we stopped at |D3|, the very next increment at the left would cause a carry!
With |D4| available, a carry leaves a |D3| behind, while a borrow from the middle leaves a |D2| or a |D3|.
Neither a carry nor a borrow propagates from either of these digits, and the reasoning of Section~\ref{sec:redundant-binary} still applies.

It can be proved that |incL' f b| does increase the value of |b| by |sizeS f|,
and |decL b| decreases |b| by |leadSize b|, size of the leftmost |Sesq| of |b|:
\begin{code}
incL'-correct : ∀ {n} (f : Sesq n) (b : Binary n)
      → sizeB (incL' f b) ≡ sizeS f + sizeB b {-"~~,"-}
decL-general : ∀ {n} (b : Binary n)
      → sizeB (decL b) ≡ sizeB b ∸ leadSize b {-"~~,"-}
\end{code}
therefore, since the leftmost |Sesq| of a non-empty |Binary 0| must be a |sone|, we have:
\begin{code}
incL-correct  : ∀ (b : Binary 0) → toN (incL b)  ≡ suc (toN b) {-"~~,"-}
decL-correct  : ∀ (b : Binary 0) → toN (decL b)  ≡ pred (toN b) {-"~~."-}
\end{code}

\subsection{Addition}

We are now ready to present a digit-by-digit implementation of addition.
The main idea is that, to add |x| and |y|, we keep the leftmost digit of |x| and the rightmost digit of |y|, while recursively processing the middle.
To maintain the middle part, we generalise addition to a function |add3| that takes three arguments with an extra digit |d| in between:
\begin{code}
add : Binary 0 → Binary 0 → Binary 0
add x y = add3 x D0 y {-"~~."-}
\end{code}
It turns out that one extra digit suffices throughout the recursion!
To start with, however, we have nothing to put between |x| and |y|. We therefore extend |Digit| with a constructor representing $0$:
\begin{code}
  data Digit' : ℕ → Set where
    D0 : ∀ {n} → Digit' n
    D1 : ∀ {n} → Sesq n                             → Digit' n
    D2 : ∀ {n} → Sesq n → Sesq n                    → Digit' n
    D3 : ∀ {n} → Sesq n → Sesq n → Sesq n           → Digit' n
    D4 : ∀ {n} → Sesq n → Sesq n → Sesq n → Sesq n  → Digit' n {-"~~."-}
\end{code}
The type of |add3| is then given by:
\begin{code}
add3 : ∀ {n} → Binary n → Digit' n → Binary n → Binary n {-"~~."-}
\end{code}

%format xf = "{\Var x}_{\mathsf f}"
%format xr = "{\Var x}_{\mathsf r}"
%format yf = "{\Var y}_{\mathsf f}"
%format yr = "{\Var y}_{\mathsf r}"
Given the flexibility of fractional digits, the function |add3| turns out to be surprisingly simple.
Let |addDL : ∀ {n} → Digit' n → Binary n → Binary n| add a digit to a number (by repeatedly calling |incL'|), and let |addDR| be its righthand side counterpart.
The base cases of |add3|, where at least one of the numbers is |B0| or |B1|, are easy to define:
\begin{code}
add3 B0      d y       = addDL d y
add3 (B1 f)  d y       = incL' f (addDL d y)
add3 x       d B0      = addDR x d
add3 x       d (B1 f)  = incR' (addDR x d) f {-"~~."-}
\end{code}
The last case is when both numbers are |_⟨_⟩_|:
\begin{code}
add3 (xf ⟨ x ⟩ xr) d (yf ⟨ y ⟩ yr) = xf ⟨ add3 x (combine xr d yf) y ⟩ yr {-"~~."-}
\end{code}
For this case, |add3| recurses on the middle parts |x| and |y|, and uses an auxiliary function |combine| that squeezes the three digits |xr|, |d|, and |yf| into a single digit.
But is that possible?

Certainly! The function |combine| has type:
\begin{code}
combine : ∀ {n} → Digit n → Digit' n → Digit n → Digit' (suc n)
\end{code}
It is easier to count |Sesq|s than values here: once digits may be fractional, the value of a digit no longer tells us how many |Sesq|s it holds.
In |combine a d b|, each of |a| and |b| holds one to four |Sesq|s of depth |n|, and |d| holds zero to four, so there are between $2$ and $12$ of them in total.
Any such number of |Sesq|s can be split, from left to right, three at a time, until at most four groups of two or three remain.
For example, $10 = 3+3+2+2$.
Thus we have at most four groups, each containing two or three |Sesq|s.
The groups together form a digit from |D1| to |D4| one level deeper --- which certainly fits into a |Digit'|!
The result is never |D0|; we nevertheless give |combine| the result type |Digit'| so that it can be passed directly as the middle argument of |add3|.
By allowing fractions, we may now group three as easily as two.
We have also keep the |Sesq|s in their original order, which will matter once they hold elements.
There is more than one way to do the grouping; the one above uses groups of three wherever it can.
The following are some example cases:
\begin{spec}
  combine (D1 f)      D0           (D1 g)        = D1 [ f + g ]/2
  combine (D1 f)      D0           (D3 g h i)    = D2 [ f + g ]/2 [ h + i ]/2
  combine (D3 f g h)  (D3 i j k)   (D3 l m p)    = D3 [ f + g + h ]/2 [ i + j + k ]/2 [ l + m + p ]/2
  {-"\mbox{(... other cases omitted.)}"-}
\end{spec}
Recall the example of |add m n| at the beginning of Section~\ref{sec:fractional}.
The two successive calls to |combine| yield $(1+1+1)/2 = 1\frac{1}{2}$ and $(1+1\frac{1}{2}+1)/2 = 1\frac{3}{4}$ respectively.
We then reach the base case of |add3|, where |addDR| adds the latter to the rightmost $1$ at depth $2$, giving $2\frac{3}{4}$.

While there are more clever ways to implement |combine|, one may simply enumerate all the cases.
What matters is that |combine| takes constant time.
Each recursive call of |add3| takes us one level deeper into both numbers.
At a base case we have at most five applications of |incL'| or |incR'|, each of which may traverse the remaining digits of the other number.
Since the weight doubles at each level, |add| takes $O(\log N)$ time in the worst case, where $N$ is the sum of the two numbers.
By a lengthy but routine proof one may show that |add| is correct:
\begin{code}
  add-correct : ∀ (x y : Binary 0) → toN (add x y) ≡ toN x + toN y {-"~~."-}
\end{code}

\subsection{Finger trees}

Finger trees are obtained by ornamenting the symmetrical, redundant binary numbers with mixed fractional digits with data.
A fraction |f : Sesq n| induces a tree holding |sizeS f| elements:
\begin{code}
  data Tree (A : Set) : (n : ℕ) → Sesq n → Set where
    leaf   : A → Tree A 0 sone
    node2  : ∀ {n f g}    → Tree A n f → Tree A n g
           → Tree A (suc n) [ f + g ]/2
    node3  : ∀ {n f g h}  → Tree A n f → Tree A n g → Tree A n h
           → Tree A (suc n) [ f + g + h ]/2 {-"~~."-}
\end{code}
The two ways of forming a fraction give us precisely the two kinds of internal node of a finger tree.
The types |Some| and |FingerTree| are respectively induced by |Digit| and |Binary|:
\begin{code}
  data Some (A : Set) (n : ℕ) : Digit n → Set where
   one    : ∀ {f}        → Tree A n f                             → Some A n (D1 f)
   two    : ∀ {f g}      → Tree A n f → Tree A n g                → Some A n (D2 f g)
   three  : ∀ {f g h}    → Tree A n f → Tree A n g → Tree A n h   → Some A n (D3 f g h)
   four   : ∀ {f g h i}  → Tree A n f → Tree A n g → Tree A n h
                         → Tree A n i                             → Some A n (D4 f g h i) {-"~~,"-}

  data FingerTree (A : Set) (n : ℕ) : Binary n → Set where
    nil    : FingerTree A n B0
    [_]    : ∀ {f} → Tree A n f → FingerTree A n (B1 f)
    _⟨_⟩_  : ∀ {df dr b}  → Some A n df → FingerTree A (suc n) b
                          → Some A n dr → FingerTree A n (df ⟨ b ⟩ dr) {-"~~."-}
\end{code}

Adding an element to the left mirrors |incL'|:
\begin{code}
  cons' : ∀ {A n b f} → Tree A n f → FingerTree A n b → FingerTree A n (incL' f b)
  cons' x nil                      = [ x ]
  cons' x [ y ]                    = one x ⟨ nil ⟩ one y
  cons' x (one y         ⟨ b ⟩ r)  = two x y ⟨ b ⟩ r
  cons' x (two y z       ⟨ b ⟩ r)  = three x y z ⟨ b ⟩ r
  cons' x (three y z w   ⟨ b ⟩ r)  = four x y z w ⟨ b ⟩ r
  cons' x (four y z w v  ⟨ b ⟩ r)  = three x y z ⟨ cons' (node2 w v) b ⟩ r {-"~~,"-}

  cons : ∀ {A b} → A → FingerTree A 0 b → FingerTree A 0 (incL b)
  cons x xs = cons' (leaf x) xs {-"~~."-}
\end{code}
The carrying case builds a |node2 w v| and conses it into the spine --- it is the ornamented image of |incL'| turning a |D4| into a next-depth |[ i + j ]/2|.
Because the leftmost element always sits at the front, |head| is $O(1)$:
\begin{code}
  head : ∀ {A b} → FingerTree A 0 b → (b ≢ B0) → A {-"~~,"-}
\end{code}
while |snoc| and |tail| mirror |incR| and |decL|:
\begin{code}
  snoc : ∀ {A b} → FingerTree A 0 b → A → FingerTree A 0 (incR b) {-"~~,"-}
  tail : ∀ {A n b} → FingerTree A n b → FingerTree A n (decL b) {-"~~."-}
\end{code}

\subsection{Concatenation}

The function |append| is the container version of |add|.
Like |add|, it is defined in terms of an auxiliary function |glue|, the container version of |add3|.
The latter function now joins two |FingerTree|s, with a |Some'| in the middle that contains zero to four |Tree|s.
\begin{code}
  glue : ∀ {A n b₁ d b₂}  → FingerTree A n b₁ → Some' A n d
                          → FingerTree A n b₂ → FingerTree A n (add3 b₁ d b₂)
  glue nil    s ys     = appendSome'L s ys
  glue [ x ]  s ys     = cons' x (appendSome'L s ys)
  glue xs     s nil    = appendSome'R xs s
  glue xs     s [ y ]  = snoc' (appendSome'R xs s) y
  glue (xf ⟨ xs ⟩ xr) s (yf ⟨ ys ⟩ yr) = xf ⟨ glue xs (combineSome xr s yf) ys ⟩ yr {-"~~,"-}

  append  : ∀ {A b₁ b₂}  → FingerTree A 0 b₁ → FingerTree A 0 b₂
                         → FingerTree A 0 (add b₁ b₂)
  append xs ys = glue xs zero ys {-"~~."-}
\end{code}
In the last clause of |glue| we use the counterpart of |combine|:
\begin{code}
combineSome  : ∀ {A n d₁ d₂ d₃} → Some A n d₁ → Some' A n d₂
             → Some A n d₃ → Some' A (suc n) (combine d₁ d₂ d₃) {-"~~,"-}
\end{code}
that joins two |Some|s and a |Some'| into a |Some'| of the next level.
All these functions inherit the time complexities of their numerical counterparts.
