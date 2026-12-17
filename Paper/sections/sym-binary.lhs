\section{Symmetric representation}
\label{sec:sym-binary}

%format df = "{\Var d}_{\mathsf f}"
%format dr = "{\Var d}_{\mathsf r}"
For many reasons we want to investigate double-ended queues (deques), by which we mean list-like data structures that allow quick access to both ends.
This ability \emph{might} eventually lead to an efficient |append|. Besides, the deque is a useful data structure in itself.

To have immediate access to both ends of the data structure, we conceive a number representation that is \emph{symmetrical}:
\begin{spec}
data Digit    = D1 | D2 | D3 {-"~~,"-}
data SBinary  = B0 | B1 | Digit ⟨ SBinary ⟩ Digit {-"~~."-}
\end{spec}
We retain the zeroless, redundant digits of Section~\ref{sec:redundant-binary}.
Each step towards the middle takes us past one digit on either side, until we reach |B0| or |B1|, representing $0$ and $1$ respectively.
The semantics of |SBinary| is given by:
\begin{spec}
toN : SBinary → ℕ
toN B0             = 0
toN B1             = 1
toN (df ⟨ n ⟩ dr)  = ⟦ df ⟧ + 2 * toN n + ⟦ dr ⟧ {-"~~,"-}
\end{spec}
where, as before, |⟦_⟧| converts a |Digit| to a |ℕ|, e.g. |⟦ D2 ⟧ = 2|.
We will refer to positions of digits in an |SBinary| as their \emph{depths}, starting from $0$.
In |D3 ⟨ D2 ⟨ B1 ⟩ D2 ⟩ D1|, for example, the outer |D3| and |D1| have depth $0$, the two |D2|'s have depth $1$, and |B1| has depth $2$.
% Since the weight at depth $i$ is $2^i$, the number denotes
%   SCM: we say "Since A, B" when A is some previously known fact that leads to B.
%   But this is the first time we mention that the weight at depth $i$ is $2^i$.
We let the digits at depth $i$ have weight $2^i$, therefore the number denotes
$3 + 2\times2^1 + 1\times2^2 + 2\times2^1 + 1 = 16$.
% By redundancy, |D3 ⟨ D3 ⟨ B1 ⟩ D1 ⟩ D1| also denotes $16$.
%   SCM: we say "By A, B = C" when A is the reason that B = C holds.
%   E.g "By distributivity, x * (3y + 2z) = 3xy + 2xz."
%   But here redundancy is not the reason 3⟨3⟨1⟩1⟩1 = 16. On the contrary,
%   that 3⟨3⟨1⟩1⟩1 = 16 is an evidence that the rep. is redundant.
The number |D3 ⟨ D3 ⟨ B1 ⟩ D1 ⟩ D1| also denotes $16$ ---
an evidence that the representation is redundant.

% We may now increment an |SBinary| at either end.\\
%   SCM: Somehow I think "We may now increment... " is not the right tune here.
Increment can be performed at either ends of an |SBinary|: \vspace{-0.8em}\\
\begin{minipage}[t]{0.45\textwidth}
\begin{spec}
incL : SBinary → SBinary
incL B0            = B1
incL B1            = D1 ⟨ B0 ⟩ D1
incL (D1 ⟨ b ⟩ d)  = D2 ⟨ b ⟩ d
incL (D2 ⟨ b ⟩ d)  = D3 ⟨ b ⟩ d
incL (D3 ⟨ b ⟩ d)  = D2 ⟨ incL b ⟩ d {-"~~,"-}
\end{spec}
\end{minipage}
\begin{minipage}[t]{0.45\textwidth}
\begin{spec}
incR : SBinary → SBinary
incR B0            = B1
incR B1            = D1 ⟨ B0 ⟩ D1
incR (d ⟨ b ⟩ D1)  = d ⟨ b ⟩ D2
incR (d ⟨ b ⟩ D2)  = d ⟨ b ⟩ D3
incR (d ⟨ b ⟩ D3)  = d ⟨ incR b ⟩ D2 {-"~~."-}
\end{spec}
\end{minipage}\\
Carrying is invoked when the digit at the end is |D3|.
Applying |incL| to |D3 ⟨ D3 ⟨ B1 ⟩ D1 ⟩ D1|, a ``left-saturated'' representation of $16$, for example,
results in |D2 ⟨ D2 ⟨ D1 ⟨ B0 ⟩ D1 ⟩ D1 ⟩ D1|.
Observe that when |incL| propagates the carry rightwards, the existing digits in the right half of the number stay untouched.
Instead, on reaching |B1| we ``deepen'' the number by replacing |B1| with |D1 ⟨ B0 ⟩ D1|.
% SCM: "deepen" is not a defined, formal term, so I'd prefer to add quotes around it,
%      making it sound more casual.
Meanwhile, decrement is defined as below (we show the righthand side variant):
\begin{spec}
decR : SBinary → SBinary
decR B0                      = B0
decR B1                      = B0
decR (D1 ⟨ B0 ⟩ D1)          = B1
decR (D2 ⟨ B0 ⟩ D1)          = D1 ⟨ B0 ⟩ D1
decR (D3 ⟨ B0 ⟩ D1)          = D2 ⟨ B0 ⟩ D1
decR (d ⟨ B1 ⟩ D1)           = d ⟨ B0 ⟩ D2
decR (d ⟨ df ⟨ b ⟩ dr ⟩ D1)  = d ⟨ decR (df ⟨ b ⟩ dr) ⟩ D2
decR (d ⟨ b ⟩ D2)            = d ⟨ b ⟩ D1
decR (d ⟨ b ⟩ D3)            = d ⟨ b ⟩ D2 {-"~~."-}
\end{spec}
Borrowing happens when the rightmost digit is |D1|.
Again, |decR| and |incR| recurse on different cases, thereby achieving amortised $O(1)$ complexity when they are mixed.
For example, |decR (D2 ⟨ D2 ⟨ D1 ⟨ B0 ⟩ D1 ⟩ D1 ⟩ D1) =|
|D2 ⟨ D2 ⟨ B1 ⟩ D2 ⟩ D2| --- we initiate borrowing from the right, and stop when |D1 ⟨ B0 ⟩ D1| in the middle reduces to |B1|.
Applying |incR| to the result yields |D2 ⟨ D2 ⟨ B1 ⟩ D2 ⟩ D3|.

With these operations on numbers defined, one can imagine how we may support |head| in $O(1)$ time, and |cons|, |tail|, |snoc|, |init| in worst-case $O(\log n)$ and amortised $O(1)$ time.

What about |add| and |append|?
Let |m = D2 ⟨ D2 ⟨ D1 ⟨ B0 ⟩ D1 ⟩ D1 ⟩ D1| (decimal $17$) and |n =| |D2 ⟨ D1 ⟨ B0 ⟩ D1 ⟩ D1| (decimal $7$), and consider computing |add m n|.
We may use increment and decrement to add the smaller number |n| to the bigger one |m|.
But that would be a \emph{one-by-one} algorithm with amortised-linear running time at best.
An ideal \emph{digit-by-digit} algorithm might extract the two outermost digits and recurse, such as:
\begin{spec}
  add (D2 ⟨ D2 ⟨ D1 ⟨ B0 ⟩ D1 ⟩ D1 ⟩ D1) (D2 ⟨ D1 ⟨ B0 ⟩ D1 ⟩ D1) = D2 ⟨ {-"\mbox{...adding $15$ and $6$...~}"-}⟩ D1 {-"~~,"-}
\end{spec}
where the leading |D2| in the result is the leftmost digit of $17$, the rear |D1| is the rightmost digit of $7$, and $15$ and $6$ are respectively $17$ and $7$ with their leftmost/rightmost digits removed.
But $15 + 6$ is an odd number, and in our representation there is no way we can store an odd number in the middle part of an |SBinary|.
One might try borrowing a |1| from |m| or |n|, which will result in mass re-structuring of the number and would not be efficient.
And this problem cannot be solved by adding more digits --- whatever the digits are, the middle of an |SBinary|, which starts at depth $1$, always contributes an even number.

Which brings us to mixed-fractional digits.
