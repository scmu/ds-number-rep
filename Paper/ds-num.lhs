%% lhs2TeX --agda ds-num.lhs | pdflatex --jobname=ds-num

\documentclass[pearl,fleqn,review]{jfp-epi}

%include preamble.tex

\begin{document}

\author{Wen-Yuan Chan}
\orcid{0009-0009-5816-9873}
\affiliation{
  \institution{National Taiwan University}
  % \department{Computer Science and Information Engineering}
  % \streetaddress{128 Academia Road}
  % \city{Taipei}
  \country{Taiwan}
  % \postcode{115201}
}
\author{Shin-Cheng Mu}
\orcid{0000-0002-4755-601X}
\affiliation{
  \institution{Academia Sinica}
  % \department{Institute of Information Science}
  % \streetaddress{128 Academia Road}
  % \city{Taipei}
  \country{Taiwan}
  % \postcode{115201}
}


\title{Finger trees have fractional sizes}

\begin{abstract}
Many container data structures bear close resemblance to some numerical representation of their size. Operations on these data structures can often be derived from corresponding operations on the numbers, and properties of the former can be established by reasoning about the latter.
% We present some recipes for designing numerical representations and deriving corresponding sequence-like data structures that efficiently support operations including adding and removing elements from both ends, indexing, and sequence concatenation.
In this pearl we claim that finger trees, a versatile data structure for sequences, can be understood as a datatype induced from a representation of binary number that is symmetric, redundant, zeroless, with mixed fractional numbers as digits.
\end{abstract}
\maketitle

%include sections/intro.lhs
%include sections/binary.lhs
%include sections/sym-binary.lhs
%include sections/fraction.lhs
%include sections/indexing.lhs
%include sections/conclusions.lhs

\bibliographystyle{ACM-Reference-Format}
\bibliography{ds-num}
\end{document}
