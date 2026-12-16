# Matrix mortality

The table ranges over positive integers d and k. An input for M_d(k) is a
labelled list of k square d-by-d matrices over the integers. Entries have
no size bound. Labels need not denote distinct matrices.
Equivalently one may allow at most k matrices: repeat any one to fill
the list, treating an empty list as a trivial no instance.

The answer is yes exactly when some finite nonempty sequence of labels
has product zero. Letters can repeat or be omitted. The product of
labels i₁, …, iₙ is Aᵢ₁ ⋯ Aᵢₙ, and every entry of that product must
vanish. The empty product is the identity when used inside a proof.

Decidability means one algorithm halting with the correct answer on every
input of the fixed shape. Undecidability rules out every such algorithm.
A reduction must be effective and preserve both answers. In particular,
when the construction assigns meanings to certain words, it must account
for zero products of arbitrary words, not just the assigned ones.
