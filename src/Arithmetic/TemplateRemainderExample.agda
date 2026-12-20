{-# OPTIONS --safe --without-K #-}
-- `remainder-bound` checked where the template Z and high error G are individually huge but cancel: this
-- is the test the queue calls out, showing the bound never needs ∣Z∣ or ∣G∣ to be small, only ∣X∣ and
-- ∣L∣. `uniform-product-bound` is then checked on two copies of the same factor.
module Arithmetic.TemplateRemainderExample where

open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.All using ([]; _∷_)
open import Data.Nat.Base using (_^_)
open import Data.Nat.Properties using (≤-refl)
open import Data.Integer.Base using (ℤ; +_; -[1+_]) renaming (_+_ to _+ᶻ_)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Arithmetic.HeightCalculus using (Bound)
open import Arithmetic.TemplateRemainder
  using (Factor; remainder-bound; product-bound; uniform-product-bound; template; capacity)

-- X = 1 = Z + G + L with Z = −100, G = 101, L = 0: ∣X∣ = 1 = M, ∣L∣ = 0 = e, so the single-factor
-- theorem gives ∣Z + G∣ ≤ 1, which holds with equality (Z + G = 1), even though ∣Z∣ = 100 and ∣G∣ = 101
-- are far larger than the bound M + e = 1.
Z G L : ℤ
Z = -[1+ 99 ]  -- −100
G = + 101
L = + 0

X≡1 : Z +ᶻ G +ᶻ L ≡ + 1
X≡1 = refl

boundX : Bound 1 (Z +ᶻ G +ᶻ L)
boundX = ≤-refl

boundL : Bound 0 L
boundL = ≤-refl

-- ∣Z + G∣ ≤ 1 = M + e, with equality.
check-single : Bound 1 (Z +ᶻ G)
check-single = remainder-bound {Z = Z} {G = G} {L = L} boundX boundL

Z+G≡1 : Z +ᶻ G ≡ + 1
Z+G≡1 = refl

------------------------------------------------------------------------
-- Two copies of the same factor: ∣(Z + G)·(Z + G)∣ ≤ (M + e)² = 1.

factor : Factor
factor = record { Z = Z; G = G; L = L; M = 1; e = 0; boundX = boundX; boundL = boundL }

fs : List Factor
fs = factor ∷ factor ∷ []

template-fs≡1 : template fs ≡ + 1
template-fs≡1 = refl

capacity-fs≡1 : capacity fs ≡ 1
capacity-fs≡1 = refl

check-product : Bound (capacity fs) (template fs)
check-product = product-bound fs

check-uniform : Bound (1 ^ 2) (template fs)
check-uniform = uniform-product-bound {M = 1} {e = 0} {fs = fs} (same ∷ same ∷ [])
  where
  same : Factor.M factor ≡ 1 × Factor.e factor ≡ 0
  same = refl , refl
