{-# OPTIONS --safe --without-K #-}
-- The Plücker relation for four legs of dimension two, and the triangle inequalities it forces on a functional.
--
-- Over a commutative ring let ε₀₁ = 1, ε₁₀ = -1 and ε = 0 elsewhere on Fin 2, and let
--   Q₁ = ε₀₁ ε₂₃,   Q₂ = ε₀₂ ε₁₃,   Q₃ = ε₀₃ ε₁₂
-- be four-leg tensors, Q₁ i j k l = ε i j · ε k l and so on.  Results:
--   * `plücker`: Q₂ = Q₁ + Q₃, checked on the 16 index tuples;
--   * `ε-invertible`: ε · (-ε) = (-ε) · ε = 1;
--   * `Q₁-wires`, `Q₂-wires`, `Q₃-wires`: Qᵢ is obtained from a product of two identity wires of dimension two
--     (δ pairing the legs 01|23, 02|13, 03|12) by invertible matrices on the legs, so Qᵢ is locally isomorphic
--     to it;
--   * `triangle`, `triangle₂`, `triangle₃`: for an abstract functional F into ℕ that is multiplicative, monotone
--     under restriction, subadditive on direct sums and has value 2^d(pq) on the wire joining legs p, q, the
--     integers aᵢ = d(pq) + d(rs) of the three pairings satisfy 2^a₂ ≤ 2^a₁ + 2^a₃ and its two permutations.
-- The restriction facts Qᵢ ≲ Qⱼ ⊕ Qₖ are hypotheses of the last theorem: they follow from the first two items
-- (Q₁ = Q₂ - Q₃ and Q₃ = Q₂ - Q₁, where the sign is a local isomorphism), but restriction and direct sum of
-- tensors are not modelled here.
-- Caveat: abc-lean's `Functional` has only `apply_sum_le`, not subadditivity on direct sums, so the triangle
-- inequalities are a necessary condition for the stronger axiom set only.
-- Source: the Plücker relation p₀₁p₂₃ - p₀₂p₁₃ + p₀₃p₁₂ = 0 for the 2×2 minors of a 2×4 matrix
-- (e.g. Miller–Sturmfels, "Combinatorial Commutative Algebra", Ch. 14).  The wire-value discussion of
-- Christandl–Lysikov–Steffan–Werner–Witteveen, arXiv:2307.07394, was not checked.
open import Algebra.Bundles using (CommutativeRing)
module Tensor.PluckerWires {c ℓ} (R : CommutativeRing c ℓ) where

open import Level using (_⊔_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Nat.Base as ℕ using (ℕ; _^_) renaming (_+_ to _+ℕ_; _*_ to _*ℕ_)
open import Data.Product.Base using (∃; _×_; _,_)
import Data.Nat.Properties as NP
open import Relation.Binary.PropositionalEquality using (_≡_)
import Relation.Binary.PropositionalEquality as PE
open CommutativeRing R renaming (Carrier to A) hiding (zero)
open import Algebra.Properties.Ring ring using (-‿distribˡ-*; -‿involutive; -0#≈0#)
open import Relation.Binary.Reasoning.Setoid setoid

F2 : Set
F2 = Fin 2

-- The matrices and four-leg tensors over A with legs of dimension two.
Mat : Set c
Mat = F2 → F2 → A

Ten : Set c
Ten = F2 → F2 → F2 → F2 → A

_≈ᵀ_ : Ten → Ten → Set ℓ
S₀ ≈ᵀ T = ∀ i j k l → S₀ i j k l ≈ T i j k l

_≈ᴹ_ : Mat → Mat → Set ℓ
M ≈ᴹ N = ∀ i j → M i j ≈ N i j


-- Signs: the entries of ε, δ and their products are 0, 1 or -1.  Case checks are done on this table.
data S : Set where
  o p m : S

val : S → A
val o = 0#
val p = 1#
val m = - 1#

mulS : S → S → S
mulS o _ = o
mulS p y = y
mulS m o = o
mulS m p = m
mulS m m = p

negS : S → S
negS o = o
negS p = m
negS m = p

-- Partial sum: only the sums that occur are defined.
addS : S → S → Maybe S
addS o y = just y
addS p o = just p
addS m o = just m
addS p m = just o
addS m p = just o
addS p p = nothing
addS m m = nothing

val-mul : ∀ a b → val a * val b ≈ val (mulS a b)
val-mul o b = zeroˡ _
val-mul p b = *-identityˡ _
val-mul m o = zeroʳ _
val-mul m p = *-identityʳ _
val-mul m m = trans (sym (-‿distribˡ-* 1# (- 1#))) (trans (-‿cong (*-identityˡ (- 1#))) (-‿involutive 1#))

val-add : ∀ a b c → addS a b ≡ just c → val a + val b ≈ val c
val-add o b .b PE.refl = +-identityˡ _
val-add p o .p PE.refl = +-identityʳ _
val-add m o .m PE.refl = +-identityʳ _
val-add p m .o PE.refl = -‿inverseʳ 1#
val-add m p .o PE.refl = -‿inverseˡ 1#
val-add p p _ ()
val-add m m _ ()

sum2 : ∀ a b c d e → addS (mulS a b) (mulS c d) ≡ just e → val a * val b + val c * val d ≈ val e
sum2 a b c d e h = trans (+-cong (val-mul a b) (val-mul c d)) (val-add _ _ e h)

-- The shape of a leg action applied twice.
sum2-nested : ∀ a b c d e a′ b′ c′ d′ e′ f f′ g →
  addS (mulS b c) (mulS d e) ≡ just f → addS (mulS b′ c′) (mulS d′ e′) ≡ just f′ →
  addS (mulS a f) (mulS a′ f′) ≡ just g →
  val a * (val b * val c + val d * val e) + val a′ * (val b′ * val c′ + val d′ * val e′) ≈ val g
sum2-nested a b c d e a′ b′ c′ d′ e′ f f′ g h h′ h″ =
  trans (+-cong (*-cong refl (sum2 b c d e f h)) (*-cong refl (sum2 b′ c′ d′ e′ f′ h′))) (sum2 a f a′ f′ g h″)

εs ηs ds : F2 → F2 → S
εs zero zero = o
εs zero (suc zero) = p
εs (suc zero) zero = m
εs (suc zero) (suc zero) = o
ηs i j = negS (εs i j)
ds zero zero = p
ds zero (suc zero) = o
ds (suc zero) zero = o
ds (suc zero) (suc zero) = p

ε δ N : Mat
ε i j = val (εs i j)
δ i j = val (ds i j)
N i j = val (ηs i j)

-ε : Mat
(-ε) i j = - ε i j

N≈-ε : ∀ i j → N i j ≈ - ε i j
N≈-ε zero zero = sym -0#≈0#
N≈-ε zero (suc zero) = refl
N≈-ε (suc zero) zero = sym (-‿involutive 1#)
N≈-ε (suc zero) (suc zero) = sym -0#≈0#

_∙_ : Mat → Mat → Mat
(M ∙ L) i j = M i zero * L zero j + M i (suc zero) * L (suc zero) j

record Inverse (M L : Mat) : Set (c ⊔ ℓ) where
  field
    right : ∀ i j → (M ∙ L) i j ≈ δ i j
    left : ∀ i j → (L ∙ M) i j ≈ δ i j

Q₁ Q₂ Q₃ : Ten
Q₁ i j k l = ε i j * ε k l
Q₂ i j k l = ε i k * ε j l
Q₃ i j k l = ε i l * ε j k

plücker-case : ∀ a b c d e f → addS (mulS c d) (mulS e f) ≡ just (mulS a b) →
  val a * val b ≈ val c * val d + val e * val f
plücker-case a b c d e f h = sym (trans (sum2 c d e f _ h) (sym (val-mul a b)))

-- Q₂ = Q₁ + Q₃ on the 16 index tuples.
plücker : ∀ i j k l → Q₂ i j k l ≈ Q₁ i j k l + Q₃ i j k l
plücker zero zero zero zero = plücker-case (εs zero zero) (εs zero zero) (εs zero zero) (εs zero zero) (εs zero zero) (εs zero zero) PE.refl
plücker zero zero zero (suc zero) = plücker-case (εs zero zero) (εs zero (suc zero)) (εs zero zero) (εs zero (suc zero)) (εs zero (suc zero)) (εs zero zero) PE.refl
plücker zero zero (suc zero) zero = plücker-case (εs zero (suc zero)) (εs zero zero) (εs zero zero) (εs (suc zero) zero) (εs zero zero) (εs zero (suc zero)) PE.refl
plücker zero zero (suc zero) (suc zero) = plücker-case (εs zero (suc zero)) (εs zero (suc zero)) (εs zero zero) (εs (suc zero) (suc zero)) (εs zero (suc zero)) (εs zero (suc zero)) PE.refl
plücker zero (suc zero) zero zero = plücker-case (εs zero zero) (εs (suc zero) zero) (εs zero (suc zero)) (εs zero zero) (εs zero zero) (εs (suc zero) zero) PE.refl
plücker zero (suc zero) zero (suc zero) = plücker-case (εs zero zero) (εs (suc zero) (suc zero)) (εs zero (suc zero)) (εs zero (suc zero)) (εs zero (suc zero)) (εs (suc zero) zero) PE.refl
plücker zero (suc zero) (suc zero) zero = plücker-case (εs zero (suc zero)) (εs (suc zero) zero) (εs zero (suc zero)) (εs (suc zero) zero) (εs zero zero) (εs (suc zero) (suc zero)) PE.refl
plücker zero (suc zero) (suc zero) (suc zero) = plücker-case (εs zero (suc zero)) (εs (suc zero) (suc zero)) (εs zero (suc zero)) (εs (suc zero) (suc zero)) (εs zero (suc zero)) (εs (suc zero) (suc zero)) PE.refl
plücker (suc zero) zero zero zero = plücker-case (εs (suc zero) zero) (εs zero zero) (εs (suc zero) zero) (εs zero zero) (εs (suc zero) zero) (εs zero zero) PE.refl
plücker (suc zero) zero zero (suc zero) = plücker-case (εs (suc zero) zero) (εs zero (suc zero)) (εs (suc zero) zero) (εs zero (suc zero)) (εs (suc zero) (suc zero)) (εs zero zero) PE.refl
plücker (suc zero) zero (suc zero) zero = plücker-case (εs (suc zero) (suc zero)) (εs zero zero) (εs (suc zero) zero) (εs (suc zero) zero) (εs (suc zero) zero) (εs zero (suc zero)) PE.refl
plücker (suc zero) zero (suc zero) (suc zero) = plücker-case (εs (suc zero) (suc zero)) (εs zero (suc zero)) (εs (suc zero) zero) (εs (suc zero) (suc zero)) (εs (suc zero) (suc zero)) (εs zero (suc zero)) PE.refl
plücker (suc zero) (suc zero) zero zero = plücker-case (εs (suc zero) zero) (εs (suc zero) zero) (εs (suc zero) (suc zero)) (εs zero zero) (εs (suc zero) zero) (εs (suc zero) zero) PE.refl
plücker (suc zero) (suc zero) zero (suc zero) = plücker-case (εs (suc zero) zero) (εs (suc zero) (suc zero)) (εs (suc zero) (suc zero)) (εs zero (suc zero)) (εs (suc zero) (suc zero)) (εs (suc zero) zero) PE.refl
plücker (suc zero) (suc zero) (suc zero) zero = plücker-case (εs (suc zero) (suc zero)) (εs (suc zero) zero) (εs (suc zero) (suc zero)) (εs (suc zero) zero) (εs (suc zero) zero) (εs (suc zero) (suc zero)) PE.refl
plücker (suc zero) (suc zero) (suc zero) (suc zero) = plücker-case (εs (suc zero) (suc zero)) (εs (suc zero) (suc zero)) (εs (suc zero) (suc zero)) (εs (suc zero) (suc zero)) (εs (suc zero) (suc zero)) (εs (suc zero) (suc zero)) PE.refl

-- ε · N = N · ε = δ, with N = -ε.
inv-case : ∀ a b c d e → addS (mulS a b) (mulS c d) ≡ just e → val a * val b + val c * val d ≈ val e
inv-case = sum2

ε-inverse : Inverse ε N
ε-inverse = record { right = r ; left = l }
  where
  r : ∀ i j → (ε ∙ N) i j ≈ δ i j
  r zero zero = sum2 (εs zero zero) (ηs zero zero) (εs zero (suc zero)) (ηs (suc zero) zero) (ds zero zero) PE.refl
  r zero (suc zero) = sum2 (εs zero zero) (ηs zero (suc zero)) (εs zero (suc zero)) (ηs (suc zero) (suc zero)) (ds zero (suc zero)) PE.refl
  r (suc zero) zero = sum2 (εs (suc zero) zero) (ηs zero zero) (εs (suc zero) (suc zero)) (ηs (suc zero) zero) (ds (suc zero) zero) PE.refl
  r (suc zero) (suc zero) = sum2 (εs (suc zero) zero) (ηs zero (suc zero)) (εs (suc zero) (suc zero)) (ηs (suc zero) (suc zero)) (ds (suc zero) (suc zero)) PE.refl
  l : ∀ i j → (N ∙ ε) i j ≈ δ i j
  l zero zero = sum2 (ηs zero zero) (εs zero zero) (ηs zero (suc zero)) (εs (suc zero) zero) (ds zero zero) PE.refl
  l zero (suc zero) = sum2 (ηs zero zero) (εs zero (suc zero)) (ηs zero (suc zero)) (εs (suc zero) (suc zero)) (ds zero (suc zero)) PE.refl
  l (suc zero) zero = sum2 (ηs (suc zero) zero) (εs zero zero) (ηs (suc zero) (suc zero)) (εs (suc zero) zero) (ds (suc zero) zero) PE.refl
  l (suc zero) (suc zero) = sum2 (ηs (suc zero) zero) (εs zero (suc zero)) (ηs (suc zero) (suc zero)) (εs (suc zero) (suc zero)) (ds (suc zero) (suc zero)) PE.refl

-- Leg actions: (act₍ₖ₎ M T) replaces the index on leg k by Σ_b M(i,b) T(…b…).
act₁ act₂ act₃ : Mat → Ten → Ten
act₁ M T i j k l = M j zero * T i zero k l + M j (suc zero) * T i (suc zero) k l
act₂ M T i j k l = M k zero * T i j zero l + M k (suc zero) * T i j (suc zero) l
act₃ M T i j k l = M l zero * T i j k zero + M l (suc zero) * T i j k (suc zero)

-- Products of two identity wires, pairing the legs 01|23, 02|13, 03|12.
W₀₁₂₃ W₀₂₁₃ W₀₃₁₂ : Ten
W₀₁₂₃ i j k l = δ i j * δ k l
W₀₂₁₃ i j k l = δ i k * δ j l
W₀₃₁₂ i j k l = δ i l * δ j k

-- The same wires with entries in sign form, to which `sum2-nested` applies.
V₀₁₂₃ V₀₂₁₃ V₀₃₁₂ : Ten
V₀₁₂₃ i j k l = val (mulS (ds i j) (ds k l))
V₀₂₁₃ i j k l = val (mulS (ds i k) (ds j l))
V₀₃₁₂ i j k l = val (mulS (ds i l) (ds j k))

act₁-cong : ∀ M {S T : Ten} → S ≈ᵀ T → act₁ M S ≈ᵀ act₁ M T
act₁-cong M e i j k l = +-cong (*-cong refl (e _ _ _ _)) (*-cong refl (e _ _ _ _))
act₂-cong : ∀ M {S T : Ten} → S ≈ᵀ T → act₂ M S ≈ᵀ act₂ M T
act₂-cong M e i j k l = +-cong (*-cong refl (e _ _ _ _)) (*-cong refl (e _ _ _ _))
act₃-cong : ∀ M {S T : Ten} → S ≈ᵀ T → act₃ M S ≈ᵀ act₃ M T
act₃-cong M e i j k l = +-cong (*-cong refl (e _ _ _ _)) (*-cong refl (e _ _ _ _))

W≈V₀₁₂₃ : W₀₁₂₃ ≈ᵀ V₀₁₂₃
W≈V₀₁₂₃ i j k l = val-mul (ds i j) (ds k l)
W≈V₀₂₁₃ : W₀₂₁₃ ≈ᵀ V₀₂₁₃
W≈V₀₂₁₃ i j k l = val-mul (ds i k) (ds j l)
W≈V₀₃₁₂ : W₀₃₁₂ ≈ᵀ V₀₃₁₂
W≈V₀₃₁₂ i j k l = val-mul (ds i l) (ds j k)

nested : ∀ x y a b c d e a′ b′ c′ d′ e′ f f′ g →
  addS (mulS b c) (mulS d e) ≡ just f → addS (mulS b′ c′) (mulS d′ e′) ≡ just f′ →
  addS (mulS a f) (mulS a′ f′) ≡ just g → mulS x y ≡ g →
  val x * val y ≈ val a * (val b * val c + val d * val e) + val a′ * (val b′ * val c′ + val d′ * val e′)
nested x y a b c d e a′ b′ c′ d′ e′ f f′ g h h′ h″ eq =
  sym (trans (sum2-nested a b c d e a′ b′ c′ d′ e′ f f′ g h h′ h″) (trans (≡→≈ (PE.sym eq)) (sym (val-mul x y))))
  where ≡→≈ : ∀ {u v} → u ≡ v → val u ≈ val v
        ≡→≈ PE.refl = refl

Q₁-iso₀ : ∀ i j k l → Q₁ i j k l ≈ act₁ N (act₃ N V₀₁₂₃) i j k l
Q₁-iso₀ zero zero zero zero = nested (εs zero zero) (εs zero zero) (ηs zero zero) (ηs zero zero) (mulS (ds zero zero) (ds zero zero)) (ηs zero (suc zero)) (mulS (ds zero zero) (ds zero (suc zero))) (ηs zero (suc zero)) (ηs zero zero) (mulS (ds zero (suc zero)) (ds zero zero)) (ηs zero (suc zero)) (mulS (ds zero (suc zero)) (ds zero (suc zero))) _ _ _ PE.refl PE.refl PE.refl PE.refl
Q₁-iso₀ zero zero zero (suc zero) = nested (εs zero zero) (εs zero (suc zero)) (ηs zero zero) (ηs (suc zero) zero) (mulS (ds zero zero) (ds zero zero)) (ηs (suc zero) (suc zero)) (mulS (ds zero zero) (ds zero (suc zero))) (ηs zero (suc zero)) (ηs (suc zero) zero) (mulS (ds zero (suc zero)) (ds zero zero)) (ηs (suc zero) (suc zero)) (mulS (ds zero (suc zero)) (ds zero (suc zero))) _ _ _ PE.refl PE.refl PE.refl PE.refl
Q₁-iso₀ zero zero (suc zero) zero = nested (εs zero zero) (εs (suc zero) zero) (ηs zero zero) (ηs zero zero) (mulS (ds zero zero) (ds (suc zero) zero)) (ηs zero (suc zero)) (mulS (ds zero zero) (ds (suc zero) (suc zero))) (ηs zero (suc zero)) (ηs zero zero) (mulS (ds zero (suc zero)) (ds (suc zero) zero)) (ηs zero (suc zero)) (mulS (ds zero (suc zero)) (ds (suc zero) (suc zero))) _ _ _ PE.refl PE.refl PE.refl PE.refl
Q₁-iso₀ zero zero (suc zero) (suc zero) = nested (εs zero zero) (εs (suc zero) (suc zero)) (ηs zero zero) (ηs (suc zero) zero) (mulS (ds zero zero) (ds (suc zero) zero)) (ηs (suc zero) (suc zero)) (mulS (ds zero zero) (ds (suc zero) (suc zero))) (ηs zero (suc zero)) (ηs (suc zero) zero) (mulS (ds zero (suc zero)) (ds (suc zero) zero)) (ηs (suc zero) (suc zero)) (mulS (ds zero (suc zero)) (ds (suc zero) (suc zero))) _ _ _ PE.refl PE.refl PE.refl PE.refl
Q₁-iso₀ zero (suc zero) zero zero = nested (εs zero (suc zero)) (εs zero zero) (ηs (suc zero) zero) (ηs zero zero) (mulS (ds zero zero) (ds zero zero)) (ηs zero (suc zero)) (mulS (ds zero zero) (ds zero (suc zero))) (ηs (suc zero) (suc zero)) (ηs zero zero) (mulS (ds zero (suc zero)) (ds zero zero)) (ηs zero (suc zero)) (mulS (ds zero (suc zero)) (ds zero (suc zero))) _ _ _ PE.refl PE.refl PE.refl PE.refl
Q₁-iso₀ zero (suc zero) zero (suc zero) = nested (εs zero (suc zero)) (εs zero (suc zero)) (ηs (suc zero) zero) (ηs (suc zero) zero) (mulS (ds zero zero) (ds zero zero)) (ηs (suc zero) (suc zero)) (mulS (ds zero zero) (ds zero (suc zero))) (ηs (suc zero) (suc zero)) (ηs (suc zero) zero) (mulS (ds zero (suc zero)) (ds zero zero)) (ηs (suc zero) (suc zero)) (mulS (ds zero (suc zero)) (ds zero (suc zero))) _ _ _ PE.refl PE.refl PE.refl PE.refl
Q₁-iso₀ zero (suc zero) (suc zero) zero = nested (εs zero (suc zero)) (εs (suc zero) zero) (ηs (suc zero) zero) (ηs zero zero) (mulS (ds zero zero) (ds (suc zero) zero)) (ηs zero (suc zero)) (mulS (ds zero zero) (ds (suc zero) (suc zero))) (ηs (suc zero) (suc zero)) (ηs zero zero) (mulS (ds zero (suc zero)) (ds (suc zero) zero)) (ηs zero (suc zero)) (mulS (ds zero (suc zero)) (ds (suc zero) (suc zero))) _ _ _ PE.refl PE.refl PE.refl PE.refl
Q₁-iso₀ zero (suc zero) (suc zero) (suc zero) = nested (εs zero (suc zero)) (εs (suc zero) (suc zero)) (ηs (suc zero) zero) (ηs (suc zero) zero) (mulS (ds zero zero) (ds (suc zero) zero)) (ηs (suc zero) (suc zero)) (mulS (ds zero zero) (ds (suc zero) (suc zero))) (ηs (suc zero) (suc zero)) (ηs (suc zero) zero) (mulS (ds zero (suc zero)) (ds (suc zero) zero)) (ηs (suc zero) (suc zero)) (mulS (ds zero (suc zero)) (ds (suc zero) (suc zero))) _ _ _ PE.refl PE.refl PE.refl PE.refl
Q₁-iso₀ (suc zero) zero zero zero = nested (εs (suc zero) zero) (εs zero zero) (ηs zero zero) (ηs zero zero) (mulS (ds (suc zero) zero) (ds zero zero)) (ηs zero (suc zero)) (mulS (ds (suc zero) zero) (ds zero (suc zero))) (ηs zero (suc zero)) (ηs zero zero) (mulS (ds (suc zero) (suc zero)) (ds zero zero)) (ηs zero (suc zero)) (mulS (ds (suc zero) (suc zero)) (ds zero (suc zero))) _ _ _ PE.refl PE.refl PE.refl PE.refl
Q₁-iso₀ (suc zero) zero zero (suc zero) = nested (εs (suc zero) zero) (εs zero (suc zero)) (ηs zero zero) (ηs (suc zero) zero) (mulS (ds (suc zero) zero) (ds zero zero)) (ηs (suc zero) (suc zero)) (mulS (ds (suc zero) zero) (ds zero (suc zero))) (ηs zero (suc zero)) (ηs (suc zero) zero) (mulS (ds (suc zero) (suc zero)) (ds zero zero)) (ηs (suc zero) (suc zero)) (mulS (ds (suc zero) (suc zero)) (ds zero (suc zero))) _ _ _ PE.refl PE.refl PE.refl PE.refl
Q₁-iso₀ (suc zero) zero (suc zero) zero = nested (εs (suc zero) zero) (εs (suc zero) zero) (ηs zero zero) (ηs zero zero) (mulS (ds (suc zero) zero) (ds (suc zero) zero)) (ηs zero (suc zero)) (mulS (ds (suc zero) zero) (ds (suc zero) (suc zero))) (ηs zero (suc zero)) (ηs zero zero) (mulS (ds (suc zero) (suc zero)) (ds (suc zero) zero)) (ηs zero (suc zero)) (mulS (ds (suc zero) (suc zero)) (ds (suc zero) (suc zero))) _ _ _ PE.refl PE.refl PE.refl PE.refl
Q₁-iso₀ (suc zero) zero (suc zero) (suc zero) = nested (εs (suc zero) zero) (εs (suc zero) (suc zero)) (ηs zero zero) (ηs (suc zero) zero) (mulS (ds (suc zero) zero) (ds (suc zero) zero)) (ηs (suc zero) (suc zero)) (mulS (ds (suc zero) zero) (ds (suc zero) (suc zero))) (ηs zero (suc zero)) (ηs (suc zero) zero) (mulS (ds (suc zero) (suc zero)) (ds (suc zero) zero)) (ηs (suc zero) (suc zero)) (mulS (ds (suc zero) (suc zero)) (ds (suc zero) (suc zero))) _ _ _ PE.refl PE.refl PE.refl PE.refl
Q₁-iso₀ (suc zero) (suc zero) zero zero = nested (εs (suc zero) (suc zero)) (εs zero zero) (ηs (suc zero) zero) (ηs zero zero) (mulS (ds (suc zero) zero) (ds zero zero)) (ηs zero (suc zero)) (mulS (ds (suc zero) zero) (ds zero (suc zero))) (ηs (suc zero) (suc zero)) (ηs zero zero) (mulS (ds (suc zero) (suc zero)) (ds zero zero)) (ηs zero (suc zero)) (mulS (ds (suc zero) (suc zero)) (ds zero (suc zero))) _ _ _ PE.refl PE.refl PE.refl PE.refl
Q₁-iso₀ (suc zero) (suc zero) zero (suc zero) = nested (εs (suc zero) (suc zero)) (εs zero (suc zero)) (ηs (suc zero) zero) (ηs (suc zero) zero) (mulS (ds (suc zero) zero) (ds zero zero)) (ηs (suc zero) (suc zero)) (mulS (ds (suc zero) zero) (ds zero (suc zero))) (ηs (suc zero) (suc zero)) (ηs (suc zero) zero) (mulS (ds (suc zero) (suc zero)) (ds zero zero)) (ηs (suc zero) (suc zero)) (mulS (ds (suc zero) (suc zero)) (ds zero (suc zero))) _ _ _ PE.refl PE.refl PE.refl PE.refl
Q₁-iso₀ (suc zero) (suc zero) (suc zero) zero = nested (εs (suc zero) (suc zero)) (εs (suc zero) zero) (ηs (suc zero) zero) (ηs zero zero) (mulS (ds (suc zero) zero) (ds (suc zero) zero)) (ηs zero (suc zero)) (mulS (ds (suc zero) zero) (ds (suc zero) (suc zero))) (ηs (suc zero) (suc zero)) (ηs zero zero) (mulS (ds (suc zero) (suc zero)) (ds (suc zero) zero)) (ηs zero (suc zero)) (mulS (ds (suc zero) (suc zero)) (ds (suc zero) (suc zero))) _ _ _ PE.refl PE.refl PE.refl PE.refl
Q₁-iso₀ (suc zero) (suc zero) (suc zero) (suc zero) = nested (εs (suc zero) (suc zero)) (εs (suc zero) (suc zero)) (ηs (suc zero) zero) (ηs (suc zero) zero) (mulS (ds (suc zero) zero) (ds (suc zero) zero)) (ηs (suc zero) (suc zero)) (mulS (ds (suc zero) zero) (ds (suc zero) (suc zero))) (ηs (suc zero) (suc zero)) (ηs (suc zero) zero) (mulS (ds (suc zero) (suc zero)) (ds (suc zero) zero)) (ηs (suc zero) (suc zero)) (mulS (ds (suc zero) (suc zero)) (ds (suc zero) (suc zero))) _ _ _ PE.refl PE.refl PE.refl PE.refl

Q₁-wires : ∀ i j k l → Q₁ i j k l ≈ act₁ N (act₃ N W₀₁₂₃) i j k l
Q₁-wires i j k l = trans (Q₁-iso₀ i j k l) (sym (act₁-cong N (act₃-cong N W≈V₀₁₂₃) i j k l))

Q₂-iso₀ : ∀ i j k l → Q₂ i j k l ≈ act₂ N (act₃ N V₀₂₁₃) i j k l
Q₂-iso₀ zero zero zero zero = nested (εs zero zero) (εs zero zero) (ηs zero zero) (ηs zero zero) (mulS (ds zero zero) (ds zero zero)) (ηs zero (suc zero)) (mulS (ds zero zero) (ds zero (suc zero))) (ηs zero (suc zero)) (ηs zero zero) (mulS (ds zero (suc zero)) (ds zero zero)) (ηs zero (suc zero)) (mulS (ds zero (suc zero)) (ds zero (suc zero))) _ _ _ PE.refl PE.refl PE.refl PE.refl
Q₂-iso₀ zero zero zero (suc zero) = nested (εs zero zero) (εs zero (suc zero)) (ηs zero zero) (ηs (suc zero) zero) (mulS (ds zero zero) (ds zero zero)) (ηs (suc zero) (suc zero)) (mulS (ds zero zero) (ds zero (suc zero))) (ηs zero (suc zero)) (ηs (suc zero) zero) (mulS (ds zero (suc zero)) (ds zero zero)) (ηs (suc zero) (suc zero)) (mulS (ds zero (suc zero)) (ds zero (suc zero))) _ _ _ PE.refl PE.refl PE.refl PE.refl
Q₂-iso₀ zero zero (suc zero) zero = nested (εs zero (suc zero)) (εs zero zero) (ηs (suc zero) zero) (ηs zero zero) (mulS (ds zero zero) (ds zero zero)) (ηs zero (suc zero)) (mulS (ds zero zero) (ds zero (suc zero))) (ηs (suc zero) (suc zero)) (ηs zero zero) (mulS (ds zero (suc zero)) (ds zero zero)) (ηs zero (suc zero)) (mulS (ds zero (suc zero)) (ds zero (suc zero))) _ _ _ PE.refl PE.refl PE.refl PE.refl
Q₂-iso₀ zero zero (suc zero) (suc zero) = nested (εs zero (suc zero)) (εs zero (suc zero)) (ηs (suc zero) zero) (ηs (suc zero) zero) (mulS (ds zero zero) (ds zero zero)) (ηs (suc zero) (suc zero)) (mulS (ds zero zero) (ds zero (suc zero))) (ηs (suc zero) (suc zero)) (ηs (suc zero) zero) (mulS (ds zero (suc zero)) (ds zero zero)) (ηs (suc zero) (suc zero)) (mulS (ds zero (suc zero)) (ds zero (suc zero))) _ _ _ PE.refl PE.refl PE.refl PE.refl
Q₂-iso₀ zero (suc zero) zero zero = nested (εs zero zero) (εs (suc zero) zero) (ηs zero zero) (ηs zero zero) (mulS (ds zero zero) (ds (suc zero) zero)) (ηs zero (suc zero)) (mulS (ds zero zero) (ds (suc zero) (suc zero))) (ηs zero (suc zero)) (ηs zero zero) (mulS (ds zero (suc zero)) (ds (suc zero) zero)) (ηs zero (suc zero)) (mulS (ds zero (suc zero)) (ds (suc zero) (suc zero))) _ _ _ PE.refl PE.refl PE.refl PE.refl
Q₂-iso₀ zero (suc zero) zero (suc zero) = nested (εs zero zero) (εs (suc zero) (suc zero)) (ηs zero zero) (ηs (suc zero) zero) (mulS (ds zero zero) (ds (suc zero) zero)) (ηs (suc zero) (suc zero)) (mulS (ds zero zero) (ds (suc zero) (suc zero))) (ηs zero (suc zero)) (ηs (suc zero) zero) (mulS (ds zero (suc zero)) (ds (suc zero) zero)) (ηs (suc zero) (suc zero)) (mulS (ds zero (suc zero)) (ds (suc zero) (suc zero))) _ _ _ PE.refl PE.refl PE.refl PE.refl
Q₂-iso₀ zero (suc zero) (suc zero) zero = nested (εs zero (suc zero)) (εs (suc zero) zero) (ηs (suc zero) zero) (ηs zero zero) (mulS (ds zero zero) (ds (suc zero) zero)) (ηs zero (suc zero)) (mulS (ds zero zero) (ds (suc zero) (suc zero))) (ηs (suc zero) (suc zero)) (ηs zero zero) (mulS (ds zero (suc zero)) (ds (suc zero) zero)) (ηs zero (suc zero)) (mulS (ds zero (suc zero)) (ds (suc zero) (suc zero))) _ _ _ PE.refl PE.refl PE.refl PE.refl
Q₂-iso₀ zero (suc zero) (suc zero) (suc zero) = nested (εs zero (suc zero)) (εs (suc zero) (suc zero)) (ηs (suc zero) zero) (ηs (suc zero) zero) (mulS (ds zero zero) (ds (suc zero) zero)) (ηs (suc zero) (suc zero)) (mulS (ds zero zero) (ds (suc zero) (suc zero))) (ηs (suc zero) (suc zero)) (ηs (suc zero) zero) (mulS (ds zero (suc zero)) (ds (suc zero) zero)) (ηs (suc zero) (suc zero)) (mulS (ds zero (suc zero)) (ds (suc zero) (suc zero))) _ _ _ PE.refl PE.refl PE.refl PE.refl
Q₂-iso₀ (suc zero) zero zero zero = nested (εs (suc zero) zero) (εs zero zero) (ηs zero zero) (ηs zero zero) (mulS (ds (suc zero) zero) (ds zero zero)) (ηs zero (suc zero)) (mulS (ds (suc zero) zero) (ds zero (suc zero))) (ηs zero (suc zero)) (ηs zero zero) (mulS (ds (suc zero) (suc zero)) (ds zero zero)) (ηs zero (suc zero)) (mulS (ds (suc zero) (suc zero)) (ds zero (suc zero))) _ _ _ PE.refl PE.refl PE.refl PE.refl
Q₂-iso₀ (suc zero) zero zero (suc zero) = nested (εs (suc zero) zero) (εs zero (suc zero)) (ηs zero zero) (ηs (suc zero) zero) (mulS (ds (suc zero) zero) (ds zero zero)) (ηs (suc zero) (suc zero)) (mulS (ds (suc zero) zero) (ds zero (suc zero))) (ηs zero (suc zero)) (ηs (suc zero) zero) (mulS (ds (suc zero) (suc zero)) (ds zero zero)) (ηs (suc zero) (suc zero)) (mulS (ds (suc zero) (suc zero)) (ds zero (suc zero))) _ _ _ PE.refl PE.refl PE.refl PE.refl
Q₂-iso₀ (suc zero) zero (suc zero) zero = nested (εs (suc zero) (suc zero)) (εs zero zero) (ηs (suc zero) zero) (ηs zero zero) (mulS (ds (suc zero) zero) (ds zero zero)) (ηs zero (suc zero)) (mulS (ds (suc zero) zero) (ds zero (suc zero))) (ηs (suc zero) (suc zero)) (ηs zero zero) (mulS (ds (suc zero) (suc zero)) (ds zero zero)) (ηs zero (suc zero)) (mulS (ds (suc zero) (suc zero)) (ds zero (suc zero))) _ _ _ PE.refl PE.refl PE.refl PE.refl
Q₂-iso₀ (suc zero) zero (suc zero) (suc zero) = nested (εs (suc zero) (suc zero)) (εs zero (suc zero)) (ηs (suc zero) zero) (ηs (suc zero) zero) (mulS (ds (suc zero) zero) (ds zero zero)) (ηs (suc zero) (suc zero)) (mulS (ds (suc zero) zero) (ds zero (suc zero))) (ηs (suc zero) (suc zero)) (ηs (suc zero) zero) (mulS (ds (suc zero) (suc zero)) (ds zero zero)) (ηs (suc zero) (suc zero)) (mulS (ds (suc zero) (suc zero)) (ds zero (suc zero))) _ _ _ PE.refl PE.refl PE.refl PE.refl
Q₂-iso₀ (suc zero) (suc zero) zero zero = nested (εs (suc zero) zero) (εs (suc zero) zero) (ηs zero zero) (ηs zero zero) (mulS (ds (suc zero) zero) (ds (suc zero) zero)) (ηs zero (suc zero)) (mulS (ds (suc zero) zero) (ds (suc zero) (suc zero))) (ηs zero (suc zero)) (ηs zero zero) (mulS (ds (suc zero) (suc zero)) (ds (suc zero) zero)) (ηs zero (suc zero)) (mulS (ds (suc zero) (suc zero)) (ds (suc zero) (suc zero))) _ _ _ PE.refl PE.refl PE.refl PE.refl
Q₂-iso₀ (suc zero) (suc zero) zero (suc zero) = nested (εs (suc zero) zero) (εs (suc zero) (suc zero)) (ηs zero zero) (ηs (suc zero) zero) (mulS (ds (suc zero) zero) (ds (suc zero) zero)) (ηs (suc zero) (suc zero)) (mulS (ds (suc zero) zero) (ds (suc zero) (suc zero))) (ηs zero (suc zero)) (ηs (suc zero) zero) (mulS (ds (suc zero) (suc zero)) (ds (suc zero) zero)) (ηs (suc zero) (suc zero)) (mulS (ds (suc zero) (suc zero)) (ds (suc zero) (suc zero))) _ _ _ PE.refl PE.refl PE.refl PE.refl
Q₂-iso₀ (suc zero) (suc zero) (suc zero) zero = nested (εs (suc zero) (suc zero)) (εs (suc zero) zero) (ηs (suc zero) zero) (ηs zero zero) (mulS (ds (suc zero) zero) (ds (suc zero) zero)) (ηs zero (suc zero)) (mulS (ds (suc zero) zero) (ds (suc zero) (suc zero))) (ηs (suc zero) (suc zero)) (ηs zero zero) (mulS (ds (suc zero) (suc zero)) (ds (suc zero) zero)) (ηs zero (suc zero)) (mulS (ds (suc zero) (suc zero)) (ds (suc zero) (suc zero))) _ _ _ PE.refl PE.refl PE.refl PE.refl
Q₂-iso₀ (suc zero) (suc zero) (suc zero) (suc zero) = nested (εs (suc zero) (suc zero)) (εs (suc zero) (suc zero)) (ηs (suc zero) zero) (ηs (suc zero) zero) (mulS (ds (suc zero) zero) (ds (suc zero) zero)) (ηs (suc zero) (suc zero)) (mulS (ds (suc zero) zero) (ds (suc zero) (suc zero))) (ηs (suc zero) (suc zero)) (ηs (suc zero) zero) (mulS (ds (suc zero) (suc zero)) (ds (suc zero) zero)) (ηs (suc zero) (suc zero)) (mulS (ds (suc zero) (suc zero)) (ds (suc zero) (suc zero))) _ _ _ PE.refl PE.refl PE.refl PE.refl

Q₂-wires : ∀ i j k l → Q₂ i j k l ≈ act₂ N (act₃ N W₀₂₁₃) i j k l
Q₂-wires i j k l = trans (Q₂-iso₀ i j k l) (sym (act₂-cong N (act₃-cong N W≈V₀₂₁₃) i j k l))

Q₃-iso₀ : ∀ i j k l → Q₃ i j k l ≈ act₂ N (act₃ N V₀₃₁₂) i j k l
Q₃-iso₀ zero zero zero zero = nested (εs zero zero) (εs zero zero) (ηs zero zero) (ηs zero zero) (mulS (ds zero zero) (ds zero zero)) (ηs zero (suc zero)) (mulS (ds zero (suc zero)) (ds zero zero)) (ηs zero (suc zero)) (ηs zero zero) (mulS (ds zero zero) (ds zero (suc zero))) (ηs zero (suc zero)) (mulS (ds zero (suc zero)) (ds zero (suc zero))) _ _ _ PE.refl PE.refl PE.refl PE.refl
Q₃-iso₀ zero zero zero (suc zero) = nested (εs zero (suc zero)) (εs zero zero) (ηs zero zero) (ηs (suc zero) zero) (mulS (ds zero zero) (ds zero zero)) (ηs (suc zero) (suc zero)) (mulS (ds zero (suc zero)) (ds zero zero)) (ηs zero (suc zero)) (ηs (suc zero) zero) (mulS (ds zero zero) (ds zero (suc zero))) (ηs (suc zero) (suc zero)) (mulS (ds zero (suc zero)) (ds zero (suc zero))) _ _ _ PE.refl PE.refl PE.refl PE.refl
Q₃-iso₀ zero zero (suc zero) zero = nested (εs zero zero) (εs zero (suc zero)) (ηs (suc zero) zero) (ηs zero zero) (mulS (ds zero zero) (ds zero zero)) (ηs zero (suc zero)) (mulS (ds zero (suc zero)) (ds zero zero)) (ηs (suc zero) (suc zero)) (ηs zero zero) (mulS (ds zero zero) (ds zero (suc zero))) (ηs zero (suc zero)) (mulS (ds zero (suc zero)) (ds zero (suc zero))) _ _ _ PE.refl PE.refl PE.refl PE.refl
Q₃-iso₀ zero zero (suc zero) (suc zero) = nested (εs zero (suc zero)) (εs zero (suc zero)) (ηs (suc zero) zero) (ηs (suc zero) zero) (mulS (ds zero zero) (ds zero zero)) (ηs (suc zero) (suc zero)) (mulS (ds zero (suc zero)) (ds zero zero)) (ηs (suc zero) (suc zero)) (ηs (suc zero) zero) (mulS (ds zero zero) (ds zero (suc zero))) (ηs (suc zero) (suc zero)) (mulS (ds zero (suc zero)) (ds zero (suc zero))) _ _ _ PE.refl PE.refl PE.refl PE.refl
Q₃-iso₀ zero (suc zero) zero zero = nested (εs zero zero) (εs (suc zero) zero) (ηs zero zero) (ηs zero zero) (mulS (ds zero zero) (ds (suc zero) zero)) (ηs zero (suc zero)) (mulS (ds zero (suc zero)) (ds (suc zero) zero)) (ηs zero (suc zero)) (ηs zero zero) (mulS (ds zero zero) (ds (suc zero) (suc zero))) (ηs zero (suc zero)) (mulS (ds zero (suc zero)) (ds (suc zero) (suc zero))) _ _ _ PE.refl PE.refl PE.refl PE.refl
Q₃-iso₀ zero (suc zero) zero (suc zero) = nested (εs zero (suc zero)) (εs (suc zero) zero) (ηs zero zero) (ηs (suc zero) zero) (mulS (ds zero zero) (ds (suc zero) zero)) (ηs (suc zero) (suc zero)) (mulS (ds zero (suc zero)) (ds (suc zero) zero)) (ηs zero (suc zero)) (ηs (suc zero) zero) (mulS (ds zero zero) (ds (suc zero) (suc zero))) (ηs (suc zero) (suc zero)) (mulS (ds zero (suc zero)) (ds (suc zero) (suc zero))) _ _ _ PE.refl PE.refl PE.refl PE.refl
Q₃-iso₀ zero (suc zero) (suc zero) zero = nested (εs zero zero) (εs (suc zero) (suc zero)) (ηs (suc zero) zero) (ηs zero zero) (mulS (ds zero zero) (ds (suc zero) zero)) (ηs zero (suc zero)) (mulS (ds zero (suc zero)) (ds (suc zero) zero)) (ηs (suc zero) (suc zero)) (ηs zero zero) (mulS (ds zero zero) (ds (suc zero) (suc zero))) (ηs zero (suc zero)) (mulS (ds zero (suc zero)) (ds (suc zero) (suc zero))) _ _ _ PE.refl PE.refl PE.refl PE.refl
Q₃-iso₀ zero (suc zero) (suc zero) (suc zero) = nested (εs zero (suc zero)) (εs (suc zero) (suc zero)) (ηs (suc zero) zero) (ηs (suc zero) zero) (mulS (ds zero zero) (ds (suc zero) zero)) (ηs (suc zero) (suc zero)) (mulS (ds zero (suc zero)) (ds (suc zero) zero)) (ηs (suc zero) (suc zero)) (ηs (suc zero) zero) (mulS (ds zero zero) (ds (suc zero) (suc zero))) (ηs (suc zero) (suc zero)) (mulS (ds zero (suc zero)) (ds (suc zero) (suc zero))) _ _ _ PE.refl PE.refl PE.refl PE.refl
Q₃-iso₀ (suc zero) zero zero zero = nested (εs (suc zero) zero) (εs zero zero) (ηs zero zero) (ηs zero zero) (mulS (ds (suc zero) zero) (ds zero zero)) (ηs zero (suc zero)) (mulS (ds (suc zero) (suc zero)) (ds zero zero)) (ηs zero (suc zero)) (ηs zero zero) (mulS (ds (suc zero) zero) (ds zero (suc zero))) (ηs zero (suc zero)) (mulS (ds (suc zero) (suc zero)) (ds zero (suc zero))) _ _ _ PE.refl PE.refl PE.refl PE.refl
Q₃-iso₀ (suc zero) zero zero (suc zero) = nested (εs (suc zero) (suc zero)) (εs zero zero) (ηs zero zero) (ηs (suc zero) zero) (mulS (ds (suc zero) zero) (ds zero zero)) (ηs (suc zero) (suc zero)) (mulS (ds (suc zero) (suc zero)) (ds zero zero)) (ηs zero (suc zero)) (ηs (suc zero) zero) (mulS (ds (suc zero) zero) (ds zero (suc zero))) (ηs (suc zero) (suc zero)) (mulS (ds (suc zero) (suc zero)) (ds zero (suc zero))) _ _ _ PE.refl PE.refl PE.refl PE.refl
Q₃-iso₀ (suc zero) zero (suc zero) zero = nested (εs (suc zero) zero) (εs zero (suc zero)) (ηs (suc zero) zero) (ηs zero zero) (mulS (ds (suc zero) zero) (ds zero zero)) (ηs zero (suc zero)) (mulS (ds (suc zero) (suc zero)) (ds zero zero)) (ηs (suc zero) (suc zero)) (ηs zero zero) (mulS (ds (suc zero) zero) (ds zero (suc zero))) (ηs zero (suc zero)) (mulS (ds (suc zero) (suc zero)) (ds zero (suc zero))) _ _ _ PE.refl PE.refl PE.refl PE.refl
Q₃-iso₀ (suc zero) zero (suc zero) (suc zero) = nested (εs (suc zero) (suc zero)) (εs zero (suc zero)) (ηs (suc zero) zero) (ηs (suc zero) zero) (mulS (ds (suc zero) zero) (ds zero zero)) (ηs (suc zero) (suc zero)) (mulS (ds (suc zero) (suc zero)) (ds zero zero)) (ηs (suc zero) (suc zero)) (ηs (suc zero) zero) (mulS (ds (suc zero) zero) (ds zero (suc zero))) (ηs (suc zero) (suc zero)) (mulS (ds (suc zero) (suc zero)) (ds zero (suc zero))) _ _ _ PE.refl PE.refl PE.refl PE.refl
Q₃-iso₀ (suc zero) (suc zero) zero zero = nested (εs (suc zero) zero) (εs (suc zero) zero) (ηs zero zero) (ηs zero zero) (mulS (ds (suc zero) zero) (ds (suc zero) zero)) (ηs zero (suc zero)) (mulS (ds (suc zero) (suc zero)) (ds (suc zero) zero)) (ηs zero (suc zero)) (ηs zero zero) (mulS (ds (suc zero) zero) (ds (suc zero) (suc zero))) (ηs zero (suc zero)) (mulS (ds (suc zero) (suc zero)) (ds (suc zero) (suc zero))) _ _ _ PE.refl PE.refl PE.refl PE.refl
Q₃-iso₀ (suc zero) (suc zero) zero (suc zero) = nested (εs (suc zero) (suc zero)) (εs (suc zero) zero) (ηs zero zero) (ηs (suc zero) zero) (mulS (ds (suc zero) zero) (ds (suc zero) zero)) (ηs (suc zero) (suc zero)) (mulS (ds (suc zero) (suc zero)) (ds (suc zero) zero)) (ηs zero (suc zero)) (ηs (suc zero) zero) (mulS (ds (suc zero) zero) (ds (suc zero) (suc zero))) (ηs (suc zero) (suc zero)) (mulS (ds (suc zero) (suc zero)) (ds (suc zero) (suc zero))) _ _ _ PE.refl PE.refl PE.refl PE.refl
Q₃-iso₀ (suc zero) (suc zero) (suc zero) zero = nested (εs (suc zero) zero) (εs (suc zero) (suc zero)) (ηs (suc zero) zero) (ηs zero zero) (mulS (ds (suc zero) zero) (ds (suc zero) zero)) (ηs zero (suc zero)) (mulS (ds (suc zero) (suc zero)) (ds (suc zero) zero)) (ηs (suc zero) (suc zero)) (ηs zero zero) (mulS (ds (suc zero) zero) (ds (suc zero) (suc zero))) (ηs zero (suc zero)) (mulS (ds (suc zero) (suc zero)) (ds (suc zero) (suc zero))) _ _ _ PE.refl PE.refl PE.refl PE.refl
Q₃-iso₀ (suc zero) (suc zero) (suc zero) (suc zero) = nested (εs (suc zero) (suc zero)) (εs (suc zero) (suc zero)) (ηs (suc zero) zero) (ηs (suc zero) zero) (mulS (ds (suc zero) zero) (ds (suc zero) zero)) (ηs (suc zero) (suc zero)) (mulS (ds (suc zero) (suc zero)) (ds (suc zero) zero)) (ηs (suc zero) (suc zero)) (ηs (suc zero) zero) (mulS (ds (suc zero) zero) (ds (suc zero) (suc zero))) (ηs (suc zero) (suc zero)) (mulS (ds (suc zero) (suc zero)) (ds (suc zero) (suc zero))) _ _ _ PE.refl PE.refl PE.refl PE.refl

Q₃-wires : ∀ i j k l → Q₃ i j k l ≈ act₂ N (act₃ N W₀₃₁₂) i j k l
Q₃-wires i j k l = trans (Q₃-iso₀ i j k l) (sym (act₂-cong N (act₃-cong N W≈V₀₃₁₂) i j k l))

-- Triangle inequalities for an abstract functional F on tensors.  The wires w₀₁, … join the legs named by the
-- subscripts and have value 2^d; qᵢ stands for Qᵢ, locally isomorphic to the product of its two wires
-- (restrictions both ways, `Q₁-wires` and its analogues).
module Triangle
  {T : Set} (_≲_ : T → T → Set) (_⊕_ _⊠_ : T → T → T) (F : T → ℕ)
  (mono : ∀ {x y} → x ≲ y → F x ℕ.≤ F y)
  (mult : ∀ x y → F (x ⊠ y) ≡ F x *ℕ F y)
  (subadd : ∀ x y → F (x ⊕ y) ℕ.≤ F x +ℕ F y)
  (w₀₁ w₂₃ w₀₂ w₁₃ w₀₃ w₁₂ : T) (d₀₁ d₂₃ d₀₂ d₁₃ d₀₃ d₁₂ : ℕ)
  (v₀₁ : F w₀₁ ≡ 2 ^ d₀₁) (v₂₃ : F w₂₃ ≡ 2 ^ d₂₃) (v₀₂ : F w₀₂ ≡ 2 ^ d₀₂)
  (v₁₃ : F w₁₃ ≡ 2 ^ d₁₃) (v₀₃ : F w₀₃ ≡ 2 ^ d₀₃) (v₁₂ : F w₁₂ ≡ 2 ^ d₁₂)
  (q₁ q₂ q₃ : T)
  (q₁→ : q₁ ≲ (w₀₁ ⊠ w₂₃)) (q₁← : (w₀₁ ⊠ w₂₃) ≲ q₁)
  (q₂→ : q₂ ≲ (w₀₂ ⊠ w₁₃)) (q₂← : (w₀₂ ⊠ w₁₃) ≲ q₂)
  (q₃→ : q₃ ≲ (w₀₃ ⊠ w₁₂)) (q₃← : (w₀₃ ⊠ w₁₂) ≲ q₃)
  -- Q₂ = Q₁ +ℕ Q₃, Q₁ = Q₂ - Q₃ and Q₃ = Q₂ - Q₁ (the sign is a local isomorphism)
  (r₂ : q₂ ≲ (q₁ ⊕ q₃)) (r₁ : q₁ ≲ (q₂ ⊕ q₃)) (r₃ : q₃ ≲ (q₂ ⊕ q₁))
  where

  private
    value : ∀ {q w w′ a b} → q ≲ (w ⊠ w′) → (w ⊠ w′) ≲ q → F w ≡ 2 ^ a → F w′ ≡ 2 ^ b → F q ≡ 2 ^ (a +ℕ b)
    value {q} {w} {w′} {a} {b} to from vw vw′ =
      PE.trans (NP.≤-antisym (mono to) (mono from)
               )
            (PE.trans (mult w w′)
              (PE.trans (PE.cong₂ _*ℕ_ vw vw′) (PE.sym (NP.^-distribˡ-+-* 2 a b))))


  F-Q₁ : F q₁ ≡ 2 ^ (d₀₁ +ℕ d₂₃)
  F-Q₁ = value {a = d₀₁} {b = d₂₃} q₁→ q₁← v₀₁ v₂₃
  F-Q₂ : F q₂ ≡ 2 ^ (d₀₂ +ℕ d₁₃)
  F-Q₂ = value {a = d₀₂} {b = d₁₃} q₂→ q₂← v₀₂ v₁₃
  F-Q₃ : F q₃ ≡ 2 ^ (d₀₃ +ℕ d₁₂)
  F-Q₃ = value {a = d₀₃} {b = d₁₂} q₃→ q₃← v₀₃ v₁₂

  private
    tri : ∀ {x y z} a b c → F x ≡ 2 ^ a → F y ≡ 2 ^ b → F z ≡ 2 ^ c → x ≲ (y ⊕ z) → 2 ^ a ℕ.≤ 2 ^ b +ℕ 2 ^ c
    tri {x} {y} {z} a b c fx fy fz r =
      NP.≤-trans (NP.≤-reflexive (PE.sym fx)) (NP.≤-trans (mono r)
        (NP.≤-trans (subadd y z) (NP.≤-reflexive (PE.cong₂ _+ℕ_ fy fz))))

  triangle₂ : 2 ^ (d₀₂ +ℕ d₁₃) ℕ.≤ 2 ^ (d₀₁ +ℕ d₂₃) +ℕ 2 ^ (d₀₃ +ℕ d₁₂)
  triangle₂ = tri (d₀₂ +ℕ d₁₃) (d₀₁ +ℕ d₂₃) (d₀₃ +ℕ d₁₂) F-Q₂ F-Q₁ F-Q₃ r₂
  triangle₁ : 2 ^ (d₀₁ +ℕ d₂₃) ℕ.≤ 2 ^ (d₀₂ +ℕ d₁₃) +ℕ 2 ^ (d₀₃ +ℕ d₁₂)
  triangle₁ = tri (d₀₁ +ℕ d₂₃) (d₀₂ +ℕ d₁₃) (d₀₃ +ℕ d₁₂) F-Q₁ F-Q₂ F-Q₃ r₁
  triangle₃ : 2 ^ (d₀₃ +ℕ d₁₂) ℕ.≤ 2 ^ (d₀₂ +ℕ d₁₃) +ℕ 2 ^ (d₀₁ +ℕ d₂₃)
  triangle₃ = tri (d₀₃ +ℕ d₁₂) (d₀₂ +ℕ d₁₃) (d₀₁ +ℕ d₂₃) F-Q₃ F-Q₂ F-Q₁ r₃
