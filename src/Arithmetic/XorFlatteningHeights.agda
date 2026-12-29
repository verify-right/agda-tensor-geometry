{-# OPTIONS --safe --without-K #-}
-- Mode-1 flattenings of the 2×2×2 tensors X (a ⊕ b ⊕ c = 0) and D (a = b = c) are 2×4 integer matrices
--   X: [1 0 0 1; 0 1 1 0]    D: [1 0 0 0; 0 0 0 1]   (columns indexed by (b,c) = 00, 01, 10, 11).
-- For both, the gcd of the 2×2 minors is 1 and the largest absolute 2×2 minor is 1 (`gcd-X`, `max-X`, `gcd-D`, `max-D`).
-- So the primitive minor height U₂/D₂ is 1 for both and the flattening rank is 2 for both, while the tensor ranks over ℤ
-- are 3 and 2 (`Tensor.XorRankZ`). Flattening ranks and minor heights do not determine tensor rank. The flattening along
-- the other two legs is the same matrix, since X and D are symmetric under permuting the legs.
-- This is an arithmetic certificate for two 2×2×2 tensors. It is unrelated to the Gaussian common-frame obstruction
-- of examples/haskell/XorProfileObstruction.hs (a statement about frame-independent scalar assignments).
module Arithmetic.XorFlatteningHeights where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; z≤n; s≤s)
open import Data.Nat.Properties using (_≤?_)
import Data.Nat.Divisibility as ND
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Fin.Properties using (all?)
open import Data.Integer.Base as ℤ using (ℤ; +_; ∣_∣)
import Data.Integer.Properties as Z
open import Relation.Nullary.Decidable using (True; toWitness)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; sym; trans)
import Algebra.Bundles
open import Data.Unit using (tt)
open import Matrix.Base (Algebra.Bundles.CommutativeRing.semiring Z.+-*-commutativeRing) using (Matrix)
open import Matrix.Determinant Z.+-*-commutativeRing using (det; det-cong)
open import Arithmetic.TorsionDeterminantalDivisor using (minor; minors-gcd; minors-gcd-divides; minors-gcd-greatest)
open import Arithmetic.MinorProductBound using (minors-max; minors-max-≥; minors-max-least)

FX FD : Matrix 2 4
FX zero zero = + 1
FX zero (suc zero) = + 0
FX zero (suc (suc zero)) = + 0
FX zero (suc (suc (suc zero))) = + 1
FX (suc zero) zero = + 0
FX (suc zero) (suc zero) = + 1
FX (suc zero) (suc (suc zero)) = + 1
FX (suc zero) (suc (suc (suc zero))) = + 0
FD zero zero = + 1
FD zero (suc zero) = + 0
FD zero (suc (suc zero)) = + 0
FD zero (suc (suc (suc zero))) = + 0
FD (suc zero) zero = + 0
FD (suc zero) (suc zero) = + 0
FD (suc zero) (suc (suc zero)) = + 0
FD (suc zero) (suc (suc (suc zero))) = + 1

-- The two-element index functions with the given values.
pick : ∀ {n} → Fin n → Fin n → Fin 2 → Fin n
pick a b zero = a
pick a b (suc zero) = b

pick-eta : ∀ {n} (i : Fin 2 → Fin n) → ∀ k → i k ≡ pick (i zero) (i (suc zero)) k
pick-eta i zero = refl
pick-eta i (suc zero) = refl

private
  small : Matrix 2 4 → Set
  small A = ∀ a b c d → ∣ det (minor A (pick a b) (pick c d)) ∣ ≤ 1

  small? : (A : Matrix 2 4) → _
  small? A = all? λ a → all? λ b → all? λ c → all? λ d → ∣ det (minor A (pick a b) (pick c d)) ∣ ≤? 1

  ⌊_⌋ : (A : Matrix 2 4) → True (small? A) → small A
  ⌊ A ⌋ t = toWitness t

  bound : (A : Matrix 2 4) → small A → ∀ (i : Fin 2 → Fin 2) (j : Fin 2 → Fin 4) → ∣ det (minor A i j) ∣ ≤ 1
  bound A s i j = subst≤ (cong ∣_∣ (sym (det-cong {M = minor A i j} {N = minor A (pick (i zero) (i (suc zero))) (pick (j zero) (j (suc zero)))}
      λ a b → trans (cong (λ x → A x (j b)) (pick-eta i a)) (cong (A (pick (i zero) (i (suc zero)) a)) (pick-eta j b))))) 
      (s (i zero) (i (suc zero)) (j zero) (j (suc zero)))
    where
    subst≤ : ∀ {x y : ℕ} → x ≡ y → y ≤ 1 → x ≤ 1
    subst≤ refl h = h

private
  smallX : small FX
  smallX = ⌊ FX ⌋ tt
  smallD : small FD
  smallD = ⌊ FD ⌋ tt

max-X : minors-max FX 2 ≤ 1
max-X = minors-max-least FX 2 (bound FX smallX)

max-D : minors-max FD 2 ≤ 1
max-D = minors-max-least FD 2 (bound FD smallD)

-- The gcd of the 2×2 minors divides the minor on columns 0,1 (X) or 0,3 (D), which equals 1; and 1 divides everything.
private
  one-∣ : ∀ n → 1 ND.∣ n
  one-∣ n = ND.1∣ n
  ∣1⇒≡1 : ∀ {d} → d ND.∣ 1 → d ≡ 1
  ∣1⇒≡1 h = ND.∣1⇒≡1 h

gcd-X : minors-gcd FX 2 ≡ 1
gcd-X = ∣1⇒≡1 (minors-gcd-divides FX 2 (pick zero (suc zero)) (pick zero (suc zero)))

gcd-D : minors-gcd FD 2 ≡ 1
gcd-D = ∣1⇒≡1 (minors-gcd-divides FD 2 (pick zero (suc zero)) (pick zero (suc (suc (suc zero)))))
