{-# OPTIONS --safe --without-K #-}
-- A nonzero k-minor needs k ≤ m rows and k ≤ n columns.
--
-- Statement: for A : m × n over a commutative ring and I : Fin k → Fin m, J : Fin k → Fin n,
-- det (A_{I,J}) ≉ 0 implies k ≤ m and k ≤ n.
-- Proof: the rows of the minor are f(I a) with f i = (A i (J b))_b. The map τ ↦ D (map f τ) is alternating
-- (`alt-map`), so it equals ε τ times its value at `sort τ` (`sort-alternating`). `sort-classify` says the sorted
-- word is increasing, whence k ≤ m by `increasing-bound`, or repeats a letter, whence the minor vanishes.
-- Columns follow by `det-transpose`.
-- Source: S. Lang, Algebra, Chapter XIII §4 (alternating forms).
open import Algebra.Bundles using (CommutativeRing)
module Arithmetic.MinorSizeBound {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R hiding (zero)
open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Vec.Base using (Vec; map; tabulate)
open import Data.Vec.Properties using (tabulate-∘)
open import Data.Empty using (⊥-elim)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Nullary using (¬_)
import Relation.Binary.PropositionalEquality as P
open import Relation.Binary.Reasoning.Setoid setoid
open import Algebra.Alternating R using (alt-map; adjacent-zero)
open import Matrix.Base semiring using (Matrix)
open import Matrix.Determinant.Sign R using (ε; sort; sort-alternating; sort-classify; increasing-bound)
open import Matrix.Determinant R using (D; det; D-alternating)
open import Matrix.Determinant.Transpose R using (det-transpose)

private
  zeroʳ′ : ∀ x → x * 0# ≈ 0#
  zeroʳ′ = zeroʳ

rows-bound : ∀ {m k} (M : Matrix m k) (I : Fin k → Fin m) →
  ¬ (det (λ a b → M (I a) b) ≈ 0#) → k ℕ.≤ m
rows-bound {m} {k} M I nz with sort-classify (tabulate I)
... | inj₁ inc = increasing-bound (sort (tabulate I)) inc
... | inj₂ adj = ⊥-elim (nz (begin
  det (λ a b → M (I a) b)  ≈⟨ reflexive (P.cong D (tabulate-∘ M I)) ⟩
  G (tabulate I)           ≈⟨ sort-alternating alt (tabulate I) ⟩
  ε (tabulate I) * G (sort (tabulate I)) ≈⟨ *-congˡ (adjacent-zero alt adj) ⟩
  ε (tabulate I) * 0#      ≈⟨ zeroʳ′ _ ⟩
  0# ∎))
  where
  G : Vec (Fin m) k → Carrier
  G τ = D (map M τ)
  alt = alt-map M (D-alternating k)

cols-bound : ∀ {m n k} (M : Matrix m n) (I : Fin k → Fin m) (J : Fin k → Fin n) →
  ¬ (det (λ a b → M (I a) (J b)) ≈ 0#) → k ℕ.≤ m × k ℕ.≤ n
cols-bound M I J nz =
  rows-bound (λ i b → M i (J b)) I nz ,
  rows-bound (λ j a → M (I a) j) J (λ z → nz (trans (sym (det-transpose (λ a b → M (I a) (J b)))) z))
