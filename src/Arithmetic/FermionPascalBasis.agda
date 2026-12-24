{-# OPTIONS --safe --without-K #-}
-- The Pascal inverse of the fermion pairing, indexed by the basis of Pascal's recurrence.
--
-- `Arithmetic.FermionPascal.inverse` is stated on increasing words. A basis index
-- i : Basis n d = Fin (choose n d) names the word `word i`, the image of i under
-- `Arithmetic.FermionLabel.basis↔increasing`. Reindexing gives
--
--   * `word`, `word-increasing`, `word-injective`: i ↦ occupied modes of `decode i`;
--   * `pairingB i j = pairing (word i) (word j)`: the pairing on basis indices;
--   * `δB`: `Matrix.Compound.δ` on words of basis indices is the Kronecker delta of Fin;
--   * `label-word H i`: `Bounded H (decode {n} {d} i)` gives `Pascal.Label H (word i)`
--     (via `Arithmetic.FermionLabel.bounded↔label`'s energy identity `energy-word`);
--   * `inverseB n d H`: a kernel B on words with
--       Σ_{M : word of energy ≤ H} B (word i) M · pairing M (word j) = δB i j
--     for all basis indices i, j with `Bounded H (decode {n} {d} i)` and
--     `Bounded H (decode {n} {d} j)`.
--
-- Source: Arithmetic.FermionPascal.inverse (counterpart of `pairing_left_inverse`,
--   openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2,
--   lean/OAI/LinearAlgebra/SpectralBooks/Fermion/PascalInverse.lean);
--   the reindexing is a specialization along a bijection.
module Arithmetic.FermionPascalBasis where

open import Data.Nat.Base using (ℕ; _≤_)
open import Data.Integer.Base as ℤ using (ℤ; 0ℤ; 1ℤ)
open import Data.Integer.Properties using (+-*-commutativeRing)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Properties using (_≟_)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂)
open import Data.Product.Properties using (Σ-≡,≡→≡)
open import Function.Bundles using (Inverse)
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst)

open import Arithmetic.FermionBasis using (Basis; decode; weight)
open import Arithmetic.FermionEnergy using (Bounded; energy)
open import Arithmetic.FermionLabel using (basis↔increasing; energy-occupied; increasing-irrelevant)
import Arithmetic.FermionPascal as Pascal
open import Matrix.Compound +-*-commutativeRing using (Word; Kernel; δ)
open import Matrix.CauchyBinet +-*-commutativeRing using (term-units-same; term-units-diff)
open import Matrix.Determinant.Sign +-*-commutativeRing using (Increasing)

private variable n d : ℕ

word : ∀ {n d} → Basis n d → Word n d
word {n} {d} i = proj₁ (Inverse.to (basis↔increasing {n} {d}) i)

word-increasing : ∀ {n d} (i : Basis n d) → Increasing 0 (word {n} {d} i)
word-increasing {n} {d} i = proj₂ (Inverse.to (basis↔increasing {n} {d}) i)

word-injective : ∀ {n d} {i j : Basis n d} → word {n} {d} i ≡ word {n} {d} j → i ≡ j
word-injective {n} {d} {i} {j} e = trans (sym step) back
  where
    to≡ : Inverse.to (basis↔increasing {n} {d}) i ≡ Inverse.to (basis↔increasing {n} {d}) j
    to≡ = Σ-≡,≡→≡ (e , increasing-irrelevant _ _ _)
    step : Inverse.from (basis↔increasing {n} {d}) (Inverse.to (basis↔increasing {n} {d}) j) ≡ i
    step = Inverse.inverseʳ (basis↔increasing {n} {d}) {i} {Inverse.to (basis↔increasing {n} {d}) j} (sym to≡)
    back : Inverse.from (basis↔increasing {n} {d}) (Inverse.to (basis↔increasing {n} {d}) j) ≡ j
    back = Inverse.inverseʳ (basis↔increasing {n} {d}) {j} {Inverse.to (basis↔increasing {n} {d}) j} refl

-- The pairing and its Pascal inverse on basis indices.
pairingB : ∀ {n d} → Basis n d → Basis n d → ℤ
pairingB {n} {d} i j = Pascal.pairing (word {n} {d} i) (word {n} {d} j)

-- Kronecker delta of Fin, as an integer.
δ-dec : ∀ {A : Set} {x y : A} → Dec (x ≡ y) → ℤ
δ-dec (yes _) = 1ℤ
δ-dec (no _)  = 0ℤ

δB : ∀ {m} → Fin m → Fin m → ℤ
δB i j = δ-dec (i ≟ j)

δ-word : ∀ {n d} (i j : Basis n d) → δ (word {n} {d} i) (word {n} {d} j) ≡ δB i j
δ-word {n} {d} i j = go (i ≟ j)
  where
    go : (q : Dec (i ≡ j)) → δ (word {n} {d} i) (word {n} {d} j) ≡ δ-dec q
    go (yes refl) = term-units-same (word {n} {d} i)
    go (no ne)    = term-units-diff (word {n} {d} i) (word {n} {d} j) (λ e → ne (word-injective {n} {d} e))

energy-word : ∀ {n d} (i : Basis n d) → Pascal.energy (word {n} {d} i) ≡ energy (decode {n} {d} i)
energy-word {n} {d} i = energy-occupied (decode {n} {d} i) (weight {n} {d} i)

label-word : ∀ {n d} H (i : Basis n d) → Bounded H (decode {n} {d} i) → Pascal.Label H (word {n} {d} i)
label-word {n} {d} H i b = word-increasing {n} {d} i , subst (_≤ H) (sym (energy-word {n} {d} i)) b

LeftInverseB : ∀ n d → ℕ → Kernel n n d → Set
LeftInverseB n d H B = ∀ (i j : Basis n d) → Bounded H (decode {n} {d} i) → Bounded H (decode {n} {d} j) →
  Pascal.Σ≤ H (λ M → B (word {n} {d} i) M ℤ.* Pascal.pairing M (word {n} {d} j)) ≡ δB i j

inverseB : ∀ n d H → Σ (Kernel n n d) (LeftInverseB n d H)
inverseB n d H = go (Pascal.inverse {n} {d} H)
  where
    go : Σ (Kernel n n d) (λ B → ∀ I J → Pascal.Label H I → Pascal.Label H J →
           Pascal.Σ≤ H (λ M → B I M ℤ.* Pascal.pairing M J) ≡ δ I J) → Σ (Kernel n n d) (LeftInverseB n d H)
    go (B , eq) = B , λ i j bi bj →
      trans (eq (word {n} {d} i) (word {n} {d} j) (label-word {n} {d} H i bi) (label-word {n} {d} H j bj)) (δ-word {n} {d} i j)
