{-# OPTIONS --safe --without-K #-}
module Arithmetic.FermionSeaEnergy where

-- Energy of an occupation-number state relative to a Fermi sea, and the
-- energy shift of a creation.
--
-- Lean source: `Fermion.energy` and
-- `Fermion.energy_add_eq_of_ladderOperator_ne_zero`
-- (abc-lean/src/Lib/Combinatorics/Fermion.lean).  Lean sums |level − M|
-- over the modes that differ from the sea (filled below M, empty above M
-- cost 0).  Here a filled mode at level l costs l ∸ M and an empty one
-- costs M ∸ l; each is zero on the sea side, so the two definitions agree.
-- The Lean proof is a classical hint only; this is a direct induction
-- on `Toggle` from `Arithmetic.FermionEnergy`.
--
-- `create-shift`:  Toggle true i x y  →  energy y + M ≡ energy x + level i.

open import Arithmetic.FermionBasis using (State)
open import Arithmetic.FermionEnergy using (Toggle; create-here; skip)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _∸_; _≤_; _<_)
open import Data.Nat.Properties using (+-comm; +-assoc; m∸n+n≡m; m≤n+m; +-cancelʳ-≤; ≤-trans; <⇒≱; <⇒≤; ≤-total; m≤n⇒m∸n≡0; +-identityˡ; +-identityʳ; ≤-reflexive)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Bool.Base using (Bool; true; false)
open import Data.Vec.Base using ([]; _∷_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Empty using (⊥)
open import Relation.Binary.PropositionalEquality as ≡ using (_≡_; refl; cong; trans; sym)

private variable
  n : ℕ

-- Cost of a mode at level l in occupation t, relative to the sea at M.
cost : ℕ → Bool → ℕ → ℕ
cost M true l = l ∸ M
cost M false l = M ∸ l

seaEnergy : ℕ → (Fin n → ℕ) → State n → ℕ
seaEnergy M lev [] = 0
seaEnergy M lev (t ∷ x) = cost M t (lev zero) + seaEnergy M (λ i → lev (suc i)) x

-- Filling a mode at level l changes the cost by exactly l − M.
cost-shift : ∀ M l → cost M true l + M ≡ cost M false l + l
cost-shift M l with ≤-total l M
... | inj₁ l≤M = trans (cong (_+ M) (m≤n⇒m∸n≡0 l≤M)) (sym (m∸n+n≡m l≤M))
... | inj₂ M≤l = trans (m∸n+n≡m M≤l) (trans (sym (+-identityˡ _)) (cong (_+ l) (sym (m≤n⇒m∸n≡0 M≤l))))

shuffle : ∀ (a b l M : ℕ) E → a + M ≡ b + l → (a + E) + M ≡ (b + E) + l
shuffle a b l M E e =
  trans (cong (_+ M) (+-comm a E))
  (trans (+-assoc E a M)
  (trans (cong (E +_) e)
  (trans (sym (+-assoc E b l)) (cong (_+ l) (+-comm E b)))))

create-shift : ∀ M (lev : Fin n → ℕ) {i : Fin n} {x y : State n} →
  Toggle true i x y → seaEnergy M lev y + M ≡ seaEnergy M lev x + lev i
create-shift M lev (create-here x) = shuffle (cost M true (lev zero)) (cost M false (lev zero)) (lev zero) M (seaEnergy M (λ i → lev (suc i)) x) (cost-shift M (lev zero))
create-shift M lev (skip t {i} {x} {y} p) =
  trans (+-assoc (cost M t (lev zero)) (seaEnergy M (λ j → lev (suc j)) y) M)
  (trans (cong (cost M t (lev zero) +_) (create-shift M (λ j → lev (suc j)) p))
         (sym (+-assoc (cost M t (lev zero)) (seaEnergy M (λ j → lev (suc j)) x) (lev (suc i)))))

-- Filling a mode at level ≥ 2M leaves energy ≥ M.
create-top : ∀ M (lev : Fin n → ℕ) {i x y} → Toggle true i x y →
  M + M ≤ lev i → M ≤ seaEnergy M lev y
create-top M lev {i} {x} {y} p top = +-cancelʳ-≤ M M (seaEnergy M lev y)
  (≤-trans top (≡.subst (lev i ≤_) (sym (create-shift M lev p)) (m≤n+m (lev i) (seaEnergy M lev x))))

-- Filling a mode at level 0 is impossible below energy M.
create-bottom : ∀ M (lev : Fin n → ℕ) {i x y} → Toggle true i x y →
  lev i ≡ 0 → seaEnergy M lev x < M → ⊥
create-bottom M lev {i} {x} {y} p z lt = <⇒≱ lt
  (≤-trans (m≤n+m M (seaEnergy M lev y))
    (≤-reflexive (trans (create-shift M lev p) (trans (cong (seaEnergy M lev x +_) z) (+-identityʳ _)))))
