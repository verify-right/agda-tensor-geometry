{-# OPTIONS --safe --without-K #-}
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base as ℕ using (ℕ)
module Arithmetic.FermionTelescope {c ℓ} (R : CommutativeRing c ℓ) (M : ℕ) where

-- Telescoping identity for the letter operators on a ladder of 2M+1 levels.
--
-- Lean source: `Fermion.sum_annihilateLetter_mul_createDifference`
-- (abc-lean/src/Lib/Combinatorics/Fermion.lean).  The Lean proof is a
-- classical hint only.  Operators act on functions of states as in
-- `Arithmetic.FermionLetters`; Lean's matrix entry (A * D) g h is the value
-- at h of D applied to A applied to the indicator of g.
--
-- Proved here (single ladder, any commutative ring):
--   Σ_{j < 2M} difference j y (annihilate x f) h ≈ δ(y,x) · f h
-- for every state h of energy < M and every f vanishing on states of
-- energy ≥ M.  The sum telescopes to create(2M) − create(0); the top term
-- is killed by f, the bottom term by the energy of h.

open CommutativeRing R hiding (zero)
open import Arithmetic.FermionBasis using (State)
open import Arithmetic.FermionOperators R
open import Arithmetic.FermionEnergy using (Toggle)
open import Arithmetic.FermionLetters R
open import Arithmetic.FermionSeaEnergy
open Letters (2 ℕ.* M)
open import Data.Nat.Base using (_<_; _≤_; suc)
import Data.Nat.Properties as ℕP
open import Level using (_⊔_)
open import Data.Bool.Base using (true; false)
open import Data.Bool.Properties using () renaming (_≟_ to _≟ᵇ_)
open import Data.Vec.Properties using (≡-dec)
open import Relation.Nullary using (yes; no)
open import Data.Fin.Base using (Fin; zero; suc; combine; inject₁; fromℕ; toℕ; remQuot)
open import Data.Fin.Properties using (remQuot-combine; toℕ-fromℕ)
open import Data.Product.Base using (proj₁)
open import Data.Empty using (⊥-elim)
open import Algebra.Properties.Ring ring using (-0#≈0#; -‿involutive)
open import Algebra.Properties.AbelianGroup +-abelianGroup using ()
open import Matrix.Base semiring using (I; sum-zero)
open import Algebra.Properties.Semiring.Sum semiring using (sum; sum-cong-≋)
open import Relation.Binary.PropositionalEquality as ≡ using (_≡_)
open import Relation.Binary.Reasoning.Setoid setoid

-- Level of a mode position: mode (k , y) sits at `combine k y`.
lev : Fin N → ℕ
lev i = toℕ (proj₁ (remQuot {suc (2 ℕ.* M)} 2 i))

lev-combine : ∀ (k : Fin (suc (2 ℕ.* M))) y → lev (combine k y) ≡ toℕ k
lev-combine k y = ≡.cong (λ p → toℕ (proj₁ p)) (remQuot-combine {suc (2 ℕ.* M)} {2} k y)

energy : State N → ℕ
energy = seaEnergy M lev

------------------------------------------------------------------------
-- Scalar telescoping

tele : ∀ K (G : Fin (suc K) → Carrier) →
  sum (λ (j : Fin K) → G (suc j) + - G (inject₁ j)) ≈ G (fromℕ K) + - G zero
tele ℕ.zero G = sym (-‿inverseʳ (G zero))
tele (ℕ.suc K) G = begin
  (G (suc zero) + - G zero) + sum (λ (j : Fin K) → G (suc (suc j)) + - G (suc (inject₁ j)))
    ≈⟨ +-cong refl (tele K (λ k → G (suc k))) ⟩
  (G (suc zero) + - G zero) + (G (suc (fromℕ K)) + - G (suc zero))
    ≈⟨ lemma _ _ _ ⟩
  G (suc (fromℕ K)) + - G zero ∎
  where
  lemma : ∀ a b c → (a + - b) + (c + - a) ≈ c + - b
  lemma a b c = begin
    (a + - b) + (c + - a)   ≈⟨ +-cong (+-comm a (- b)) (+-comm c (- a)) ⟩
    (- b + a) + (- a + c)   ≈⟨ +-assoc (- b) a (- a + c) ⟩
    - b + (a + (- a + c))   ≈⟨ +-cong refl (sym (+-assoc a (- a) c)) ⟩
    - b + ((a + - a) + c)   ≈⟨ +-cong refl (+-cong (-‿inverseʳ a) refl) ⟩
    - b + (0# + c)          ≈⟨ +-cong refl (+-identityˡ c) ⟩
    - b + c                 ≈⟨ +-comm (- b) c ⟩
    c + - b ∎

------------------------------------------------------------------------
-- Boundary terms

-- A function supported on energy < M.
Supported : (State N → Carrier) → Set ℓ
Supported f = ∀ g → M ≤ energy g → f g ≈ 0#

top : Fin (suc (2 ℕ.* M))
top = fromℕ (2 ℕ.* M)

top-level : ∀ y → M ℕ.+ M ≤ lev (combine top y)
top-level y = ℕP.≤-reflexive
  (≡.trans (≡.cong (M ℕ.+_) (≡.sym (ℕP.+-identityʳ M)))
           (≡.sym (≡.trans (lev-combine top y) (toℕ-fromℕ (2 ℕ.* M)))))

-- Creating at the top level, then anything, vanishes on functions supported below M.
annihilate-top : ∀ x y (f : State N → Carrier) → Supported f → ∀ h →
  annihilate x (create top y f) h ≈ 0#
annihilate-top x y f supp h = trans
  (sum-cong-≋ {suc (2 ℕ.* M)} (λ (m : Fin (suc (2 ℕ.* M))) →
    act-zero false (combine m x) (create top y f) h
      (λ z _ → act-zero true (combine top y) f z
        (λ w t → supp w (create-top M lev t (top-level y))))))
  (sum-zero (suc (2 ℕ.* M)))

create-bottom-zero : ∀ y (G : State N → Carrier) h → energy h < M → create zero y G h ≈ 0#
create-bottom-zero y G h hlow = act-zero true (combine {suc (2 ℕ.* M)} {2} zero y) G h
  (λ w t → ⊥-elim (create-bottom M lev t (lev-combine zero y) hlow))

------------------------------------------------------------------------
-- Telescoping identity

telescope : ∀ (x y : Fin 2) (f : State N → Carrier) (h : State N) →
  energy h < M → Supported f →
  sum (λ (j : Fin (2 ℕ.* M)) → difference j y (annihilate x f) h) ≈ I y x * f h
telescope x y f h hlow supp = begin
  sum (λ (j : Fin (2 ℕ.* M)) → difference j y (annihilate x f) h)
    ≈⟨ tele (2 ℕ.* M) (λ k → create k y (annihilate x f) h) ⟩
  create top y (annihilate x f) h + - create zero y (annihilate x f) h
    ≈⟨ +-cong top-term (-‿cong (create-bottom-zero y (annihilate x f) h hlow)) ⟩
  I y x * f h + - 0#
    ≈⟨ +-cong refl -0#≈0# ⟩
  I y x * f h + 0#
    ≈⟨ +-identityʳ _ ⟩
  I y x * f h ∎
  where
  top-term : create top y (annihilate x f) h ≈ I y x * f h
  top-term = trans
    (sym (trans (+-cong (refl {create top y (annihilate x f) h}) (annihilate-top x y f supp h))
                (+-identityʳ _)))
    (anticommute top y x f h)

-- Lean's matrix-entry form: f is the indicator of a state g of energy < M.
indicator : State N → State N → Carrier
indicator g g′ with ≡-dec _≟ᵇ_ g′ g
... | yes _ = 1#
... | no _ = 0#

telescope-entry : ∀ (x y : Fin 2) (g h : State N) →
  energy g < M → energy h < M →
  sum (λ (j : Fin (2 ℕ.* M)) → difference j y (annihilate x (indicator g)) h)
    ≈ I y x * indicator g h
telescope-entry x y g h glow hlow = telescope x y (indicator g) h hlow supp
  where
  supp : Supported (indicator g)
  supp g′ big with ≡-dec _≟ᵇ_ g′ g
  ... | yes ≡.refl = ⊥-elim (ℕP.<⇒≱ glow big)
  ... | no _ = refl
