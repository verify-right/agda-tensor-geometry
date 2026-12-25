{-# OPTIONS --safe --without-K #-}
open import Algebra.Bundles using (CommutativeRing)
module Arithmetic.FermionLetters {c ℓ} (R : CommutativeRing c ℓ) where

-- Letter operators on a ladder of levels.
--
-- Lean source: `Fermion.annihilateLetter`, `Fermion.createDifference`,
-- `Fermion.annihilateLetter_mul_ladderOperator`
-- (abc-lean/src/Lib/Combinatorics/Fermion.lean).  The Lean proof is a
-- classical hint only; the proofs below use the ring-level canonical
-- anticommutation relations `mixed` of `Arithmetic.FermionOperators`.
--
-- A state has K+1 levels and two letters; mode (k , x) sits at position
-- `combine k x : Fin ((suc K) * 2)`.  Operators act on functions
-- `State n → Carrier` as in `Arithmetic.FermionOperators`.
--   annihilate x f h = Σ_k act false (k , x) f h
--   create k y       = act true (k , y)
--   difference j y   = create (j+1) y − create j y
-- `anticommute`: create k y and annihilate x have anticommutator
-- δ(x,y), for every level k.

open CommutativeRing R hiding (zero)
open import Algebra.Properties.Ring ring using (-0#≈0#)
open import Algebra.Properties.AbelianGroup +-abelianGroup using (⁻¹-∙-comm)
open import Arithmetic.FermionBasis using (State)
open import Arithmetic.FermionOperators R
open import Arithmetic.FermionEnergy using (Toggle; create-here; delete-here; skip)
open import Data.Nat.Base as ℕ using (ℕ; suc)
open import Data.Fin.Base using (Fin; zero; suc; combine; inject₁)
open import Data.Fin.Properties using (_≟_; combine-injectiveˡ; combine-injectiveʳ)
open import Data.Bool.Base using (Bool; true; false)
open import Data.Vec.Base using (_∷_)
open import Data.Product.Base using (_,_)
open import Relation.Nullary using (yes; no)
open import Relation.Binary.PropositionalEquality as ≡ using (_≡_; _≢_)
open import Matrix.Base semiring using (I; sum-zero; delta-left)
open import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid using (∑-distrib-+)
open import Algebra.Properties.Semiring.Sum semiring using (sum; sum-cong-≋)
open import Relation.Binary.Reasoning.Setoid setoid

private variable n : ℕ

------------------------------------------------------------------------
-- Linearity of `act`

act-add : ∀ b (i : Fin n) (f g : State n → Carrier) x →
  act b i (λ y → f y + g y) x ≈ act b i f x + act b i g x
act-add true zero f g (false ∷ x) = refl
act-add true zero f g (true ∷ x) = sym (+-identityˡ 0#)
act-add false zero f g (false ∷ x) = sym (+-identityˡ 0#)
act-add false zero f g (true ∷ x) = refl
act-add b (suc i) f g (false ∷ x) = act-add b i (λ y → f (false ∷ y)) (λ y → g (false ∷ y)) x
act-add b (suc i) f g (true ∷ x) = trans
  (-‿cong (act-add b i (λ y → f (true ∷ y)) (λ y → g (true ∷ y)) x))
  (sym (⁻¹-∙-comm _ _))

act-sum : ∀ b (i : Fin n) m (F : Fin m → State n → Carrier) x →
  act b i (λ y → sum (λ k → F k y)) x ≈ sum (λ k → act b i (F k) x)
act-sum b i ℕ.zero F x = vanish b i x
act-sum b i (suc m) F x = trans
  (act-add b i (F zero) (λ y → sum (λ k → F (suc k) y)) x)
  (+-cong refl (act-sum b i m (λ k → F (suc k)) x))

-- act vanishes at x when f vanishes at every state reached from x.
act-zero : ∀ b (i : Fin n) (f : State n → Carrier) x →
  (∀ y → Toggle b i x y → f y ≈ 0#) → act b i f x ≈ 0#
act-zero true zero f (false ∷ x) h = h _ (create-here x)
act-zero true zero f (true ∷ x) h = refl
act-zero false zero f (true ∷ x) h = h _ (delete-here x)
act-zero false zero f (false ∷ x) h = refl
act-zero b (suc i) f (false ∷ x) h = act-zero b i _ x (λ y t → h _ (skip false t))
act-zero b (suc i) f (true ∷ x) h = trans
  (-‿cong (act-zero b i _ x (λ y t → h _ (skip true t)))) -0#≈0#

------------------------------------------------------------------------
-- Kronecker delta on Fin

I-diag : ∀ {m} (i : Fin m) → I i i ≈ 1#
I-diag zero = refl
I-diag (suc i) = I-diag i

I-off : ∀ {m} {i j : Fin m} → i ≢ j → I i j ≈ 0#
I-off {i = zero} {zero} ne with ne ≡.refl
... | ()
I-off {i = zero} {suc j} ne = refl
I-off {i = suc i} {zero} ne = refl
I-off {i = suc i} {suc j} ne = I-off (λ e → ne (≡.cong suc e))

-- Delta of two modes (k , y) and (m , x) is the product of the two deltas.
I-mode : ∀ {K} (k m : Fin (suc K)) (y x : Fin 2) →
  I (combine k y) (combine m x) ≈ I k m * I y x
I-mode k m y x with k ≟ m | y ≟ x
... | yes ≡.refl | yes ≡.refl = trans (I-diag (combine k y))
  (sym (trans (*-cong (I-diag k) (I-diag y)) (*-identityˡ 1#)))
... | yes ≡.refl | no ne = trans (I-off (λ e → ne (combine-injectiveʳ k y k x e)))
  (sym (trans (*-cong (I-diag k) (I-off ne)) (zeroʳ _)))
... | no ne | _ = trans (I-off (λ e → ne (combine-injectiveˡ k y m x e)))
  (sym (trans (*-cong (I-off ne) refl) (zeroˡ _)))

sum-I-mode : ∀ {K} (k : Fin (suc K)) (y x : Fin 2) (v : Carrier) →
  sum (λ (m : Fin (suc K)) → I (combine k y) (combine m x) * v) ≈ I y x * v
sum-I-mode {K} k y x v = begin
  sum (λ (m : Fin (suc K)) → I (combine k y) (combine m x) * v)
    ≈⟨ sum-cong-≋ {suc K} (λ m → trans (*-cong (I-mode k m y x) (refl {v})) (*-assoc (I k m) (I y x) v)) ⟩
  sum (λ (m : Fin (suc K)) → I k m * (I y x * v))
    ≈⟨ delta-left k (λ _ → I y x * v) ⟩
  I y x * v ∎

------------------------------------------------------------------------
-- Letter operators

module Letters (K : ℕ) where
  -- Number of modes with K+1 levels and two letters.
  N : ℕ
  N = suc K ℕ.* 2
  
  annihilate : Fin 2 → (State N → Carrier) → State N → Carrier
  annihilate x f h = sum (λ (k : Fin (suc K)) → act false (combine k x) f h)
  
  create : Fin (suc K) → Fin 2 → (State N → Carrier) → State N → Carrier
  create k y = act true (combine k y)
  
  difference : Fin K → Fin 2 → (State N → Carrier) → State N → Carrier
  difference j y f h = create (suc j) y f h + - create (inject₁ j) y f h

  -- Canonical anticommutation of a creation operator with a letter annihilator.
  anticommute : (k : Fin (suc K)) (y x : Fin 2) (f : State N → Carrier) (h : State N) →
    create k y (annihilate x f) h + annihilate x (create k y f) h ≈ I y x * f h
  anticommute k y x f h = begin
    create k y (annihilate x f) h + annihilate x (create k y f) h
      ≈⟨ +-cong (act-sum true (combine k y) (suc K) (λ (m : Fin (suc K)) z → act false (combine m x) f z) h) refl ⟩
    sum (λ (m : Fin (suc K)) → act true (combine k y) (act false (combine m x) f) h)
      + sum (λ (m : Fin (suc K)) → act false (combine m x) (create k y f) h)
      ≈⟨ sym (∑-distrib-+ {suc K} (λ (m : Fin (suc K)) → act true (combine k y) (act false (combine m x) f) h)
                            (λ (m : Fin (suc K)) → act false (combine m x) (create k y f) h)) ⟩
    sum (λ (m : Fin (suc K)) → act true (combine k y) (act false (combine m x) f) h
      + act false (combine m x) (act true (combine k y) f) h)
      ≈⟨ refl ⟩
    sum (λ (m : Fin (suc K)) → pair true false (combine k y) (combine m x) f h)
      ≈⟨ sum-cong-≋ {suc K} (λ (m : Fin (suc K)) → mixed (combine k y) (combine m x) f h) ⟩
    sum (λ (m : Fin (suc K)) → I (combine k y) (combine m x) * f h)
      ≈⟨ sum-I-mode k y x (f h) ⟩
    I y x * f h ∎
  