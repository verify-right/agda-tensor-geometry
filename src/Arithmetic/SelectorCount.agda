{-# OPTIONS --safe --without-K #-}
-- Counting consistent selector assignments (followup §1.1, step 2).  With n+1 vertices and a branch set Fin a, an assignment
-- s : Vec (Fin a) (suc n) is accepted when it is constant, which is what edge-consistency means on a connected graph
-- (`Arithmetic.ConnectedSelector.recover`).  For any weight F, the sum over accepted assignments equals the sum over branches:
--     Σ_{s} [s constant] · F s  =  Σ_{x : Fin a} F (replicate x).
-- This is the finite-sum reindexing along the bijection  s ↦ s ref,  x ↦ replicate x.
open import Algebra.Bundles using (CommutativeSemiring)
module Arithmetic.SelectorCount {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R using (Carrier; _≈_; _*_; _+_; 0#; 1#; refl; sym; trans; setoid; semiring; *-identityˡ; zeroˡ; zeroʳ; +-identityʳ; +-identityˡ; +-cong; *-cong)
open import Matrix.Base semiring using (sum; sum-cong-≋)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base as Fin using (Fin)
import Data.Fin.Properties as FP
open import Data.Vec.Base using (Vec; []; _∷_; replicate)
open import Relation.Nullary using (Dec; yes; no)
open import Data.Empty using (⊥-elim)
open import Algebra.WordSum using (IsWordSum; module Laws)
import Relation.Binary.PropositionalEquality as ≡

-- Sum over all assignments.
svec : ∀ {a} n → (Vec (Fin a) n → Carrier) → Carrier
svec zero F = F []
svec {a} (suc n) F = sum {a} (λ x → svec n (λ t → F (x ∷ t)))

sum-zeros : ∀ {k} (g : Fin k → Carrier) → (∀ i → g i ≈ 0#) → sum g ≈ 0#
sum-zeros {zero} g z = refl
sum-zeros {suc k} g z = trans (+-cong (z Fin.zero) (sum-zeros (λ i → g (Fin.suc i)) (λ i → z (Fin.suc i)))) (+-identityʳ 0#)

-- The laws of `svec`, from `Algebra.WordSum`; the letter sum is `sum`.
svec-isWordSum : ∀ {a} → IsWordSum setoid [] _∷_ (λ _ → sum {a}) (svec {a})
svec-isWordSum = record { at-nil = λ _ → refl ; at-cons = λ _ _ → refl }

module Svec {a} = Laws setoid (svec-isWordSum {a}) (λ _ → sum-cong-≋ {a})

svec-cong : ∀ {a} n {F G : Vec (Fin a) n → Carrier} → (∀ t → F t ≈ G t) → svec n F ≈ svec n G
svec-cong = Svec.cong

sum-single : ∀ {n} (f : Fin n → Carrier) q → (∀ q′ → q′ ≡.≢ q → f q′ ≈ 0#) → sum f ≈ f q
sum-single {suc n} f Fin.zero off = trans (+-cong refl (sum-zeros (λ i → f (Fin.suc i)) (λ i → off (Fin.suc i) (λ ())))) (+-identityʳ _)
sum-single {suc n} f (Fin.suc q) off = trans (+-cong (off Fin.zero (λ ())) (sum-single (λ i → f (Fin.suc i)) q (λ q′ ne → off (Fin.suc q′) (λ eq → ne (FP.suc-injective eq)))))
  (+-identityˡ _)

svec-zero : ∀ {a} n → svec {a} n (λ _ → 0#) ≈ 0#
svec-zero {a} n = Svec.closed (_≈ 0#) trans (λ _ → sum-zeros {a} _) n (λ _ → refl)

-- [y = x].
eq? : ∀ {a} → Fin a → Fin a → Carrier
eq? y x with y FP.≟ x
... | yes _ = 1#
... | no _ = 0#

-- Indicator that t is constant at x.
cst : ∀ {a} n → Fin a → Vec (Fin a) n → Carrier
cst zero x [] = 1#
cst (suc n) x (y ∷ t) = eq? y x * cst n x t

-- Only the constant assignment survives.
single : ∀ {a} n (x : Fin a) (H : Vec (Fin a) n → Carrier) → svec n (λ t → cst n x t * H t) ≈ H (replicate n x)
single zero x H = *-identityˡ _
single {a} (suc n) x H = trans (sum-single {a} _ x off) (trans (svec-cong n (λ t → step t)) (single n x (λ t → H (x ∷ t))))
  where
  off : ∀ y → y ≡.≢ x → svec n (λ t → (eq? y x * cst n x t) * H (y ∷ t)) ≈ 0#
  off y ne = trans (svec-cong n (λ t → trans (*-cong (eq-off y ne t) refl) (zeroˡ _))) (svec-zero n)
    where eq-off : ∀ y → y ≡.≢ x → ∀ t → eq? y x * cst n x t ≈ 0#
          eq-off y ne t with y FP.≟ x
          ... | yes e = ⊥-elim (ne e)
          ... | no _ = zeroˡ _
  step : ∀ t → (eq? x x * cst n x t) * H (x ∷ t) ≈ cst n x t * H (x ∷ t)
  step t with x FP.≟ x
  ... | yes _ = *-cong (*-identityˡ _) refl
  ... | no ne = ⊥-elim (ne ≡.refl)

-- Accepted assignments: constant ones.
accepted : ∀ {a} n → Vec (Fin a) (suc n) → Carrier
accepted n (x ∷ t) = cst n x t

count : ∀ {a} n (F : Vec (Fin a) (suc n) → Carrier) → svec (suc n) (λ s → accepted n s * F s) ≈ sum {a} (λ x → F (x ∷ replicate n x))
count {a} n F = sum-cong-≋ {a} (λ x → single n x (λ t → F (x ∷ t)))
