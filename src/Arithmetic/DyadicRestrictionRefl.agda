{-# OPTIONS --safe --without-K #-}
-- Reflexivity of the dyadic comparison ⪯M (Definition 5.1), for tensors of every shape.
--
-- X ⪯M X: take one copy (m = 1) of Xⁿ, Pₙ = Xⁿ, Gₙ = Lₙ = 0. The restriction from `copies 1 T` to T is the
-- projection onto the first summand, `hcat I Zm : Matrix d (d + 0)` on each leg; its entries have height 0.
-- The budget function is B = 0. No hypothesis such as `TwoPoints` is needed.
module Arithmetic.DyadicRestrictionRefl where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; _^_) renaming (_+_ to _+ₙ_; _*_ to _×ₙ_)
import Data.Nat.Properties as NP
open import Data.List.Base using (List; []; _∷_; map)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Integer.Base using (ℤ)
open import Data.Fin.Base using (Fin; _↑ˡ_; splitAt)
import Data.Fin.Properties as FP
import Data.Sum.Base
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; 1ℚ)
import Data.Rational.Properties as QP
open import Algebra.Bundles using (CommutativeSemiring)
open import Relation.Binary.PropositionalEquality as ≡ using (_≡_; refl; subst; cong; cong₂; sym; trans)
open import Arithmetic.HeightBoundedRestrictionEntry
open import Arithmetic.IntegerRational using (ι)
open import Arithmetic.HeightBoundedRestriction
open import Arithmetic.DyadicRestriction
import Matrix.Base (CommutativeSemiring.semiring CS) as MB
open import Tensor.Finite CS
open import Tensor.Restriction CS using (restricts)
open import Tensor.Legwise using (Zip; end; leg; module Ops)
open Ops CS using (direct; power; left; right)
open MB using (·-identityˡ)
open import Matrix.BlockCat (CommutativeSemiring.semiring CS) using (hcat; hcat-↑ˡ)
open import Matrix.DirectSum QP.+-*-commutativeRing using (Zm)
open import Freyd.Cokernel (CommutativeSemiring.semiring CS) using (sum-split)

private variable
  ds : Shape

-- Projection onto the first summand of a one-fold copy.
projMaps : ∀ ds → Maps ds (map (1 ×ₙ_) ds)
projMaps []       = []
projMaps (d ∷ ds) = hcat (I {d}) (Zm {d} {0}) ∷ projMaps ds

HtMaps-proj : ∀ ds → HtMaps 0 (projMaps ds)
HtMaps-proj []       = []
HtMaps-proj (d ∷ ds) = HtMat-hcat HtMat-I HtMat-Zm ∷ HtMaps-proj ds

-- The left injection of the first summand, restricted to d + 0 coordinates.
head : ∀ {e d es ds} → Maps (e ∷ es) (d ∷ ds) → Matrix e d
head (A ∷ _) = A

leftLeg : ∀ d → Matrix (d +ₙ 0) d
leftLeg d = head (left (leg {d = d} {e = 0} end))

leftLeg-↑ˡ : ∀ d (j k : Fin d) → leftLeg d (j ↑ˡ 0) k ≡ I j k
leftLeg-↑ˡ d j k rewrite FP.splitAt-↑ˡ d j 0 = refl

-- Projection after injection is the identity, leg by leg.
proj-left : ∀ d → (hcat (I {d}) (Zm {d} {0}) · leftLeg d) ≋ I {d}
proj-left d i k = trans (sum-split d 0 _) (trans (cong₂ (ℚ._+_) first refl) (QP.+-identityʳ _))
  where
  entry : ∀ j → hcat (I {d}) (Zm {d} {0}) i (j ↑ˡ 0) ℚ.* leftLeg d (j ↑ˡ 0) k ≡ I i j ℚ.* I j k
  entry j = trans (cong (ℚ._* leftLeg d (j ↑ˡ 0) k) (hcat-↑ˡ I (Zm {d} {0}) i j))
                  (cong (I i j ℚ.*_) (leftLeg-↑ˡ d j k))
  first : sum {d} (λ j → hcat (I {d}) (Zm {d} {0}) i (j ↑ˡ 0) ℚ.* leftLeg d (j ↑ˡ 0) k) ≡ I i k
  first = trans (sum-cong-≋ {d} entry) (·-identityˡ (I {d}) i k)

projMaps-left : ∀ ds → (projMaps ds ⊙ left (zipSuc ds 0)) ≋ᵐ idMaps ds
projMaps-left []       = []
projMaps-left (d ∷ ds) = proj-left d ∷ projMaps-left ds

-- Acting on the zero tensor gives zero.
act-zero : ∀ {es ds} (As : Maps es ds) → act As (λ _ → 0ℚ) ≈ᵗ (λ _ → 0ℚ)
act-zero [] _ = refl
act-zero (_∷_ {d = d} A As) (j , js) =
  trans (sum-cong-≋ {d} (λ i → trans (cong (A j i ℚ.*_) (act-zero As js)) (QP.*-zeroʳ (A j i)))) (sum-zero d)

-- One copy is the first summand.
copies-1 : ∀ (T : Tensor ds) → copies 1 T ≈ᵗ act (left (zipSuc ds 0)) T
copies-1 {ds} T x = trans (cong (act (left (zipSuc ds 0)) T x ℚ.+_) (act-zero (right (zipSuc ds 0)) x))
                          (QP.+-identityʳ _)
  where _ = x

-- The summand projection restricts one copy of T to T, with maps of height 0.
HtRestricts-copy₁ : ∀ (T : Tensor ds) → HtRestricts 0 (copies 1 T) T
HtRestricts-copy₁ {ds} T = restricts (projMaps ds) w , HtMaps-proj ds
  where
  w : act (projMaps ds) (copies 1 T) ≈ᵗ T
  w x = trans (act-cong {As = projMaps ds} ≋ᵐ-refl (copies-1 T) x)
        (trans (sym (act-comp (projMaps ds) (left (zipSuc ds 0)) T x))
        (trans (act-cong {As = projMaps ds ⊙ left (zipSuc ds 0)} (projMaps-left ds) (λ _ → refl) x) (act-id ds T x)))

-- Zero lies in both error classes.
Div2-zero : ∀ k → Div2 k 0ℚ
Div2-zero k = Data.Integer.Base.+ 0 , sym (QP.*-zeroʳ (P k))

Small-zero : ∀ k → Small k 0ℚ
Small-zero k = QP.≤-trans (QP.≤-reflexive (QP.*-zeroʳ (P k))) (ℚ.*≤* (Data.Integer.Base.+≤+ ℕ.z≤n))

-- Reflexivity: one copy, no error, height budget 0.
Approx-refl : ∀ h k c n (X : Tensor ds) → Approx h k c n X X
Approx-refl h k c n X = record
  { m = 1
  ; m-bound = subst (_≤ 2 ^ n) (sym (NP.^-zeroˡ (suc k))) (NP.m^n>0 2 n)
  ; Pₙ = power X n ; Gₙ = λ _ → 0ℚ ; Lₙ = λ _ → 0ℚ
  ; restr = HtRestricts-mono ℕ.z≤n (HtRestricts-copy₁ (power X n))
  ; high = λ _ → Div2-zero (c ×ₙ n)
  ; low = λ _ → Small-zero (c ×ₙ n)
  ; split = λ i → sym (trans (cong (power X n i ℚ.+_) (QP.+-identityʳ 0ℚ)) (QP.+-identityʳ _))
  }

-- X ⪯M X for every tensor X of every shape (no TwoPoints hypothesis).
⪯M-refl : ∀ (X : Tensor ds) → X ⪯M X
⪯M-refl X = (λ _ _ _ → 0) , (λ _ _ → 0 , λ n → ℕ.z≤n) , λ k c → 0 , λ n _ → Approx-refl 0 k (suc c) n X
