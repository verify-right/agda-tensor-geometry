{-# OPTIONS --safe --without-K #-}
-- Transitivity of the dyadic comparison ⪯M (`Arithmetic.DyadicRestriction`): building blocks.
module Arithmetic.DyadicRestrictionTransitive where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; _^_) renaming (_+_ to _+ₙ_; _*_ to _×ₙ_)
import Data.Nat.Properties as NP
open import Data.Integer.Base as ℤ using (ℤ)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; 1ℚ)
import Data.Rational.Properties as QP
open import Relation.Binary.PropositionalEquality as ≡ using (_≡_; refl; sym; trans; cong; cong₂; subst; subst₂)
open import Arithmetic.HeightBoundedRestrictionEntry
open import Arithmetic.IntegerRational using (ι; +-homo)
open import Arithmetic.HeightBoundedRestriction
open import Arithmetic.DyadicRestriction using (copies; zipSuc; Div2; Small)
open import Arithmetic.DyadicRestrictionTrans using (act-+; Div2-weaken)
open import Algebra.Bundles using (CommutativeRing)
open import Tensor.Finite CS
open import Tensor.Legwise using (module Ops)
open Ops CS using (direct; left; right)
import Algebra.Solver.CommutativeMonoid (CommutativeRing.+-commutativeMonoid QP.+-*-commutativeRing) as AddS
--utativeRing.+-commutativeMonoid QP.+-*-commutativeRing) as AddS
open import Arithmetic.DyadicRestrictionSmallCopies using (ι-mono; mulMono; 0≤P; P-pos; cancelPos)

------------------------------------------------------------------------
-- Additivity of copies

copies-+ : ∀ {ds} m (S T : Tensor ds) → copies m (λ i → S i ℚ.+ T i) ≈ᵗ (λ x → copies m S x ℚ.+ copies m T x)
copies-+ zero    S T x = sym (QP.+-identityˡ 0ℚ)
copies-+ {ds} (suc m) S T x =
  trans (cong₂ ℚ._+_ (act-+ (left (zipSuc ds m)) S T x)
          (trans (act-cong {As = right (zipSuc ds m)} ≋ᵐ-refl (copies-+ m S T) x)
                 (act-+ (right (zipSuc ds m)) (copies m S) (copies m T) x)))
        (AddS.solve 4 (λ a b c d → ((a AddS.⊕ b) AddS.⊕ (c AddS.⊕ d)) , ((a AddS.⊕ c) AddS.⊕ (b AddS.⊕ d)))
           refl (act (left (zipSuc ds m)) S x) (act (left (zipSuc ds m)) T x)
                (act (right (zipSuc ds m)) (copies m S) x) (act (right (zipSuc ds m)) (copies m T) x))

------------------------------------------------------------------------
-- Weakening of the error classes

Div2-mono : ∀ {a b y} → a ≤ b → Div2 b y → Div2 a y
Div2-mono {a} {b} le d = Div2-weaken {a} {b ℕ.∸ a} (subst (λ t → Div2 t _) (sym (NP.m+[n∸m]≡n le)) d)

P-mono : ∀ {a b} → a ≤ b → P a ℚ.≤ P b
P-mono {a} {b} le = subst₂ ℚ._≤_ (ι-P a) (ι-P b) (ι-mono (NP.^-monoʳ-≤ 2 le))

Small-mono : ∀ {a b y} → a ≤ b → Small b y → Small a y
Small-mono le s = QP.≤-trans (mulMonoʳ′ (QP.0≤∣p∣ _) (P-mono le)) s
  where mulMonoʳ′ : ∀ {r p q} → 0ℚ ℚ.≤ r → p ℚ.≤ q → p ℚ.* r ℚ.≤ q ℚ.* r
        mulMonoʳ′ {r} 0≤r le′ = QP.*-monoʳ-≤-nonNeg r {{ℚ.nonNegative 0≤r}} le′

-- The sum of two entries that are 2^-(k+1)-small is 2^-k-small.
Small-+ : ∀ {k a b} → Small (suc k) a → Small (suc k) b → Small k (a ℚ.+ b)
Small-+ {k} {a} {b} sa sb = cancelPos (P-pos 1)
  (QP.≤-trans (mulMono (0≤P 1) (mulMono (0≤P k) (QP.∣p+q∣≤∣p∣+∣q∣ a b)))
  (QP.≤-trans (QP.≤-reflexive (trans (cong (P 1 ℚ.*_) (QP.*-distribˡ-+ (P k) ℚ.∣ a ∣ ℚ.∣ b ∣))
                                      (QP.*-distribˡ-+ (P 1) _ _)))
  (QP.≤-trans (QP.+-mono-≤ (QP.≤-trans (QP.≤-reflexive (shift a)) sa) (QP.≤-trans (QP.≤-reflexive (shift b)) sb))
  (QP.≤-reflexive (trans (sym (+-homo (ℤ.+ 1) (ℤ.+ 1))) (trans (ι-P 1) (sym (QP.*-identityʳ (P 1)))))))))
  where
  shift : ∀ q → P 1 ℚ.* (P k ℚ.* ℚ.∣ q ∣) ≡ P (suc k) ℚ.* ℚ.∣ q ∣
  shift q = trans (sym (QP.*-assoc (P 1) (P k) ℚ.∣ q ∣)) (cong (ℚ._* ℚ.∣ q ∣) (sym (P-+ 1 k)))
