{-# OPTIONS --safe --without-K #-}
-- The L × L multiplication matrix of a polynomial: T_L[p] as a square matrix, and the pivot reduction.
--
-- For p over a field K let Tp L p (a, b) = tm p a b = coeff_{a−b} p for b ≤ a < L, the matrix of multiplication by p on
-- K[t]/(t^L) in the monomial basis. It is the 1 × 1 case of `Algebra.JetToeplitz.T`, indexed by Fin L rather than Fin (1·L).
--   * `Tp-mul`:        Tp L (p·q) ≋ Tp L p · Tp L q;
--   * `Tp-cong`:       Tp L p depends only on p modulo t^L;
--   * `Tp-pivot-equivalent`: for d ≠ 0 of t-adic valuation σ, Tp L d is equivalent over K to Tp L (t^σ)
--     (the units modulo t^L are invertible matrices, `Algebra.JetUnit`).
-- Reference: S. Lang, Algebra, rev. 3rd ed., Ch. VII §1 (a power series with nonzero constant term is a unit mod t^L).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Relation.Binary.Definitions using (DecidableEquality)
module Algebra.JetBlock {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (_≟_ : DecidableEquality A)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (1≢0 : 𝟙 ≢ 𝟘)
  where

open import Algebra.Bundles using (CommutativeRing)
import Algebra.Polynomial.Base isField as PB
open PB using (Poly; polyRing; Ring)
import Polynomial.ListRing Ring as LR
open import Polynomial.ListTruncated Ring using (_≈[_]_; lift; trans′; sym′)
open import Polynomial.SeriesMatrix Ring using (tm; tm-one-diag; tm-one-off; product)
open import Polynomial.FinSum Ring using (sum≈sumN)
open import Matrix.SeriesExpansion Ring using (tm-cong)
import Algebra.JetToeplitz isField as J
open import Algebra.JetUnit isField _≟_ inverse 1≢0 using (unit-mod; pivot-decomposition)
open import Algebra.SpecializationProfile isField _≟_ inverse 1≢0 using (T)
open import Algebra.UniformizerValuation polyRing using (valuation; πpow)
open J using (_≋[_]_; ≡⇒≈; *-same)
import Matrix.Base (CommutativeRing.semiring Ring) as MK
import Matrix.IdentityBlocks (CommutativeRing.semiring Ring) as IK
import Matrix.Equivalence Ring as EK
open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Fin.Base using (Fin; toℕ)
open import Data.Fin.Properties using (toℕ<n; toℕ-injective) renaming (_≟_ to _≟ꟳ_)
open import Data.List.Base using ([])
open import Data.Product.Base using (_,_)
open import Relation.Nullary using (¬_; yes; no; Dec)
open import Relation.Binary.PropositionalEquality as P using (refl)
open CommutativeRing Ring using (_*_; sym; trans)

private
  variable L : ℕ

Tp : ∀ L → Poly → MK.Matrix L L
Tp L p a b = tm p (toℕ a) (toℕ b)

Tp-cong : ∀ L {p q} → p ≈[ L ] q → Tp L p MK.≋ Tp L q
Tp-cong L e a b = tm-cong L _ _ (toℕ a) (toℕ b) (toℕ<n a) e

Tp-mul : ∀ L p q → Tp L (p PB.*ₚ q) MK.≋ (Tp L p MK.· Tp L q)
Tp-mul L p q a b = P.trans (P.cong (λ z → tm z (toℕ a) (toℕ b)) (*-same p q))
  (P.sym (P.trans (sum≈sumN L (λ k → tm p (toℕ a) k * tm q k (toℕ b))) (product L p q (toℕ a) (toℕ b) (toℕ<n a))))

-- Tp L p = I when p = 1 modulo t^L.
Tp-one : ∀ L p → p ≈[ L ] LR.const 𝟙 → Tp L p MK.≋ MK.I {L}
Tp-one L p e a b = P.trans (tm-cong L p (LR.const 𝟙) (toℕ a) (toℕ b) (toℕ<n a) e) (go (a ≟ꟳ b))
  where
  go : Dec (a ≡ b) → tm (LR.const 𝟙) (toℕ a) (toℕ b) ≡ MK.I a b
  go (yes refl) = P.trans (tm-one-diag (toℕ a)) (P.sym (IK.I-same a))
  go (no na) = P.trans (tm-one-off (toℕ a) (toℕ b) (λ q → na (toℕ-injective q))) (P.sym (IK.I-off a b na))

Tp-inverse : ∀ L p q → (p LR.*ₚ q) ≈[ L ] LR.const 𝟙 → (Tp L p MK.· Tp L q) MK.≋ MK.I {L}
Tp-inverse L p q e = MK.≋-trans (MK.≋-sym (Tp-mul L p q)) (Tp-one L (p PB.*ₚ q) (trans′ (lift (≡⇒≈ (*-same p q))) e))

Tp-invertible : ∀ L u v → (u LR.*ₚ v) ≈[ L ] LR.const 𝟙 → EK.Invertible (Tp L u)
Tp-invertible L u v e = record
  { inverse = Tp L v
  ; left = Tp-inverse L v u (trans′ (lift (LR.*-comm v u)) e)
  ; right = Tp-inverse L u v e
  }

-- Tp L (P·u) ~ Tp L P when u is a unit modulo t^L.
Tp-unit-equivalent : ∀ L P u v → (u LR.*ₚ v) ≈[ L ] LR.const 𝟙 → EK.Equivalent (Tp L (P PB.*ₚ u)) (Tp L P)
Tp-unit-equivalent L P u v e = record
  { left-factor = MK.I
  ; right-factor = Tp L v
  ; left-invertible = EK.invertible-I
  ; right-invertible = Tp-invertible L v u (trans′ (lift (LR.*-comm v u)) e)
  ; certificate = MK.≋-trans (MK.·-cong (MK.·-identityˡ (Tp L (P PB.*ₚ u))) (MK.≋-refl {A = Tp L v}))
      (MK.≋-trans (MK.·-cong (Tp-mul L P u) (MK.≋-refl {A = Tp L v}))
      (MK.≋-trans (MK.·-assoc (Tp L P) (Tp L u) (Tp L v))
      (MK.≋-trans (MK.·-cong (MK.≋-refl {A = Tp L P}) (Tp-inverse L u v e))
        (MK.·-identityʳ (Tp L P)))))
  }

-- The multiplication matrix of a pivot d is equivalent to that of t^σ.
Tp-pivot-equivalent : ∀ L d (nz : ¬ (d PB.≈ₚ [])) → EK.Equivalent (Tp L d) (Tp L (πpow T (valuation T d nz)))
Tp-pivot-equivalent L d nz with pivot-decomposition d nz
... | u , eq , h0 with unit-mod L u h0
... | v , uv = EK.eq-trans (EK.equivalent-≋ EK.refl-equivalent (Tp-cong L (lift (J.≈⇒≈ eq)))) (Tp-unit-equivalent L (πpow T (valuation T d nz)) u v uv)
