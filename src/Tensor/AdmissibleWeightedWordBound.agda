{-# OPTIONS --safe --without-K #-}
-- Per-letter weights in the word expansion bound.
--
-- `Tensor.AdmissibleWordExpansionBound.F-Σw` charges every word the same constant c and
-- loses the factor (k+1)ⁿ.  If instead letter i carries a weight wt i and
--   F (f w) ≤ c · ∏_{letters i of w} wt i      (`wprod`),
-- then F (Σw n f) ≤ c · (Σᵢ wt i)ⁿ  (`F-Σw-weighted`): the number of words is replaced by the
-- n-th power of the total weight.  With wt ≡ 1 this is `F-Σw`.
-- The proof is the induction of `F-Σw`, using the identity Σᵢ m·g i = m·Σᵢ g i (`sumW-scale`).
open import Tensor.AdmissibleFunctional using (AdmissibleFunctional)
module Tensor.AdmissibleWeightedWordBound (A : AdmissibleFunctional) where

open AdmissibleFunctional A
open import Tensor.AdmissibleRightBilinear A using (RightBilinear; sumFin; Σw)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _^_; _≤_)
open import Data.Nat.Properties
  using (≤-trans; ≤-reflexive; +-mono-≤; *-assoc; *-comm; *-distribˡ-+; *-identityʳ; *-identityˡ)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)

-- Total weight Σᵢ g i over Fin (suc k).
sumW : ∀ k → (Fin (suc k) → ℕ) → ℕ
sumW zero g = g zero
sumW (suc k) g = g zero + sumW k (λ i → g (suc i))

sumW-cong : ∀ k {g h : Fin (suc k) → ℕ} → (∀ i → g i ≡ h i) → sumW k g ≡ sumW k h
sumW-cong zero p = p zero
sumW-cong (suc k) p = cong₂ _+_ (p zero) (sumW-cong k (λ i → p (suc i)))

sumW-mono : ∀ k {g h : Fin (suc k) → ℕ} → (∀ i → g i ≤ h i) → sumW k g ≤ sumW k h
sumW-mono zero p = p zero
sumW-mono (suc k) p = +-mono-≤ (p zero) (sumW-mono k (λ i → p (suc i)))

sumW-scale : ∀ k m (g : Fin (suc k) → ℕ) → sumW k (λ i → m * g i) ≡ m * sumW k g
sumW-scale zero m g = refl
sumW-scale (suc k) m g =
  trans (cong (m * g zero +_) (sumW-scale k m (λ i → g (suc i)))) (sym (*-distribˡ-+ m (g zero) (sumW k (λ i → g (suc i)))))

-- Product of the weights of the letters of a word.
wprod : ∀ {k n} → (Fin (suc k) → ℕ) → Vec (Fin (suc k)) n → ℕ
wprod wt [] = 1
wprod wt (i ∷ w) = wt i * wprod wt w

module _ (R : RightBilinear) where

  -- Summand i bounded by c i  ⟹  F of the sum bounded by Σ c i.
  F-sumFin-weighted : ∀ {d} k (f : Fin (suc k) → Pow d) (c : Fin (suc k) → ℕ) →
    (∀ i → F (f i) ≤ c i) → F (sumFin R k f) ≤ sumW k c
  F-sumFin-weighted zero f c h = h zero
  F-sumFin-weighted (suc k) f c h = ≤-trans (add (f zero) (sumFin R k (λ i → f (suc i))))
    (+-mono-≤ (h zero) (F-sumFin-weighted k (λ i → f (suc i)) (λ i → c (suc i)) (λ i → h (suc i))))

  F-Σw-weighted : ∀ {k d} n (wt : Fin (suc k) → ℕ) (f : Vec (Fin (suc k)) n → Pow d) (c : ℕ) →
    (∀ w → F (f w) ≤ c * wprod wt w) → F (Σw R n f) ≤ c * sumW k wt ^ n
  F-Σw-weighted zero wt f c h = ≤-trans (h []) (≤-reflexive refl)
  F-Σw-weighted {k} (suc n) wt f c h =
    ≤-trans (F-sumFin-weighted k (λ i → Σw R n (λ w → f (i ∷ w))) (λ i → c * wt i * sumW k wt ^ n)
               (λ i → ≤-trans (F-Σw-weighted n wt (λ w → f (i ∷ w)) (c * wt i)
                                 (λ w → ≤-trans (h (i ∷ w)) (≤-reflexive (sym (*-assoc c (wt i) (wprod wt w))))))
                              (≤-reflexive refl)))
            (≤-reflexive (trans (sumW-cong k (λ i → swap c (wt i) (sumW k wt ^ n)))
                                (trans (sumW-scale k (c * sumW k wt ^ n) wt) (final c (sumW k wt) (sumW k wt ^ n)))))
    where
    swap : ∀ a b d → a * b * d ≡ a * d * b
    swap a b d = trans (*-assoc a b d) (trans (cong (a *_) (*-comm b d)) (sym (*-assoc a d b)))
    final : ∀ a b d → a * d * b ≡ a * (b * d)
    final a b d = trans (*-assoc a d b) (cong (a *_) (*-comm d b))
