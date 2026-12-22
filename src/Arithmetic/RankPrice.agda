{-# OPTIONS --safe --without-K #-}
-- The group-by-site flattening-rank price over ℚ, with values in the positive naturals.
--
--   price y T = ι r_a ∙ ι r_a′ ∙ ι r_b ∙ ι r_b′,   r_s = rk (T_{G_s | rest}),   G_s = legs placed at s,
--
-- where ι r = r − 1 stands for the positive integer r (`Arithmetic.ProductCarrier`), ∙ is the product of
-- positive integers, and the centre site O contributes no factor.  A leg set G_s = ∅ or T = 0 gives
-- the rank 1 resp. 0 and the factor ι 1 = ι 0 = 0, the unit of ∙, so the zero case needs no separate clause.
-- T. Eto, *The Integers We Thought We Knew*, v1, Definition 3.2 (a preflat), Theorem 3.4 (mean-width law),
-- https://hexagonmath.org/pdf/2612.04265v1#page=9 ; flattening ranks are preflats (Strassen, *The asymptotic
-- spectrum of tensors*, 1988, §2).
module Arithmetic.RankPrice where

open import Data.Nat.Base using (ℕ; zero; suc; _≤_; _*_)
open import Data.Nat.Properties using (≤-reflexive; ≤-trans)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.Fin.Base using (Fin; zero; suc; cast)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Arithmetic.ProductCarrier using (_∙_; ι; ι-mono; ∙-mono)
open import Arithmetic.TensorFlattening using (QS; Sel; Flat; rk; rk-cert; retarget)
open import Arithmetic.TensorFlatteningMono using (rank-act)
open import Arithmetic.RationalRank using (unique)
open import Arithmetic.RationalRankMono using (rank-cong)
open import Arithmetic.SquareStarOrder QS using (Site)
open Site
open import Arithmetic.RankPricePlacement
open import Tensor.Finite QS using (Tensor; _≈ᵗ_; Maps; act)
open import Tensor.Restriction QS using (Restricts; restricts)

-- Four rank factors.
P : ℕ → ℕ → ℕ → ℕ → ℕ
P r₁ r₂ r₃ r₄ = ι r₁ ∙ (ι r₂ ∙ (ι r₃ ∙ ι r₄))

P-mono : ∀ {r₁ r₂ r₃ r₄ s₁ s₂ s₃ s₄} → r₁ ≤ s₁ → r₂ ≤ s₂ → r₃ ≤ s₃ → r₄ ≤ s₄ → P r₁ r₂ r₃ r₄ ≤ P s₁ s₂ s₃ s₄
P-mono p₁ p₂ p₃ p₄ = ∙-mono (ι-mono p₁) (∙-mono (ι-mono p₂) (∙-mono (ι-mono p₃) (ι-mono p₄)))

price : ∀ {ds} → (Fin (length ds) → Site) → Tensor ds → ℕ
price {ds} y T = P (rk (selS ds a y) T) (rk (selS ds a′ y) T) (rk (selS ds b y) T) (rk (selS ds b′ y) T)

------------------------------------------------------------------------
-- respect: equal tensors, equal prices

rk-cong : ∀ {ds} (bs : Sel ds) {S T : Tensor ds} → S ≈ᵗ T → rk bs S ≡ rk bs T
rk-cong bs {S} {T} e = unique (rank-cong (λ i j → e _) (rk-cert bs S)) (rk-cert bs T)

P-cong : ∀ {r₁ r₂ r₃ r₄ s₁ s₂ s₃ s₄} → r₁ ≡ s₁ → r₂ ≡ s₂ → r₃ ≡ s₃ → r₄ ≡ s₄ → P r₁ r₂ r₃ r₄ ≡ P s₁ s₂ s₃ s₄
P-cong refl refl refl refl = refl

price-cong : ∀ {ds} (y : Fin (length ds) → Site) {S T : Tensor ds} → S ≈ᵗ T → price y S ≡ price y T
price-cong y e = P-cong (rk-cong _ e) (rk-cong _ e) (rk-cong _ e) (rk-cong _ e)

------------------------------------------------------------------------
-- kept: restriction does not increase the price (Eto Def 3.2 (mono))

private
  site-kept : ∀ {es ds} (As : Maps es ds) (S : Tensor ds) s
    (y : Fin (length ds) → Site) (y₂ : Fin (length es) → Site) →
    (∀ k → y₂ k ≡ y (cast (lenM As) k)) →
    rk (selS es s y₂) (act As S) ≤ rk (selS ds s y) S
  site-kept As S s y y₂ h = subst (λ c → rk c (act As S) ≤ rk (selS _ s y) S)
    (sym (selM As s y y₂ h)) (rank-act As (selS _ s y) S)

-- The site ranks of the image are at most those of the source, at any two placements related by the lengths.
kept : ∀ {ds es} {S : Tensor ds} {T : Tensor es} (r : Restricts S T) (y : Fin (length ds) → Site)
  (y₂ : Fin (length es) → Site) → (∀ k → y₂ k ≡ y (cast (lenM (Restricts.maps r)) k)) →
  price y₂ T ≤ price y S
kept {ds} {es} {S} {T} (restricts As w) y y₂ h = ≤-trans (≤-reflexive (price-cong y₂ (λ i → sym (w i))))
  (P-mono (site-kept As S a y y₂ h) (site-kept As S a′ y y₂ h) (site-kept As S b y y₂ h) (site-kept As S b′ y y₂ h))
