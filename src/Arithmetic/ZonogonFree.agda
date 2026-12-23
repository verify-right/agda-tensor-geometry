{-# OPTIONS --safe --without-K #-}
-- The free direction of K + (−K) = Σ[0, eᵢ].
--
-- Let K = conv V be the hull of the vertices of a closed polygon walk with
-- edges e₁, …, e_m.  Every x − y with x, y ∈ K is a point of the zonotope
-- Σ[0, eᵢ].  Proof: the hull of V + (−V) contains x + (−y)
-- (Arithmetic.ConvexMinkowski.conv-sum⁺, with reflection by
-- conv-scale), each vertex difference is a subset sum
-- (Arithmetic.WalkTelescope.telescope), and conv(subset sums) = Σ[0, eᵢ]
-- (conv→zono).
module Arithmetic.ZonogonFree where

open import Arithmetic.ConvexCalculus
open import Arithmetic.ConvexMinkowski
open import Arithmetic.ProjectionChain using (Vec; vertices; vecSum)
open import Arithmetic.WalkTelescope
open import Arithmetic.ConvexClipTransport using (QModule)
open import Data.List.Base using (List)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; -_; _+_)
import Data.Rational.Properties as Q
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; trans; sym; subst)

open QModule QPlane
open Calc QPlane
open Mink QPlane

private
  neg1 : ℚ
  neg1 = - 1ℚ

  -- q ⊕ (−1)⊙q = 0
  neg-inv : ∀ q → q ⊕ neg1 ⊙ q ≡ 𝟎
  neg-inv q = trans (cong (_⊕ neg1 ⊙ q) (sym (⊙-one q)))
    (trans (sym (⊙-distribʳ 1ℚ neg1 q)) (trans (cong (_⊙ q) (Q.+-inverseʳ 1ℚ)) (⊙-zero q)))

  diff : ∀ q s → (q ⊕ s) ⊕ neg1 ⊙ q ≡ s
  diff q s = trans (cong (_⊕ neg1 ⊙ q) (⊕-comm q s))
    (trans (⊕-assoc s q (neg1 ⊙ q)) (trans (cong (s ⊕_) (neg-inv q)) (⊕-identityʳ s)))

-- Theorem (free inclusion of R26).
zonogon-free : ∀ p es → vecSum es ≡ 𝟎 → ∀ {x y} →
  Conv (_∈ vertices p es) x → Conv (_∈ vertices p es) y → Zono es (x ⊕ neg1 ⊙ y)
zonogon-free p es closed cx cy = conv→zono es (conv-mono incl (conv-sum⁺ cx (conv-scale neg1 cy)))
  where
  incl : ∀ {z} → Sum (_∈ vertices p es) (Image (neg1 ⊙_) (_∈ vertices p es)) z → z ∈ subsetSums es
  incl (a , b , ma , (q′ , mq′ , refl) , refl) with telescope p es closed ma mq′
  ... | s , s∈ , eq = subst (_∈ subsetSums es) (sym (trans (cong (_⊕ neg1 ⊙ q′) eq) (diff q′ s))) s∈
