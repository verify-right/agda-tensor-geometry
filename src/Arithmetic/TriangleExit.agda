{-# OPTIONS --safe --without-K #-}
-- Leaving a simplex along a segment.
--
-- Let z have barycentric coordinates u₁..u_k ≥ 0 and x have coordinates
-- v₁..v_k (any signs). Along the segment from z to x the coordinates are
--
--   ρᵢ(s) = uᵢ + s (vᵢ − uᵢ),   0 ≤ s ≤ 1.
--
-- `exit`: either all vᵢ ≥ 0 (x is in the simplex), or some s ∈ [0,1] has
-- every ρᵢ(s) ≥ 0 and some ρᵢ(s) = 0, i.e. the point z + s (x − z) lies on
-- a facet. Proof by induction on the coordinate list: the new coordinate
-- either stays nonnegative at the current s, or is cut at s = u/(u − v),
-- which is not larger than the current s; between 0 and the current s
-- the earlier coordinates stay nonnegative because each is affine in s.
-- Used by the planar separation theorem. No division other than
-- u/(u − v) with u − v > 0.
module Arithmetic.TriangleExit where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.Any using (Any; here; there)
open import Data.Product.Base using (_×_; _,_; Σ; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _-_; _*_; -_; _≤_; _<_; 1/_; positive; nonNegative)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary.Decidable using (yes; no)

Coord : Set
Coord = ℚ × ℚ

-- Coordinate at parameter s.
ρ : ℚ → Coord → ℚ
ρ s (u , v) = u + s * (v - u)

private
  nn* : ∀ {a b} → 0ℚ ≤ a → 0ℚ ≤ b → 0ℚ ≤ a * b
  nn* {a} {b} ha hb = Q.nonNegative⁻¹ (a * b) {{Q.nonNeg*nonNeg⇒nonNeg a {{nonNegative ha}} b {{nonNegative hb}}}}

  nn+ : ∀ {a b} → 0ℚ ≤ a → 0ℚ ≤ b → 0ℚ ≤ a + b
  nn+ x y = Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityˡ 0ℚ))) (Q.+-mono-≤ x y)

  0≤sub : ∀ {a b} → b ≤ a → 0ℚ ≤ a - b
  0≤sub {a} {b} h = Q.≤-trans (Q.≤-reflexive (sym (Q.+-inverseʳ b))) (Q.+-monoˡ-≤ (- b) h)

  -- Between 0 and s′ a coordinate that starts and ends nonnegative is nonnegative.
  ρ-between : ∀ {u v s s′} → 0ℚ ≤ u → 0ℚ ≤ ρ s′ (u , v) → 0ℚ ≤ s → s ≤ s′ → 0ℚ ≤ ρ s (u , v)
  ρ-between {u} {v} {s} {s′} 0≤u 0≤ρ′ 0≤s s≤s′ with Q.≤-total u v
  ... | inj₁ u≤v = nn+ 0≤u (nn* 0≤s (0≤sub u≤v))
  ... | inj₂ v≤u = Q.≤-trans (nn+ 0≤ρ′ (nn* (0≤sub s≤s′) (0≤sub v≤u))) (Q.≤-reflexive (sym (ident u v s s′)))
    where
    ident : ∀ u v s s′ → u + s * (v - u) ≡ (u + s′ * (v - u)) + (s′ - s) * (u - v)
    ident = solve-∀

  -- the cut parameter u/(u − v) for u − v > 0
  cut-param : ∀ u v → 0ℚ ≤ u → 0ℚ < u - v →
    Σ ℚ λ s → 0ℚ ≤ s × s * (u - v) ≡ u
  cut-param u v 0≤u 0<w = s , nn* 0≤u 0≤r , eq
    where
    w = u - v
    nz = Q.pos⇒nonZero w {{positive 0<w}}
    r = (1/ w) {{nz}}
    0≤r : 0ℚ ≤ r
    0≤r = Q.nonNegative⁻¹ r {{Q.pos⇒nonNeg r {{Q.1/pos⇒pos w {{positive 0<w}}}}}}
    s = u * r
    eq : s * w ≡ u
    eq = trans (Q.*-assoc u r w) (trans (cong (u *_) (Q.*-inverseˡ w {{nz}})) (Q.*-identityʳ u))

  ρ-zero : ∀ {u v s} → s * (u - v) ≡ u → ρ s (u , v) ≡ 0ℚ
  ρ-zero {u} {v} {s} eq = trans (go u v s) (trans (cong (λ t → u - t) eq) (Q.+-inverseʳ u))
    where
    go : ∀ u v s → u + s * (v - u) ≡ u - s * (u - v)
    go = solve-∀

  ρ-convex : ∀ {u v s} → 0ℚ ≤ u → 0ℚ ≤ v → 0ℚ ≤ s → s ≤ 1ℚ → 0ℚ ≤ ρ s (u , v)
  ρ-convex {u} {v} {s} 0≤u 0≤v 0≤s s≤1 =
    Q.≤-trans (nn+ (nn* (0≤sub s≤1) 0≤u) (nn* 0≤s 0≤v)) (Q.≤-reflexive (sym (go u v s)))
    where
    go : ∀ u v s → u + s * (v - u) ≡ (1ℚ - s) * u + s * v
    go = solve-∀

  all-convex : ∀ L s → All (λ c → 0ℚ ≤ proj₁ c) L → All (λ c → 0ℚ ≤ proj₂ c) L → 0ℚ ≤ s → s ≤ 1ℚ →
    All (λ c → 0ℚ ≤ ρ s c) L
  all-convex [] s [] [] _ _ = []
  all-convex (c ∷ L) s (u ∷ us) (v ∷ vs) 0≤s s≤1 = ρ-convex {proj₁ c} {proj₂ c} {s} u v 0≤s s≤1 ∷ all-convex L s us vs 0≤s s≤1

  all-between : ∀ L {s s′} → All (λ c → 0ℚ ≤ proj₁ c) L → All (λ c → 0ℚ ≤ ρ s′ c) L → 0ℚ ≤ s → s ≤ s′ →
    All (λ c → 0ℚ ≤ ρ s c) L
  all-between [] [] [] _ _ = []
  all-between (c ∷ L) {s} {s′} (u ∷ us) (r ∷ rs) 0≤s s≤s′ = ρ-between {proj₁ c} {proj₂ c} {s} {s′} u r 0≤s s≤s′ ∷ all-between L us rs 0≤s s≤s′

  pos-gap : ∀ {u v} → 0ℚ ≤ u → v < 0ℚ → 0ℚ < u - v
  pos-gap {u} {v} 0≤u v<0 = subst (_< u - v) (Q.+-identityˡ 0ℚ) (Q.+-mono-≤-< 0≤u (Q.neg-antimono-< v<0))

  -- a negative coordinate at s′ ≥ 0 forces u − v > 0
  neg-gap : ∀ {u v s′} → 0ℚ ≤ u → 0ℚ ≤ s′ → ρ s′ (u , v) < 0ℚ → 0ℚ < u - v
  neg-gap {u} {v} {s′} 0≤u 0≤s′ ρ<0 with Q.<-cmp v u
  ... | tri> _ _ u<v = ⊥-elim (Q.≤⇒≯ (nn+ 0≤u (nn* 0≤s′ (0≤sub (Q.<⇒≤ u<v)))) ρ<0)
  ... | tri≈ _ v≡u _ = ⊥-elim (Q.≤⇒≯ (Q.≤-trans 0≤u (Q.≤-reflexive (sym (flat u v s′ v≡u)))) ρ<0)
    where
    flat : ∀ u v s′ → v ≡ u → u + s′ * (v - u) ≡ u
    flat u .u s′ refl = trans (cong (u +_) (trans (cong (s′ *_) (Q.+-inverseʳ u)) (Q.*-zeroʳ s′))) (Q.+-identityʳ u)
  ... | tri< v<u _ _ = subst (_< u - v) (Q.+-inverseʳ v) (Q.+-monoˡ-< (- v) v<u)

-- Either x is in the simplex or the segment from z to x meets a facet.
exit : ∀ L → All (λ c → 0ℚ ≤ proj₁ c) L →
  All (λ c → 0ℚ ≤ proj₂ c) L ⊎
  Σ ℚ λ s → 0ℚ ≤ s × s ≤ 1ℚ × All (λ c → 0ℚ ≤ ρ s c) L × Any (λ c → ρ s c ≡ 0ℚ) L
exit [] [] = inj₁ []
exit ((u , v) ∷ L) (0≤u ∷ 0≤us) with exit L 0≤us
... | inj₁ vs with 0ℚ Q.≤? v
...   | yes 0≤v = inj₁ (0≤v ∷ vs)
...   | no ¬0≤v with cut-param u v 0≤u (pos-gap 0≤u (Q.≰⇒> ¬0≤v))
...     | s , 0≤s , eq = inj₂ (s , 0≤s , s≤1 , Q.≤-reflexive (sym (ρ-zero {u} {v} {s} eq)) ∷ all-convex L s 0≤us vs 0≤s s≤1 , here (ρ-zero {u} {v} {s} eq))
  where
  v<0 = Q.≰⇒> ¬0≤v
  w>0 = pos-gap 0≤u v<0
  u≤w : u ≤ u - v
  u≤w = Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityʳ u))) (Q.+-monoʳ-≤ u (Q.<⇒≤ (Q.neg-antimono-< v<0)))
  s≤1 : s ≤ 1ℚ
  s≤1 = Q.*-cancelʳ-≤-pos (u - v) {{positive w>0}}
          (Q.≤-trans (Q.≤-reflexive eq) (Q.≤-trans u≤w (Q.≤-reflexive (sym (Q.*-identityˡ (u - v))))))
exit ((u , v) ∷ L) (0≤u ∷ 0≤us) | inj₂ (s′ , 0≤s′ , s′≤1 , allρ , any) with 0ℚ Q.≤? ρ s′ (u , v)
... | yes 0≤ρ = inj₂ (s′ , 0≤s′ , s′≤1 , 0≤ρ ∷ allρ , there any)
... | no ¬0≤ρ with cut-param u v 0≤u (neg-gap 0≤u 0≤s′ (Q.≰⇒> ¬0≤ρ))
...   | s , 0≤s , eq = inj₂ (s , 0≤s , Q.≤-trans s≤s′ s′≤1 , Q.≤-reflexive (sym (ρ-zero {u} {v} {s} eq)) ∷ all-between L 0≤us allρ 0≤s s≤s′ , here (ρ-zero {u} {v} {s} eq))
  where
  w>0 = neg-gap 0≤u 0≤s′ (Q.≰⇒> ¬0≤ρ)
  ρ<0 = Q.≰⇒> ¬0≤ρ
  s≤s′ : s ≤ s′
  s≤s′ = Q.*-cancelʳ-≤-pos (u - v) {{positive w>0}}
           (Q.≤-trans (Q.≤-reflexive eq) (Q.≤-trans (Q.≤-reflexive (ident u v s′))
             (Q.≤-trans (Q.+-monoˡ-≤ (s′ * (u - v)) (Q.<⇒≤ ρ<0)) (Q.≤-reflexive (Q.+-identityˡ _)))))
    where
    ident : ∀ u v s′ → u ≡ (u + s′ * (v - u)) + s′ * (u - v)
    ident = solve-∀
