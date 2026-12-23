{-# OPTIONS --safe --without-K #-}
-- A square lies in the convex hull of its four corners.
--
-- Eto, The Integers We Thought We Knew, Lemma A.6(d):
-- https://hexagonmath.org/pdf/2612.04265v1#page=44
--

-- Theorem `box-in-hull`: every point of c + [−ρ,ρ]² is a convex combination
-- of the corners (two mixes along x, one along y).
module Arithmetic.FarPointBox where

open import Arithmetic.ConvexCalculus using (module Calc)
open import Arithmetic.OrderedDomain using (OrderedDomain; module Lemmas)
open import Arithmetic.ProjectionChain using (Vec)
open import Arithmetic.RationalOrderedDomain using (ℚ-domain)
open import Arithmetic.WalkTelescope using (QPlane)
open import Arithmetic.Zonogon using (∈L)
open import Data.List.Base using (List)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Product.Base using (_,_; _×_; ∃; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; 1/_; ≢-nonZero; _+_; _-_; _*_; -_; _≤_; _<_)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
open Calc QPlane using (Conv; gen; conv-mix)

private
  nn* : ∀ {a b} → 0ℚ ≤ a → 0ℚ ≤ b → 0ℚ ≤ a * b
  nn* = OrderedDomain.mul⁺ ℚ-domain

------------------------------------------------------------------------
-- The square lies in the hull of its corners

private
  module QL = Lemmas ℚ-domain

  -- x between lo and hi is a convex combination s lo + t hi.
  mix1 : ∀ lo hi x k → 0ℚ < hi - lo → k * (hi - lo) ≡ 1ℚ → lo ≤ x → x ≤ hi →
    ∃ λ s → ∃ λ t → 0ℚ ≤ s × 0ℚ ≤ t × s + t ≡ 1ℚ × s * lo + t * hi ≡ x
  mix1 lo hi x k 0<d kd lo≤x x≤hi =
    (hi - x) * k , (x - lo) * k
    , nn* (QL.sub-nonneg x≤hi) 0≤k , nn* (QL.sub-nonneg lo≤x) 0≤k
    , trans (sum-lem hi lo x k) kd
    , trans (comb-lem lo hi x k) (trans (cong (x *_) kd) (Q.*-identityʳ x))
    where
    0≤k : 0ℚ ≤ k
    0≤k = QL.*-cancelˡ-≤-pos {0ℚ} {k} (hi - lo) (Q.<⇒≤ 0<d , Q.<⇒≢ 0<d)
      (Q.≤-trans (Q.≤-reflexive (Q.*-zeroʳ (hi - lo))) (Q.≤-trans (Q.nonNegative⁻¹ 1ℚ) (Q.≤-reflexive (sym (trans (Q.*-comm (hi - lo) k) kd)))))
    sum-lem : ∀ hi lo x k → (hi - x) * k + (x - lo) * k ≡ k * (hi - lo)
    sum-lem = solve-∀
    comb-lem : ∀ lo hi x k → (hi - x) * k * lo + (x - lo) * k * hi ≡ x * (k * (hi - lo))
    comb-lem = solve-∀

  same : ∀ s t q → s + t ≡ 1ℚ → s * q + t * q ≡ q
  same s t q st = trans (lem s t q) (trans (cong (_* q) st) (Q.*-identityˡ q))
    where lem : ∀ s t q → s * q + t * q ≡ (s + t) * q
          lem = solve-∀

module BoxHull (W : List Vec) (cx cy ρ : ℚ) (0<ρ : 0ℚ < ρ)
  (SW∈ : (cx - ρ , cy - ρ) ∈ W) (SE∈ : (cx + ρ , cy - ρ) ∈ W)
  (NW∈ : (cx - ρ , cy + ρ) ∈ W) (NE∈ : (cx + ρ , cy + ρ) ∈ W) where
  private
    2ρ≢0 : ρ + ρ ≢ 0ℚ
    2ρ≢0 e = Q.<-irrefl (sym e) 0<2ρ
      where 0<2ρ = Q.<-≤-trans 0<ρ (Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityʳ ρ))) (Q.+-monoʳ-≤ ρ (Q.<⇒≤ 0<ρ)))
    instance _ = ≢-nonZero 2ρ≢0
    k : ℚ
    k = 1/ (ρ + ρ)
    kd : k * (ρ + ρ) ≡ 1ℚ
    kd = Q.*-inverseˡ (ρ + ρ)
    0<2ρ : 0ℚ < ρ + ρ
    0<2ρ = Q.<-≤-trans 0<ρ (Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityʳ ρ))) (Q.+-monoʳ-≤ ρ (Q.<⇒≤ 0<ρ)))
    d-eq : ∀ c → (c + ρ) - (c - ρ) ≡ ρ + ρ
    d-eq c = lem c ρ
      where lem : ∀ c ρ → (c + ρ) - (c - ρ) ≡ ρ + ρ
            lem = solve-∀
    kd′ : ∀ c → k * ((c + ρ) - (c - ρ)) ≡ 1ℚ
    kd′ c = trans (cong (k *_) (d-eq c)) kd
    0<d : ∀ c → 0ℚ < (c + ρ) - (c - ρ)
    0<d c = subst (0ℚ <_) (sym (d-eq c)) 0<2ρ

  -- A convex combination of two points of the hull, with the combination given.
  mixC : ∀ {p q : Vec} s r → 0ℚ ≤ s → 0ℚ ≤ r → s + r ≡ 1ℚ → Conv (∈L W) p → Conv (∈L W) q →
    ∀ {z} → (s * proj₁ p + r * proj₁ q , s * proj₂ p + r * proj₂ q) ≡ z → Conv (∈L W) z
  mixC s r ns nr sr cp cq {z} eq = subst (Conv (∈L W)) eq (conv-mix s r ns nr sr cp cq)

  finish : ∀ x y s r s′ r′ → 0ℚ ≤ s → 0ℚ ≤ r → s + r ≡ 1ℚ → 0ℚ ≤ s′ → 0ℚ ≤ r′ → s′ + r′ ≡ 1ℚ →
    s * (cx - ρ) + r * (cx + ρ) ≡ x → s′ * (cy - ρ) + r′ * (cy + ρ) ≡ y → Conv (∈L W) (x , y)
  finish x y s r s′ r′ ns nr sr ns′ nr′ sr′ comb comb′ =
    mixC s′ r′ ns′ nr′ sr′ bottom top (cong₂ _,_ (same s′ r′ x sr′) comb′)
    where
    bottom : Conv (∈L W) (x , cy - ρ)
    bottom = mixC {cx - ρ , cy - ρ} {cx + ρ , cy - ρ} s r ns nr sr (gen SW∈) (gen SE∈)
      (cong₂ _,_ comb (same s r (cy - ρ) sr))
    top : Conv (∈L W) (x , cy + ρ)
    top = mixC {cx - ρ , cy + ρ} {cx + ρ , cy + ρ} s r ns nr sr (gen NW∈) (gen NE∈)
      (cong₂ _,_ comb (same s r (cy + ρ) sr))

  -- Every point of the square c + [−ρ,ρ]² lies in the hull of the corners.
  box-in-hull : ∀ x y → cx - ρ ≤ x → x ≤ cx + ρ → cy - ρ ≤ y → y ≤ cy + ρ →
    Conv (∈L W) (x , y)
  box-in-hull x y lx ux ly uy = go (mix1 (cx - ρ) (cx + ρ) x k (0<d cx) (kd′ cx) lx ux)
                                    (mix1 (cy - ρ) (cy + ρ) y k (0<d cy) (kd′ cy) ly uy)
    where
    go : (∃ λ s → ∃ λ r → 0ℚ ≤ s × 0ℚ ≤ r × s + r ≡ 1ℚ × s * (cx - ρ) + r * (cx + ρ) ≡ x) →
         (∃ λ s → ∃ λ r → 0ℚ ≤ s × 0ℚ ≤ r × s + r ≡ 1ℚ × s * (cy - ρ) + r * (cy + ρ) ≡ y) → Conv (∈L W) (x , y)
    go (s , r , ns , nr , sr , comb) (s′ , r′ , ns′ , nr′ , sr′ , comb′) =
      finish x y s r s′ r′ ns nr sr ns′ nr′ sr′ comb comb′
