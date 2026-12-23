{-# OPTIONS --safe --without-K #-}
-- A closed half-plane containing a finite point list contains its hull.
--
-- Theorem `hull-halfplane`. If dot n a ≤ k for every a ∈ A, then
-- dot n x ≤ k for every x ∈ conv A (`InHull`).
-- Proof. For a weighted combination, dot n (Σ wᵢ pᵢ) = Σ wᵢ dot n pᵢ ≤ (Σ wᵢ) k = k.
--
-- Corollary `hull-left`: if orient p q a ≥ 0 for every a ∈ A, the same holds
-- on conv A, because orient p q r is an affine function of r.
module Arithmetic.HullHalfPlane where

open import Arithmetic.ConvexSplit using (Point; add; scale)
open import Arithmetic.EuclidLength using (dot)
open import Arithmetic.Orientation using (orient)
open import Arithmetic.PlanarHull
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _-_; _*_; -_; _≤_; nonNegative)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)

private
  dot-comb : ∀ n w p c → dot n (add (scale w p) c) ≡ w * dot n p + dot n c
  dot-comb (n₁ , n₂) w (p₁ , p₂) (c₁ , c₂) = go n₁ n₂ w p₁ p₂ c₁ c₂
    where
    go : ∀ n₁ n₂ w p₁ p₂ c₁ c₂ →
      n₁ * (w * p₁ + c₁) + n₂ * (w * p₂ + c₂) ≡ w * (n₁ * p₁ + n₂ * p₂) + (n₁ * c₁ + n₂ * c₂)
    go = solve-∀

  dot-zero : ∀ n → dot n (0ℚ , 0ℚ) ≡ 0ℚ
  dot-zero (n₁ , n₂) = go n₁ n₂
    where
    go : ∀ a b → a * 0ℚ + b * 0ℚ ≡ 0ℚ
    go = solve-∀

  go-hull : ∀ {A} n k → (∀ {a} → a ∈ A → dot n a ≤ k) → ∀ ws → All (Admissible A) ws →
    dot n (comb ws) ≤ mass ws * k
  go-hull n k h [] [] = Q.≤-reflexive (trans (dot-zero n) (sym (Q.*-zeroˡ k)))
  go-hull n k h ((w , p) ∷ ws) ((0≤w , p∈A) ∷ al) =
    subst (_≤ (w + mass ws) * k) (sym (dot-comb n w p (comb ws)))
      (subst (w * dot n p + dot n (comb ws) ≤_) (sym (Q.*-distribʳ-+ k w (mass ws)))
        (Q.+-mono-≤ (Q.*-monoˡ-≤-nonNeg w {{nonNegative 0≤w}} (h p∈A)) (go-hull n k h ws al)))

hull-halfplane : ∀ {A x} n k → (∀ {a} → a ∈ A → dot n a ≤ k) → InHull A x → dot n x ≤ k
hull-halfplane {A} {x} n k h (ws , al , m1 , c) =
  subst₂′ (go-hull n k h ws al)
  where
  subst₂′ : dot n (comb ws) ≤ mass ws * k → dot n x ≤ k
  subst₂′ r = subst (λ y → dot n y ≤ k) c (subst (dot n (comb ws) ≤_) (trans (cong (_* k) m1) (Q.*-identityˡ k)) r)

-- Normal and offset of the supporting line through p and q:
-- orient p q r = edgeK p q − dot (edgeN p q) r.
edgeN : Point → Point → Point
edgeN (p₁ , p₂) (q₁ , q₂) = (q₂ - p₂) , - (q₁ - p₁)

edgeK : Point → Point → ℚ
edgeK (p₁ , p₂) (q₁ , q₂) = (q₂ - p₂) * p₁ - (q₁ - p₁) * p₂

orient-affine : ∀ p q r → orient p q r ≡ edgeK p q - dot (edgeN p q) r
orient-affine (p₁ , p₂) (q₁ , q₂) (r₁ , r₂) = go p₁ p₂ q₁ q₂ r₁ r₂
  where
  go : ∀ p₁ p₂ q₁ q₂ r₁ r₂ → (q₁ - p₁) * (r₂ - p₂) - (q₂ - p₂) * (r₁ - p₁) ≡
    ((q₂ - p₂) * p₁ - (q₁ - p₁) * p₂) - ((q₂ - p₂) * r₁ + (- (q₁ - p₁)) * r₂)
  go = solve-∀

-- Corollary: a left half-plane of an edge containing A contains conv A.
hull-left : ∀ {A x} p q → (∀ {a} → a ∈ A → 0ℚ ≤ orient p q a) → InHull A x → 0ℚ ≤ orient p q x
hull-left p q h hx = subst (0ℚ ≤_) (sym (orient-affine p q _)) (le-sub (hull-halfplane (edgeN p q) (edgeK p q) (λ a∈A → ge-sub (subst (0ℚ ≤_) (orient-affine p q _) (h a∈A))) hx))
  where
  le-sub : ∀ {d k} → d ≤ k → 0ℚ ≤ k - d
  le-sub {d} d≤k = Q.≤-trans (Q.≤-reflexive (sym (Q.+-inverseʳ d))) (Q.+-monoˡ-≤ (- d) d≤k)
  ge-sub : ∀ {d k} → 0ℚ ≤ k - d → d ≤ k
  ge-sub {d} {k} 0≤e = Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityʳ d))) (Q.≤-trans (Q.+-monoʳ-≤ d 0≤e) (Q.≤-reflexive (cancel d k)))
    where
    cancel : ∀ d k → d + (k - d) ≡ k
    cancel = solve-∀
