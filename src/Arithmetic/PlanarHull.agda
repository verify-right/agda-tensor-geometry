{-# OPTIONS --safe --without-K #-}
-- Convex hulls of finite point lists in the rational plane, as weighted
-- combinations, and convexity of segments.
--
--   InHull A x : x = Σ wᵢ pᵢ with wᵢ ≥ 0, Σ wᵢ = 1 and every pᵢ ∈ A.
--
-- The weights are a list of pairs, so an explicit witness is a
-- finite sum; there is no recursion over a matching. Basic facts:
-- points and segments between members of A lie in the hull
-- (`hull-point`, `hull-seg`), three-point barycentric combinations
-- (`hull-tri`), the empty list has empty hull (`hull-empty`), and a
-- segment is convex (`seg-sub`: a subsegment of [p,q] stays in [p,q]).
-- Arithmetic.CutGeometry.Hull is the inductive binary-mix hull of the same
-- sets; both describe conv A.
module Arithmetic.PlanarHull where

open import Arithmetic.ConvexSplit using (Point; add; scale; diff)
open import Arithmetic.Segment using (Seg)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Product.Base using (_×_; _,_; Σ; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _-_; _*_; -_; _≤_; _<_; nonNegative)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)

Weighted : Set
Weighted = ℚ × Point

mass : List Weighted → ℚ
mass [] = 0ℚ
mass ((w , _) ∷ ws) = w + mass ws

comb : List Weighted → Point
comb [] = 0ℚ , 0ℚ
comb ((w , p) ∷ ws) = add (scale w p) (comb ws)

Admissible : List Point → Weighted → Set
Admissible A (w , p) = 0ℚ ≤ w × p ∈ A

InHull : List Point → Point → Set
InHull A x = Σ (List Weighted) λ ws → All (Admissible A) ws × mass ws ≡ 1ℚ × comb ws ≡ x

private
  nn* : ∀ {a b} → 0ℚ ≤ a → 0ℚ ≤ b → 0ℚ ≤ a * b
  nn* {a} {b} ha hb = Q.nonNegative⁻¹ (a * b) {{Q.nonNeg*nonNeg⇒nonNeg a {{nonNegative ha}} b {{nonNegative hb}}}}

  nn+ : ∀ {a b} → 0ℚ ≤ a → 0ℚ ≤ b → 0ℚ ≤ a + b
  nn+ x y = Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityˡ 0ℚ))) (Q.+-mono-≤ x y)

  0≤1 : 0ℚ ≤ 1ℚ
  0≤1 = Q.nonNegative⁻¹ 1ℚ

  -- 0 ≤ 1 − s for s ≤ 1
  0≤1-s : ∀ {s} → s ≤ 1ℚ → 0ℚ ≤ 1ℚ - s
  0≤1-s {s} s≤1 = Q.≤-trans (Q.≤-reflexive (sym (Q.+-inverseʳ s))) (Q.+-monoˡ-≤ (- s) s≤1)

  mul-le : ∀ {r t} → 0ℚ ≤ r → t ≤ 1ℚ → r * t ≤ r
  mul-le {r} {t} 0≤r t≤1 = Q.≤-trans (Q.*-monoˡ-≤-nonNeg r {{nonNegative 0≤r}} t≤1) (Q.≤-reflexive (Q.*-identityʳ r))

hull-empty : ∀ {x} → InHull [] x → ⊥
hull-empty (ws , all , m1 , _) = go ws all m1
  where
  go : ∀ ws → All (Admissible []) ws → mass ws ≡ 1ℚ → ⊥
  go [] [] m = Q.<-irrefl m (Q.positive⁻¹ 1ℚ)
  go (_ ∷ _) ((_ , ()) ∷ _) _

hull-point : ∀ {A p} → p ∈ A → InHull A p
hull-point {p = p₁ , p₂} p∈A =
  ((1ℚ , (p₁ , p₂)) ∷ []) , (0≤1 , p∈A) ∷ [] ,
  Q.+-identityʳ 1ℚ ,
  cong₂ _,_ (trans (Q.+-identityʳ _) (Q.*-identityˡ p₁)) (trans (Q.+-identityʳ _) (Q.*-identityˡ p₂))

-- A point on a segment between two members of A is in the hull.
hull-seg : ∀ {A p q r} → p ∈ A → q ∈ A → Seg p q r → InHull A r
hull-seg {p = p₁ , p₂} {q = q₁ , q₂} p∈A q∈A (t , 0≤t , t≤1 , refl) =
  (((1ℚ - t) , (p₁ , p₂)) ∷ (t , (q₁ , q₂)) ∷ []) ,
  (0≤1-s t≤1 , p∈A) ∷ (0≤t , q∈A) ∷ [] ,
  m1 t ,
  cong₂ _,_ (c₁ p₁ q₁ t) (c₁ p₂ q₂ t)
  where
  m1 : ∀ t → (1ℚ - t) + (t + 0ℚ) ≡ 1ℚ
  m1 = solve-∀
  c₁ : ∀ p q t → (1ℚ - t) * p + (t * q + 0ℚ) ≡ p + t * (q - p)
  c₁ = solve-∀

-- Barycentric combination of three members of A.
hull-tri : ∀ {A a b c α β γ} → a ∈ A → b ∈ A → c ∈ A → 0ℚ ≤ α → 0ℚ ≤ β → 0ℚ ≤ γ →
  α + (β + γ) ≡ 1ℚ → InHull A (add (scale α a) (add (scale β b) (scale γ c)))
hull-tri {a = a₁ , a₂} {b = b₁ , b₂} {c = c₁ , c₂} {α} {β} {γ} a∈A b∈A c∈A 0≤α 0≤β 0≤γ s1 =
  ((α , (a₁ , a₂)) ∷ (β , (b₁ , b₂)) ∷ (γ , (c₁ , c₂)) ∷ []) ,
  (0≤α , a∈A) ∷ (0≤β , b∈A) ∷ (0≤γ , c∈A) ∷ [] ,
  trans (cong (λ t → α + (β + t)) (Q.+-identityʳ γ)) s1 ,
  cong₂ _,_ (cmb α β γ a₁ b₁ c₁) (cmb α β γ a₂ b₂ c₂)
  where
  cmb : ∀ α β γ a b c → α * a + (β * b + (γ * c + 0ℚ)) ≡ α * a + (β * b + γ * c)
  cmb = solve-∀

-- Segments are convex: a subsegment of [p,q] stays in [p,q].
seg-sub : ∀ {p q r₁ r₂ r} → Seg p q r₁ → Seg p q r₂ → Seg r₁ r₂ r → Seg p q r
seg-sub {p₁ , p₂} {q₁ , q₂} (t₁ , 0≤t₁ , t₁≤1 , refl) (t₂ , 0≤t₂ , t₂≤1 , refl) (s , 0≤s , s≤1 , refl) =
  ((1ℚ - s) * t₁ + s * t₂) ,
  nn+ (nn* (0≤1-s s≤1) 0≤t₁) (nn* 0≤s 0≤t₂) ,
  Q.≤-trans (Q.+-mono-≤ (mul-le (0≤1-s s≤1) t₁≤1) (mul-le 0≤s t₂≤1)) (Q.≤-reflexive (go s)) ,
  cong₂ _,_ (c p₁ q₁ t₁ t₂ s) (c p₂ q₂ t₁ t₂ s)
  where
  go : ∀ s → (1ℚ - s) + s ≡ 1ℚ
  go = solve-∀
  c : ∀ p q t₁ t₂ s →
    (p + t₁ * (q - p)) + s * ((p + t₂ * (q - p)) - (p + t₁ * (q - p)))
    ≡ p + ((1ℚ - s) * t₁ + s * t₂) * (q - p)
  c = solve-∀
