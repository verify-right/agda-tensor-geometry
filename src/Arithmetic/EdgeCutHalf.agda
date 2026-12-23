{-# OPTIONS --safe --without-K #-}
-- The half-hull property of a cut: the closed positive part of conv (Z ++ E) lies in the hull of
-- the strictly positive points of Z ++ E together with the seam E.
--
-- Setting. p ≠ q define the line {orient p q = 0}; E = [x₁, x₂] lies on it and in conv Z; Z′ = Z ++ E.
-- Hypothesis LH: every point of conv Z on the line lies in conv E (for the chord ends x₁, x₂ of conv Z
-- this is the statement `LH` of Arithmetic.CutDataCrossings).
--
-- Theorem `half-of-LH`: conv Z′ ∩ {0 ≤ orient p q} ⊆ conv (open⁺ Z′ ++ E).
--
-- Proof. Write x ∈ conv Z′ as m₁ y + m₂ z with m₁ + m₂ = 1, where y ∈ conv (points of Z′ with
-- orient ≥ 0) and z ∈ conv (points with orient < 0) (`split`, `norm`). The first kind lie in
-- conv (open⁺ Z′ ++ E): points on the line are in conv Z, hence in conv E by LH. Put a = f y ≥ 0,
-- b = −f z ≥ 0 for f = orient p q, which is affine (`orient-mix`). If a, b > 0, the point
-- c = (b y + a z)/(a + b) is in conv Z with f c = 0, so c ∈ conv E; f x ≥ 0 puts x on the segment [y, c]:
--   x = (f x / a) y + (m₂ (a + b) / a) c.
-- The cases a = 0 or b = 0 are direct (`key2`). This is the standard decomposition of a convex
-- polygon along a line (e.g. de Berg et al., Computational Geometry, Ch. 2.3).
module Arithmetic.EdgeCutHalf where

open import Arithmetic.ConvexClipTransport using (QModule)
open import Arithmetic.ConvexCalculus using (module Calc)
open import Arithmetic.ConvexSplit using (Point)
import Arithmetic.CutMasks as CM
open import Arithmetic.CutMasks using (Sign; 0s)
open import Arithmetic.EdgeCutGeometry
open import Arithmetic.Orientation using (orient; orient-swap)
open import Arithmetic.PlanarHull using (InHull; hull-point)
open import Arithmetic.PlanarSeparationInstance using (hull→conv; conv→hull)
open import Arithmetic.PointCutTree using (open⁺; ∈-part)
open import Arithmetic.WalkTelescope using (QPlane)
open import Arithmetic.Zonogon using (∈L)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ; ∈-++⁻)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _*_; -_; 1/_; _-_; _≤_; _<_; positive; nonNegative)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.Definitions using (Tri; tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)

open QModule QPlane using (𝟎; _⊕_; _⊙_; ⊕-identityˡ; ⊙-zero; ⊙-one; ⊙-assoc; ⊕-assoc)
open Calc QPlane using (Item; item; w; nn; pt; mem; ⟦_⟧; mass; Conv; gen; conv-mono; conv-idem; conv-mix;
  conv-normalize; swap; ⊕-identityʳ)

------------------------------------------------------------------------
-- Rational arithmetic.

private
  nn+ : ∀ {a b} → 0ℚ ≤ a → 0ℚ ≤ b → 0ℚ ≤ a + b
  nn+ x y = Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityˡ 0ℚ))) (Q.+-mono-≤ x y)

  nn* : ∀ {a b} → 0ℚ ≤ a → 0ℚ ≤ b → 0ℚ ≤ a * b
  nn* {a} {b} x y = Q.nonNegative⁻¹ (a * b) {{Q.nonNeg*nonNeg⇒nonNeg a {{nonNegative x}} b {{nonNegative y}}}}

  nn-neg : ∀ {r} → r ≤ 0ℚ → 0ℚ ≤ - r
  nn-neg {r} h = Q.≤-trans (Q.≤-reflexive (sym (Q.+-inverseʳ r)))
    (Q.≤-trans (Q.+-monoˡ-≤ (- r) h) (Q.≤-reflexive (Q.+-identityˡ (- r))))

  nn-neg⁻ : ∀ {r} → 0ℚ ≤ - r → r ≤ 0ℚ
  nn-neg⁻ {r} h = Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityʳ r)))
    (Q.≤-trans (Q.+-monoʳ-≤ r h) (Q.≤-reflexive (Q.+-inverseʳ r)))

  nonneg-zero : ∀ {a b} → 0ℚ ≤ a → 0ℚ ≤ b → a + b ≡ 0ℚ → a ≡ 0ℚ × b ≡ 0ℚ
  nonneg-zero {a} {b} na nb e = Q.≤-antisym a≤0 na , Q.≤-antisym b≤0 nb
    where
    a≤0 : a ≤ 0ℚ
    a≤0 = Q.≤-trans (Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityʳ a))) (Q.+-monoʳ-≤ a nb)) (Q.≤-reflexive e)
    b≤0 : b ≤ 0ℚ
    b≤0 = Q.≤-trans (Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityˡ b))) (Q.+-monoˡ-≤ b na)) (Q.≤-reflexive e)

  -- a positive rational has a nonnegative inverse
  inv : ∀ a → 0ℚ < a → Σ ℚ λ r → 0ℚ ≤ r × r * a ≡ 1ℚ
  inv a 0<a =
    (1/ a) {{Q.pos⇒nonZero a {{positive 0<a}}}}
    , Q.<⇒≤ (Q.positive⁻¹ ((1/ a) {{Q.pos⇒nonZero a {{positive 0<a}}}}) {{Q.1/pos⇒pos a {{positive 0<a}}}})
    , Q.*-inverseˡ a {{Q.pos⇒nonZero a {{positive 0<a}}}}

  neg-neg : ∀ r → r ≡ - (- r)
  neg-neg = solve-∀

  neg-line : ∀ r → 0ℚ ≡ - r → r ≡ 0ℚ
  neg-line r e = trans (sym (Q.+-identityʳ r)) (trans (cong (r +_) e) (Q.+-inverseʳ r))

------------------------------------------------------------------------
-- Lists of weighted points.

private
  mass-nn : ∀ {W} (ws : List (Item W)) → 0ℚ ≤ mass ws
  mass-nn [] = Q.≤-refl
  mass-nn (i ∷ r) = nn+ (nn i) (mass-nn r)

  -- weights of mass 0 give the zero vector
  zero-mass : ∀ {W} (ws : List (Item W)) → mass ws ≡ 0ℚ → ⟦ ws ⟧ ≡ 𝟎
  zero-mass [] _ = refl
  zero-mass (i ∷ r) m =
    trans (cong₂ _⊕_ (trans (cong (_⊙ pt i) (proj₁ z)) (⊙-zero (pt i))) (zero-mass r (proj₂ z))) (⊕-identityˡ 𝟎)
    where z = nonneg-zero (nn i) (mass-nn r) m

-- Split a combination by a classification of its generators.
split : ∀ {W Pos Neg : Point → Set} → (∀ {y} → W y → Pos y ⊎ Neg y) → (ws : List (Item W)) →
  Σ (List (Item Pos)) λ A → Σ (List (Item Neg)) λ B →
    mass ws ≡ mass A + mass B × ⟦ ws ⟧ ≡ ⟦ A ⟧ ⊕ ⟦ B ⟧
split cls [] = [] , [] , sym (Q.+-identityˡ 0ℚ) , sym (⊕-identityˡ 𝟎)
split {W} {Pos} {Neg} cls (i ∷ r) = step i (cls (mem i)) (split cls r)
  where
  ms : ∀ a b c → a + (b + c) ≡ b + (a + c)
  ms = solve-∀
  step : ∀ i → Pos (pt i) ⊎ Neg (pt i) →
    (Σ (List (Item Pos)) λ A → Σ (List (Item Neg)) λ B → mass r ≡ mass A + mass B × ⟦ r ⟧ ≡ ⟦ A ⟧ ⊕ ⟦ B ⟧) →
    Σ (List (Item Pos)) λ A → Σ (List (Item Neg)) λ B → mass (i ∷ r) ≡ mass A + mass B × ⟦ i ∷ r ⟧ ≡ ⟦ A ⟧ ⊕ ⟦ B ⟧
  step (item a n y m) (inj₁ ps) (A , B , mm , me) =
    item a n y ps ∷ A , B
    , trans (cong (a +_) mm) (sym (Q.+-assoc a (mass A) (mass B)))
    , trans (cong (a ⊙ y ⊕_) me) (sym (⊕-assoc (a ⊙ y) ⟦ A ⟧ ⟦ B ⟧))
  step (item a n y m) (inj₂ ng) (A , B , mm , me) =
    A , item a n y ng ∷ B
    , trans (cong (a +_) mm) (ms a (mass A) (mass B))
    , trans (cong (a ⊙ y ⊕_) me) (swap (a ⊙ y) ⟦ A ⟧ ⟦ B ⟧)

-- Normalise: a combination of mass m is m times a point of the hull (any default if m = 0).
norm : ∀ {V : Point → Set} (d : Point) → V d → (ws : List (Item V)) →
  Σ Point λ y → Conv V y × ⟦ ws ⟧ ≡ mass ws ⊙ y
norm {V} d vd ws = go (Q.<-cmp 0ℚ (mass ws))
  where
  go : Tri (0ℚ < mass ws) (0ℚ ≡ mass ws) (mass ws < 0ℚ) → Σ Point λ y → Conv V y × ⟦ ws ⟧ ≡ mass ws ⊙ y
  go (tri< 0<m _ _) = pos (inv (mass ws) 0<m)
    where
    pos : (Σ ℚ λ r → 0ℚ ≤ r × r * mass ws ≡ 1ℚ) → Σ Point λ y → Conv V y × ⟦ ws ⟧ ≡ mass ws ⊙ y
    pos (r , nr , rm) = r ⊙ ⟦ ws ⟧ , conv-normalize ws r nr rm
      , trans (sym (⊙-one ⟦ ws ⟧))
          (trans (cong (_⊙ ⟦ ws ⟧) (sym (trans (Q.*-comm (mass ws) r) rm))) (⊙-assoc (mass ws) r ⟦ ws ⟧))
  go (tri≈ _ 0≡m _) = d , gen vd
    , trans (zero-mass ws (sym 0≡m)) (trans (sym (⊙-zero d)) (cong (_⊙ d) 0≡m))
  go (tri> _ _ m<0) = ⊥-elim (Q.≤⇒≯ (mass-nn ws) m<0)

------------------------------------------------------------------------
-- The orientation is affine.

orient-mix : ∀ p q x z s t → s + t ≡ 1ℚ →
  orient p q (s ⊙ x ⊕ t ⊙ z) ≡ s * orient p q x + t * orient p q z
orient-mix (p₁ , p₂) (q₁ , q₂) (x₁ , x₂) (z₁ , z₂) s t st = subst goal (sym tE) (go p₁ p₂ q₁ q₂ x₁ x₂ z₁ z₂ s)
  where
  tE : t ≡ 1ℚ + - s
  tE = trans (lem t s) (cong (_+ - s) st)
    where
    lem : ∀ t s → t ≡ (s + t) + - s
    lem = solve-∀
  goal : ℚ → Set
  goal τ = orient (p₁ , p₂) (q₁ , q₂) (s * x₁ + τ * z₁ , s * x₂ + τ * z₂)
    ≡ s * orient (p₁ , p₂) (q₁ , q₂) (x₁ , x₂) + τ * orient (p₁ , p₂) (q₁ , q₂) (z₁ , z₂)
  go : ∀ a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ r →
    ((b₁ - a₁) * ((r * c₂ + (1ℚ + - r) * d₂) - a₂) - (b₂ - a₂) * ((r * c₁ + (1ℚ + - r) * d₁) - a₁))
    ≡ r * ((b₁ - a₁) * (c₂ - a₂) - (b₂ - a₂) * (c₁ - a₁)) + (1ℚ + - r) * ((b₁ - a₁) * (d₂ - a₂) - (b₂ - a₂) * (d₁ - a₁))
  go = solve-∀

-- orient p q (a·u + v) = a·f u + f v − a·f 0
orient-cons : ∀ p q a u v → orient p q (a ⊙ u ⊕ v) ≡ a * orient p q u + orient p q v + - (a * orient p q (0ℚ , 0ℚ))
orient-cons (p₁ , p₂) (q₁ , q₂) a (u₁ , u₂) (v₁ , v₂) = go p₁ p₂ q₁ q₂ a u₁ u₂ v₁ v₂
  where
  go : ∀ p₁ p₂ q₁ q₂ a u₁ u₂ v₁ v₂ →
    ((q₁ - p₁) * ((a * u₂ + v₂) - p₂) - (q₂ - p₂) * ((a * u₁ + v₁) - p₁))
    ≡ a * ((q₁ - p₁) * (u₂ - p₂) - (q₂ - p₂) * (u₁ - p₁)) + ((q₁ - p₁) * (v₂ - p₂) - (q₂ - p₂) * (v₁ - p₁)) + - (a * ((q₁ - p₁) * (0ℚ - p₂) - (q₂ - p₂) * (0ℚ - p₁)))
  go = solve-∀

-- A combination of mass 1 of points with orient p q ≥ 0 has orient p q ≥ 0.
fhull : ∀ p q {W : Point → Set} → (∀ {y} → W y → 0ℚ ≤ orient p q y) → ∀ {x} → Conv W x → 0ℚ ≤ orient p q x
fhull p q {W} h (ws , m , e) = subst (λ v → 0ℚ ≤ orient p q v) e (subst (0ℚ ≤_) fin (F-nn ws))
  where
  k : ℚ
  k = orient p q (0ℚ , 0ℚ)
  F : List (Item W) → ℚ
  F [] = 0ℚ
  F (i ∷ r) = w i * orient p q (pt i) + F r
  F-nn : ∀ ws → 0ℚ ≤ F ws
  F-nn [] = Q.≤-refl
  F-nn (i ∷ r) = nn+ (nn* (nn i) (h (mem i))) (F-nn r)
  F-eq : ∀ ws → F ws ≡ orient p q ⟦ ws ⟧ + mass ws * k + - k
  F-eq [] = sym (ring0 k)
    where
    ring0 : ∀ k → k + 0ℚ * k + - k ≡ 0ℚ
    ring0 = solve-∀
  F-eq (i ∷ r) = trans (cong (w i * orient p q (pt i) +_) (F-eq r))
    (trans (ring (w i) (orient p q (pt i)) (orient p q ⟦ r ⟧) (mass r) k)
      (cong (λ v → v + (w i + mass r) * k + - k) (sym (orient-cons p q (w i) (pt i) ⟦ r ⟧))))
    where
    ring : ∀ a g gr mr k → a * g + (gr + mr * k + - k) ≡ (a * g + gr + - (a * k)) + (a + mr) * k + - k
    ring = solve-∀
  fin : F ws ≡ orient p q ⟦ ws ⟧
  fin = trans (F-eq ws) (trans (cong (λ μ → orient p q ⟦ ws ⟧ + μ * k + - k) m) (fin′ (orient p q ⟦ ws ⟧) k))
    where
    fin′ : ∀ g k → g + 1ℚ * k + - k ≡ g
    fin′ = solve-∀

------------------------------------------------------------------------
-- One mixing step: a point x = s y + t z of conv Z with orient ≥ 0, where y ∈ conv Q has
-- orient ≥ 0 and z ∈ conv Z has orient ≤ 0, lies in conv Q.

private
  mixH : ∀ {A y z} s t → 0ℚ ≤ s → 0ℚ ≤ t → s + t ≡ 1ℚ → InHull A y → InHull A z → InHull A (s ⊙ y ⊕ t ⊙ z)
  mixH s t ns nt st hy hz = conv→hull (conv-mix s t ns nt st (hull→conv hy) (hull→conv hz))

  coords : ∀ μ₁ μ₂ β α s t → μ₁ + μ₂ * β ≡ s → μ₂ * α ≡ t → ∀ y z →
    s * y + t * z ≡ μ₁ * y + μ₂ * (β * y + α * z)
  coords μ₁ μ₂ β α s t cy cz y z = sym (trans ring (cong₂ (λ σ τ → σ * y + τ * z) cy cz))
    where
    ring : μ₁ * y + μ₂ * (β * y + α * z) ≡ (μ₁ + μ₂ * β) * y + (μ₂ * α) * z
    ring = solve-ring μ₁ μ₂ β α y z
      where
      solve-ring : ∀ μ₁ μ₂ β α y z → μ₁ * y + μ₂ * (β * y + α * z) ≡ (μ₁ + μ₂ * β) * y + (μ₂ * α) * z
      solve-ring = solve-∀

  vec-eq : ∀ μ₁ μ₂ β α s t → μ₁ + μ₂ * β ≡ s → μ₂ * α ≡ t → ∀ y z →
    s ⊙ y ⊕ t ⊙ z ≡ μ₁ ⊙ y ⊕ μ₂ ⊙ (β ⊙ y ⊕ α ⊙ z)
  vec-eq μ₁ μ₂ β α s t cy cz (y₁ , y₂) (z₁ , z₂) =
    cong₂ _,_ (coords μ₁ μ₂ β α s t cy cz y₁ z₁) (coords μ₁ μ₂ β α s t cy cz y₂ z₂)

  cy-lem : ∀ r r′ a b s t → r * a ≡ 1ℚ → r′ * (a + b) ≡ 1ℚ →
    r * (s * a + - (t * b)) + (r * (t * (a + b))) * (r′ * b) ≡ s
  cy-lem r r′ a b s t ra ru =
    trans (rearr r r′ a b s t)
      (trans (cong₂ (λ m n → m * s + ((r * (t * b)) * n + - (r * (t * b)))) ra ru) (fin (r * (t * b)) s))
    where
    rearr : ∀ r r′ a b s t → r * (s * a + - (t * b)) + (r * (t * (a + b))) * (r′ * b)
      ≡ (r * a) * s + ((r * (t * b)) * (r′ * (a + b)) + - (r * (t * b)))
    rearr = solve-∀
    fin : ∀ X s → 1ℚ * s + (X * 1ℚ + - X) ≡ s
    fin = solve-∀

  cz-lem : ∀ r r′ a b t → r * a ≡ 1ℚ → r′ * (a + b) ≡ 1ℚ → (r * (t * (a + b))) * (r′ * a) ≡ t
  cz-lem r r′ a b t ra ru =
    trans (rearr r r′ a b t) (trans (cong₂ (λ m n → (m * t) * n) ra ru) (fin t))
    where
    rearr : ∀ r r′ a b t → (r * (t * (a + b))) * (r′ * a) ≡ ((r * a) * t) * (r′ * (a + b))
    rearr = solve-∀
    fin : ∀ t → (1ℚ * t) * 1ℚ ≡ t
    fin = solve-∀

  sum-lem : ∀ r a b s t → r * a ≡ 1ℚ → s + t ≡ 1ℚ →
    r * (s * a + - (t * b)) + r * (t * (a + b)) ≡ 1ℚ
  sum-lem r a b s t ra st =
    trans (rearr r a b s t) (trans (cong₂ _*_ ra st) (Q.*-identityˡ 1ℚ))
    where
    rearr : ∀ r a b s t → r * (s * a + - (t * b)) + r * (t * (a + b)) ≡ (r * a) * (s + t)
    rearr = solve-∀

module Mixing (p q : Point) (Qs Zs : List Point)
  (QZ : ∀ {y} → InHull Qs y → InHull Zs y)
  (line : ∀ {c} → InHull Zs c → orient p q c ≡ 0ℚ → InHull Qs c) where

  f : Point → ℚ
  f = orient p q

  key2 : ∀ {y z x} s t → InHull Qs y → 0ℚ ≤ f y → InHull Zs z → f z ≤ 0ℚ →
    0ℚ ≤ s → 0ℚ ≤ t → s + t ≡ 1ℚ → x ≡ s ⊙ y ⊕ t ⊙ z → 0ℚ ≤ f x → InHull Qs x
  key2 {y} {z} {x} s t hy fy hz fz ns nt st ex fx = k2 (Q.<-cmp 0ℚ b)
    where
    b : ℚ
    b = - f z
    nb : 0ℚ ≤ b
    nb = nn-neg fz
    fzb : f z ≡ - b
    fzb = neg-neg (f z)
    fx-eq : f x ≡ s * f y + t * f z
    fx-eq = trans (cong f ex) (orient-mix p q y z s t st)
    fxe : f x ≡ s * f y + - (t * b)
    fxe = trans fx-eq (cong (s * f y +_) (trans (cong (t *_) fzb) (neg-mul t b)))
      where
      neg-mul : ∀ t b → t * (- b) ≡ - (t * b)
      neg-mul = solve-∀

    k3 : 0ℚ < b → Tri (0ℚ < f y) (0ℚ ≡ f y) (f y < 0ℚ) → InHull Qs x
    k3 0<b (tri< 0<a _ _) = main (inv (f y) 0<a) (inv (f y + b) 0<u)
      where
      0<u : 0ℚ < f y + b
      0<u = Q.<-≤-trans 0<a (Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityʳ (f y)))) (Q.+-monoʳ-≤ (f y) nb))
      main : (Σ ℚ λ r → 0ℚ ≤ r × r * f y ≡ 1ℚ) → (Σ ℚ λ r → 0ℚ ≤ r × r * (f y + b) ≡ 1ℚ) → InHull Qs x
      main (r , nr , ra) (r′ , nr′ , ru) = subst (InHull Qs) (sym eqx) (mixH μ₁ μ₂ n₁ n₂ sm hy cQ)
        where
        β α μ₁ μ₂ : ℚ
        β = r′ * b
        α = r′ * f y
        μ₁ = r * f x
        μ₂ = r * (t * (f y + b))
        nβ : 0ℚ ≤ β
        nβ = nn* nr′ nb
        nα : 0ℚ ≤ α
        nα = nn* nr′ fy
        αβ : β + α ≡ 1ℚ
        αβ = trans (lem r′ b (f y)) ru
          where
          lem : ∀ r b a → r * b + r * a ≡ r * (a + b)
          lem = solve-∀
        cZ : InHull Zs (β ⊙ y ⊕ α ⊙ z)
        cZ = mixH β α nβ nα αβ (QZ hy) hz
        fc0 : f (β ⊙ y ⊕ α ⊙ z) ≡ 0ℚ
        fc0 = trans (orient-mix p q y z β α αβ) (trans (cong (λ v → β * f y + α * v) fzb) (lem r′ (f y) b))
          where
          lem : ∀ r a b → (r * b) * a + (r * a) * (- b) ≡ 0ℚ
          lem = solve-∀
        cQ : InHull Qs (β ⊙ y ⊕ α ⊙ z)
        cQ = line cZ fc0
        n₁ : 0ℚ ≤ μ₁
        n₁ = nn* nr fx
        n₂ : 0ℚ ≤ μ₂
        n₂ = nn* nr (nn* nt (Q.<⇒≤ 0<u))
        sm : μ₁ + μ₂ ≡ 1ℚ
        sm = trans (cong (λ v → r * v + r * (t * (f y + b))) fxe) (sum-lem r (f y) b s t ra st)
        eqx : x ≡ μ₁ ⊙ y ⊕ μ₂ ⊙ (β ⊙ y ⊕ α ⊙ z)
        eqx = trans ex (vec-eq μ₁ μ₂ β α s t
          (trans (cong (λ v → r * v + μ₂ * β) fxe) (cy-lem r r′ (f y) b s t ra ru))
          (cz-lem r r′ (f y) b t ra ru) y z)
    k3 0<b (tri≈ _ 0≡a _) = subst (InHull Qs) (sym x≡y) hy
      where
      e1 : f x ≡ - (t * b)
      e1 = trans fxe (trans (cong (λ v → s * v + - (t * b)) (sym 0≡a)) (lem s (t * b)))
        where
        lem : ∀ s X → s * 0ℚ + - X ≡ - X
        lem = solve-∀
      tb≤0 : t * b ≤ 0ℚ
      tb≤0 = nn-neg⁻ (subst (0ℚ ≤_) e1 fx)
      tb0 : t * b ≡ 0ℚ
      tb0 = Q.≤-antisym tb≤0 (nn* nt nb)
      t0 : t ≡ 0ℚ
      t0 = t0′ (inv b 0<b)
        where
        t0′ : (Σ ℚ λ r → 0ℚ ≤ r × r * b ≡ 1ℚ) → t ≡ 0ℚ
        t0′ (r , _ , rb) = trans (sym (Q.*-identityˡ t)) (trans (cong (_* t) (sym rb))
          (trans (lem r b t) (trans (cong (r *_) tb0) (Q.*-zeroʳ r))))
          where
          lem : ∀ r b t → (r * b) * t ≡ r * (t * b)
          lem = solve-∀
      s1 : s ≡ 1ℚ
      s1 = trans (sym (Q.+-identityʳ s)) (trans (cong (s +_) (sym t0)) st)
      x≡y : x ≡ y
      x≡y = trans ex (trans (cong₂ (λ σ τ → σ ⊙ y ⊕ τ ⊙ z) s1 t0)
        (trans (cong₂ _⊕_ (⊙-one y) (⊙-zero z)) (⊕-identityʳ y)))
    k3 0<b (tri> _ _ a<0) = ⊥-elim (Q.≤⇒≯ fy a<0)

    k2 : Tri (0ℚ < b) (0ℚ ≡ b) (b < 0ℚ) → InHull Qs x
    k2 (tri< 0<b _ _) = k3 0<b (Q.<-cmp 0ℚ (f y))
    k2 (tri≈ _ 0≡b _) = subst (InHull Qs) (sym ex) (mixH s t ns nt st hy (line hz (neg-line (f z) 0≡b)))
    k2 (tri> _ _ b<0) = ⊥-elim (Q.≤⇒≯ nb b<0)

------------------------------------------------------------------------
-- The half-hull property.

module _ (p q : Point) (Z : List Point) (x₁ x₂ : Point)
  (on₁ : orient p q x₁ ≡ 0ℚ) (on₂ : orient p q x₂ ≡ 0ℚ)
  (in₁ : InHull Z x₁) (in₂ : InHull Z x₂)
  (LH : ∀ {c} → InHull Z c → orient p q c ≡ 0ℚ → InHull (x₁ ∷ x₂ ∷ []) c) where

  private
    E : List Point
    E = x₁ ∷ x₂ ∷ []
    Z′ : List Point
    Z′ = Z ++ E
    sg = edgeSign p q
    Qs : List Point
    Qs = open⁺ sg Z′ ++ E

    Z′⊆Z : ∀ {y} → y ∈ Z′ → InHull Z y
    Z′⊆Z {y} m = from (∈-++⁻ Z m)
      where
      from : y ∈ Z ⊎ y ∈ E → InHull Z y
      from (inj₁ m′) = hull-point m′
      from (inj₂ (here refl)) = in₁
      from (inj₂ (there (here refl))) = in₂

    QZ : ∀ {y} → InHull Qs y → InHull Z y
    QZ = Cut.inside-⁺ p q {Z} {Z′} {E} Z′⊆Z (λ {y} m → Z′⊆Z (∈-++⁺ʳ Z m))

    line : ∀ {c} → InHull Z c → orient p q c ≡ 0ℚ → InHull Qs c
    line h l = hull-trans (λ {y} m → hull-point (∈-++⁺ʳ (open⁺ sg Z′) m)) (LH h l)

    Pos Neg : Point → Set
    Pos y = InHull Qs y × 0ℚ ≤ orient p q y
    Neg y = InHull Z y × 0ℚ ≤ orient q p y

    cls′ : ∀ {y} → y ∈ Z′ → ∀ s → sg y ≡ s → Pos y ⊎ Neg y
    cls′ {y} m CM.⊕ e = inj₁ (hull-point (∈-++⁺ˡ (∈-part m e)) , Q.<⇒≤ (sign-⊕ (orient p q y) e))
    cls′ {y} m 0s e = inj₁ (line (Z′⊆Z m) (sym z0) , Q.≤-reflexive z0)
      where z0 = sign-0 (orient p q y) e
    cls′ {y} m CM.⊖ e = inj₂ (Z′⊆Z m , subst (0ℚ ≤_) (sym (orient-swap p q y)) (nn-neg (Q.<⇒≤ (sign-⊖ (orient p q y) e))))

    classify : ∀ {y} → y ∈ Z′ → Pos y ⊎ Neg y
    classify {y} m = cls′ m (sg y) refl

    toQ : ∀ {y} → Conv Pos y → InHull Qs y
    toQ c = conv→hull (conv-idem (conv-mono {Pos} {Conv (∈L Qs)} (λ {u} ps → hull→conv (proj₁ ps)) c))

    toZ : ∀ {y} → Conv Neg y → InHull Z y
    toZ c = conv→hull (conv-idem (conv-mono {Neg} {Conv (∈L Z)} (λ {u} ng → hull→conv (proj₁ ng)) c))

    open Mixing p q Qs Z QZ line

  half-of-LH : Cut.HalfHull p q Z′ E
  half-of-LH {x} hx fx = go′ (hull→conv hx)
    where
    go′ : Conv (∈L Z′) x → InHull Qs x
    go′ (ws , m , e) = fin (split classify ws)
      where
      d₊ : Pos x₁
      d₊ = hull-point (∈-++⁺ʳ (open⁺ sg Z′) (here refl)) , Q.≤-reflexive (sym on₁)
      d₋ : Neg x₁
      d₋ = in₁ , subst (0ℚ ≤_) (sym (orient-swap p q x₁)) (nn-neg (Q.≤-reflexive on₁))
      fin : (Σ _ λ A → Σ _ λ B → mass ws ≡ mass A + mass B × ⟦ ws ⟧ ≡ ⟦ A ⟧ ⊕ ⟦ B ⟧) → InHull Qs x
      fin (A , B , mm , me) = fin′ (norm x₁ d₊ A) (norm x₁ d₋ B)
        where
        fin′ : (Σ Point λ y → Conv Pos y × ⟦ A ⟧ ≡ mass A ⊙ y) → (Σ Point λ z → Conv Neg z × ⟦ B ⟧ ≡ mass B ⊙ z) →
          InHull Qs x
        fin′ (y , cy , ey) (z , cz , ez) =
          key2 {y} {z} {x} (mass A) (mass B) (toQ cy) (fhull p q (λ {u} ps → proj₂ ps) cy) (toZ cz)
            (nn-neg⁻ (subst (0ℚ ≤_) (orient-swap p q z) (fhull q p (λ {u} ng → proj₂ ng) cz)))
            (mass-nn A) (mass-nn B) (trans (sym mm) m)
            (trans (sym e) (trans me (cong₂ _⊕_ ey ez))) fx

-- The crossings of a cut, given the chord property LH and x₁ ≠ x₂.
crossings-of-LH : ∀ (p q : Point) (Z : List Point) (x₁ x₂ : Point) →
  orient p q x₁ ≡ 0ℚ → orient p q x₂ ≡ 0ℚ → InHull Z x₁ → InHull Z x₂ → (x₁ ≡ x₂ → ⊥) →
  (∀ {c} → InHull Z c → orient p q c ≡ 0ℚ → InHull (x₁ ∷ x₂ ∷ []) c) → Crossings p q Z
crossings-of-LH p q Z x₁ x₂ on₁ on₂ in₁ in₂ ne LH = record
  { x₁ = x₁ ; x₂ = x₂ ; on₁ = on₁ ; on₂ = on₂ ; in₁ = in₁ ; in₂ = in₂ ; x₁≢x₂ = ne
  ; half = half-of-LH p q Z x₁ x₂ on₁ on₂ in₁ in₂ LH }
