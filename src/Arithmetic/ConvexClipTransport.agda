{-# OPTIONS --safe --without-K #-}
-- Clipping a finite convex hull by a halfspace, by proportional transport.
--
-- Let M be a module over ℚ (a "rational vector space": any dimension),
-- f = ℓ - b an affine form, and V a set of points.  A convex combination of
-- V is a list of weighted points of V (nonnegative weights, total mass 1).
-- Put
--   V₊ = (V ∩ {f ≥ 0}) ∪ { κ·(−f v · u + f u · v) | u, v ∈ V, f u > 0 > f v,
--                           κ·(f u − f v) = 1 }.
-- Then  conv V ∩ {f ≥ 0} = conv V₊,  with explicit weights in both directions.
--
-- Proof of ⊆ ("proportional transport").  Split the weights of x by the sign
-- of f into a zero part Z, a positive part P and a negative part N.  Put
--   a = Σ_P w f(u) ≥ b = Σ_N w (−f v),   α = 1/a   (a > 0).
-- Pair every u ∈ P (weight w) with every v ∈ N (weight w′) and give the
-- crossing of u, v the weight  α w w′ (f u − f v).  Keep u with weight
-- w (1 − α b).  Then the crossing weights times the crossings equal
--   (α w b) · u  +  (α w f u) · (the combination N),
-- so summing over u ∈ P returns  P + N.  No division by f u or f v occurs,
-- there is no recursion over a matching, and a = 0 is a separate branch
-- in which P and N have weight zero.
--
-- Source: elementary; Sutherland–Hodgman clipping and the double
-- description method clip the vertex list of a polygon or polytope in the
-- same way (Fukuda, "Frequently Asked Questions in Polyhedral Computation",
-- §2.22).  The all-pairs formulation with Σ-witnesses is a constructive
-- statement proved here.
module Arithmetic.ConvexClipTransport where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List; []; _∷_; _++_; map)
open import Data.Product.Base using (_×_; _,_; ∃; Σ; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _-_; _*_; -_; _≤_; _<_; 1/_;
  nonNegative; positive)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.Definitions using (Tri; tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; trans; sym; subst)

------------------------------------------------------------------------
-- Rational modules and linear forms

record QModule : Set₁ where
  infixr 6 _⊕_
  infixr 7 _⊙_
  field
    P : Set
    𝟎 : P
    _⊕_ : P → P → P
    _⊙_ : ℚ → P → P
    ⊕-assoc : ∀ x y z → (x ⊕ y) ⊕ z ≡ x ⊕ (y ⊕ z)
    ⊕-comm : ∀ x y → x ⊕ y ≡ y ⊕ x
    ⊕-identityˡ : ∀ x → 𝟎 ⊕ x ≡ x
    ⊙-zero : ∀ x → 0ℚ ⊙ x ≡ 𝟎
    ⊙-one : ∀ x → 1ℚ ⊙ x ≡ x
    ⊙-assoc : ∀ s t x → (s * t) ⊙ x ≡ s ⊙ (t ⊙ x)
    ⊙-distribʳ : ∀ s t x → (s + t) ⊙ x ≡ s ⊙ x ⊕ t ⊙ x
    ⊙-distribˡ : ∀ s x y → s ⊙ (x ⊕ y) ≡ s ⊙ x ⊕ s ⊙ y

record Linear (M : QModule) : Set where
  open QModule M
  field
    ℓ : P → ℚ
    ℓ-⊕ : ∀ x y → ℓ (x ⊕ y) ≡ ℓ x + ℓ y
    ℓ-⊙ : ∀ s x → ℓ (s ⊙ x) ≡ s * ℓ x
    ℓ-𝟎 : ℓ 𝟎 ≡ 0ℚ

------------------------------------------------------------------------
-- Rational arithmetic used below

private
  nn+ : ∀ {a b} → 0ℚ ≤ a → 0ℚ ≤ b → 0ℚ ≤ a + b
  nn+ {a} {b} x y = Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityˡ 0ℚ))) (Q.+-mono-≤ x y)

  nn* : ∀ {a b} → 0ℚ ≤ a → 0ℚ ≤ b → 0ℚ ≤ a * b
  nn* {a} {b} x y = Q.nonNegative⁻¹ (a * b) {{Q.nonNeg*nonNeg⇒nonNeg a {{nonNegative x}} b {{nonNegative y}}}}

  neg-pos : ∀ {a} → a < 0ℚ → 0ℚ < - a
  neg-pos = Q.neg-antimono-<

  -- the difference of a positive and a negative number is positive
  gap : ∀ {a b} → 0ℚ < a → b < 0ℚ → 0ℚ < a - b
  gap {a} {b} pa nb = Q.+-mono-≤-< (Q.<⇒≤ pa) (neg-pos nb)

  -- inverse of a positive number
  inv : ∀ {d} → 0ℚ < d → Σ ℚ λ κ → κ * d ≡ 1ℚ × 0ℚ ≤ κ
  inv {d} pd = (1/ d) {{nz}} , Q.*-inverseˡ d {{nz}} ,
    Q.nonNegative⁻¹ ((1/ d) {{nz}}) {{Q.pos⇒nonNeg ((1/ d) {{nz}}) {{Q.1/pos⇒pos d {{positive pd}}}}}}
    where nz = Q.pos⇒nonZero d {{positive pd}}

------------------------------------------------------------------------

module Clip (M : QModule) (L : Linear M) (b : ℚ) where
  open QModule M
  open Linear L

  f : P → ℚ
  f x = ℓ x - b

  ---------------------------------------------------------------------
  -- Vector identities

  swap : ∀ a c d → a ⊕ (c ⊕ d) ≡ c ⊕ (a ⊕ d)
  swap a c d = trans (sym (⊕-assoc a c d)) (trans (cong (_⊕ d) (⊕-comm a c)) (⊕-assoc c a d))

  interchange : ∀ a c d e → (a ⊕ c) ⊕ (d ⊕ e) ≡ (a ⊕ d) ⊕ (c ⊕ e)
  interchange a c d e = trans (⊕-assoc a c (d ⊕ e))
    (trans (cong (a ⊕_) (swap c d e)) (sym (⊕-assoc a d (c ⊕ e))))

  lc : ∀ s t x → s ⊙ x ⊕ t ⊙ x ≡ (s + t) ⊙ x
  lc s t x = sym (⊙-distribʳ s t x)

  ---------------------------------------------------------------------
  -- Weighted points, combinations and sums

  record Item (W : P → Set) : Set where
    constructor item
    field
      w : ℚ
      nn : 0ℚ ≤ w
      pt : P
      mem : W pt
  open Item

  ⟦_⟧ : ∀ {W} → List (Item W) → P
  ⟦ [] ⟧ = 𝟎
  ⟦ i ∷ r ⟧ = w i ⊙ pt i ⊕ ⟦ r ⟧

  mass : ∀ {W} → List (Item W) → ℚ
  mass [] = 0ℚ
  mass (i ∷ r) = w i + mass r

  hsum : ∀ {W} → (P → ℚ) → List (Item W) → ℚ
  hsum h [] = 0ℚ
  hsum h (i ∷ r) = w i * h (pt i) + hsum h r

  -- convex combinations with Σ-witnesses
  Conv : (P → Set) → P → Set
  Conv W x = Σ (List (Item W)) λ ws → mass ws ≡ 1ℚ × ⟦ ws ⟧ ≡ x

  ⟦++⟧ : ∀ {W} (xs ys : List (Item W)) → ⟦ xs ++ ys ⟧ ≡ ⟦ xs ⟧ ⊕ ⟦ ys ⟧
  ⟦++⟧ [] ys = sym (⊕-identityˡ _)
  ⟦++⟧ (i ∷ xs) ys = trans (cong (w i ⊙ pt i ⊕_) (⟦++⟧ xs ys)) (sym (⊕-assoc _ _ _))

  mass++ : ∀ {W} (xs ys : List (Item W)) → mass (xs ++ ys) ≡ mass xs + mass ys
  mass++ [] ys = sym (Q.+-identityˡ _)
  mass++ (i ∷ xs) ys = trans (cong (w i +_) (mass++ xs ys)) (sym (Q.+-assoc (w i) (mass xs) (mass ys)))

  mapItem : ∀ {W W′} → (∀ {p} → W p → W′ p) → Item W → Item W′
  mapItem g (item w nn p m) = item w nn p (g m)

  ⟦map⟧ : ∀ {W W′} (g : ∀ {p} → W p → W′ p) (ws : List (Item W)) → ⟦ map (mapItem {W} {W′} g) ws ⟧ ≡ ⟦ ws ⟧
  ⟦map⟧ g [] = refl
  ⟦map⟧ g (i ∷ ws) = cong (w i ⊙ pt i ⊕_) (⟦map⟧ g ws)

  mass-map : ∀ {W W′} (g : ∀ {p} → W p → W′ p) (ws : List (Item W)) → mass (map (mapItem {W} {W′} g) ws) ≡ mass ws
  mass-map g [] = refl
  mass-map g (i ∷ ws) = cong (w i +_) (mass-map g ws)

  -- ℓ on a combination
  ℓ-comb : ∀ {W} (ws : List (Item W)) → ℓ ⟦ ws ⟧ ≡ hsum ℓ ws
  ℓ-comb [] = ℓ-𝟎
  ℓ-comb (i ∷ ws) = trans (ℓ-⊕ _ _) (cong₂ _+_ (ℓ-⊙ _ _) (ℓ-comb ws))

  hsum-f : ∀ {W} (ws : List (Item W)) → hsum f ws ≡ hsum ℓ ws - b * mass ws
  hsum-f [] = z b
    where z : ∀ b → 0ℚ ≡ 0ℚ - b * 0ℚ
          z = solve-∀
  hsum-f (i ∷ ws) = trans (cong (w i * f (pt i) +_) (hsum-f ws)) (step b (w i) (ℓ (pt i)) (hsum ℓ ws) (mass ws))
    where
    step : ∀ b w l h m → w * (l - b) + (h - b * m) ≡ (w * l + h) - b * (w + m)
    step = solve-∀

  f-comb : ∀ {W} (ws : List (Item W)) → mass ws ≡ 1ℚ → f ⟦ ws ⟧ ≡ hsum f ws
  f-comb ws m1 = trans (cong (_- b) (ℓ-comb ws))
    (trans (cong (λ t → hsum ℓ ws - t) (sym (trans (cong (b *_) m1) (Q.*-identityʳ b))))
      (sym (hsum-f ws)))
