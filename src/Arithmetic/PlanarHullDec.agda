{-# OPTIONS --safe --without-K #-}
-- Decidable membership in the convex hull of a finite rational point list.
--
-- By Carathéodory (Arithmetic.Caratheodory) x ∈ conv A iff x is a point of A,
-- or lies on a segment between two points of A, or lies in a nondegenerate
-- triangle of three points of A.  Each case is decidable by a search over A
-- (segments: Arithmetic.Segment.seg?; triangles: Arithmetic.BarycentricDec).
-- Together with Arithmetic.Separation.sep this gives the planar separation
-- interface for finite lists: a decision, and a separating direction for
-- every non-member.
module Arithmetic.PlanarHullDec where

open import Arithmetic.BarycentricDec
open import Arithmetic.Caratheodory
open import Arithmetic.ConvexSplit using (Point; add; scale; diff)
open import Arithmetic.Orientation using (orient)
open import Arithmetic.PlanarHull
open import Arithmetic.Segment using (Seg; seg?; _≟ₚ_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.Any using (Any; here; there; any?)
import Data.List.Relation.Unary.Any as Any
open import Data.Product.Base using (_×_; _,_; Σ; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _-_; _*_; -_; _≤_)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary.Decidable using (Dec; yes; no; _⊎?_; _×-dec_; ¬?)
open import Relation.Nullary.Negation.Core using (¬_)

-- Small witnesses: a point, a segment or a nondegenerate triangle of A.
SW : List Point → Point → Set
SW A x = x ∈ A
  ⊎ Any (λ p → Any (λ q → Seg p q x) A) A
  ⊎ Any (λ p → Any (λ q → Any (λ r → (¬ orient p q r ≡ 0ℚ) × Bary p q r x) A) A) A

private
  at : ∀ {A : List Point} {p} {P : Point → Set} → p ∈ A → P p → Any P A
  at m h = Any.map (λ { refl → h }) m

  witness : ∀ {A : List Point} {P : Point → Set} → Any P A → Σ Point λ p → p ∈ A × P p
  witness (here h) = _ , here refl , h
  witness (there a) with witness a
  ... | p , m , h = p , there m , h

  sw? : ∀ A x → Dec (SW A x)
  sw? A x = any? (λ a → x ≟ₚ a) A
    ⊎? (any? (λ p → any? (λ q → seg? p q x) A) A
    ⊎? any? (λ p → any? (λ q → any? (λ r → tri? p q r) A) A) A)
    where
    tri? : ∀ p q r → Dec ((¬ orient p q r ≡ 0ℚ) × Bary p q r x)
    tri? p q r with orient p q r Q.≟ 0ℚ
    ... | yes z = no (λ { (nz , _) → nz z })
    ... | no nz with bary? p q r x nz
    ...   | yes b = yes (nz , b)
    ...   | no ¬b = no (λ { (_ , b) → ¬b b })

  sw→hull : ∀ {A x} → SW A x → InHull A x
  sw→hull (inj₁ x∈A) = hull-point x∈A
  sw→hull (inj₂ (inj₁ a)) with witness a
  ... | p , p∈A , b with witness b
  ...   | q , q∈A , s = hull-seg p∈A q∈A s
  sw→hull (inj₂ (inj₂ a)) with witness a
  ... | p , p∈A , b with witness b
  ...   | q , q∈A , c with witness c
  ...     | r , r∈A , (_ , α , β , γ , 0≤α , 0≤β , 0≤γ , s , e) =
    subst (InHull _) (sym e) (hull-tri p∈A q∈A r∈A 0≤α 0≤β 0≤γ s)

  one-pt : ∀ w p → w ≡ 1ℚ → add (scale w p) (0ℚ , 0ℚ) ≡ p
  one-pt w (p₁ , p₂) e = subst (λ z → add (scale z (p₁ , p₂)) (0ℚ , 0ℚ) ≡ (p₁ , p₂)) (sym e) (cong₂ _,_ (go p₁) (go p₂))
    where
    go : ∀ p → 1ℚ * p + 0ℚ ≡ p
    go = solve-∀

  two-pt : ∀ w₁ w₂ p q → w₁ + (w₂ + 0ℚ) ≡ 1ℚ →
    add (scale w₁ p) (add (scale w₂ q) (0ℚ , 0ℚ)) ≡ add p (scale w₂ (diff q p))
  two-pt w₁ w₂ (p₁ , p₂) (q₁ , q₂) s = cong₂ _,_ (go p₁ q₁) (go p₂ q₂)
    where
    h : w₁ ≡ 1ℚ - w₂
    h = trans (sym (back w₁ w₂)) (trans (cong (λ z → z - w₂) (trans (sym (pad w₁ w₂)) s)) refl)
      where
      pad : ∀ a b → a + (b + 0ℚ) ≡ a + b
      pad = solve-∀
      back : ∀ a b → (a + b) - b ≡ a
      back = solve-∀
    go : ∀ p q → w₁ * p + (w₂ * q + 0ℚ) ≡ p + w₂ * (q - p)
    go p q = trans (cong (λ z → z * p + (w₂ * q + 0ℚ)) h) (lem w₂ p q)
      where
      lem : ∀ w p q → (1ℚ - w) * p + (w * q + 0ℚ) ≡ p + w * (q - p)
      lem = solve-∀

  le1 : ∀ w₁ w₂ → 0ℚ ≤ w₁ → w₁ + (w₂ + 0ℚ) ≡ 1ℚ → w₂ ≤ 1ℚ
  le1 w₁ w₂ 0≤w₁ s = Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityʳ w₂)))
    (Q.≤-trans (Q.+-monoʳ-≤ w₂ 0≤w₁) (Q.≤-reflexive (trans (comm w₂ w₁) s)))
    where
    comm : ∀ a b → a + b ≡ b + (a + 0ℚ)
    comm = solve-∀

  hull→sw : ∀ {A x} → InHull A x → SW A x
  hull→sw {A} {x} h with caratheodory A x h
  ... | [] , [] , m1 , _ , _ = ⊥-elim (Q.<-irrefl m1 (Q.positive⁻¹ 1ℚ))
  ... | (w , p) ∷ [] , (_ , p∈A) ∷ [] , m1 , c , _ =
    inj₁ (subst (_∈ A) (sym (trans (sym c) (one-pt w p (trans (sym (Q.+-identityʳ w)) m1)))) p∈A)
  ... | (w₁ , p) ∷ (w₂ , q) ∷ [] , (0≤w₁ , p∈A) ∷ (0≤w₂ , q∈A) ∷ [] , m1 , c , _ =
    inj₂ (inj₁ (at p∈A (at q∈A (w₂ , 0≤w₂ , le1 w₁ w₂ 0≤w₁ m1 , trans (sym c) (two-pt w₁ w₂ p q m1)))))
  ... | (w₁ , p) ∷ (w₂ , q) ∷ (w₃ , r) ∷ [] , (0≤w₁ , p∈A) ∷ (0≤w₂ , q∈A) ∷ (0≤w₃ , r∈A) ∷ [] , m1 , c , nz =
    inj₂ (inj₂ (at p∈A (at q∈A (at r∈A (nz , w₁ , w₂ , w₃ , 0≤w₁ , 0≤w₂ , 0≤w₃ ,
      trans (cong (λ z → w₁ + (w₂ + z)) (sym (Q.+-identityʳ w₃))) m1 , trans (sym c) (cong₂ _,_ (pad w₁ w₂ w₃ (proj₁ p) (proj₁ q) (proj₁ r)) (pad w₁ w₂ w₃ (proj₂ p) (proj₂ q) (proj₂ r))))))))
    where
    pad : ∀ a b g p q r → a * p + (b * q + (g * r + 0ℚ)) ≡ a * p + (b * q + g * r)
    pad = solve-∀
  ... | _ ∷ _ ∷ _ ∷ _ ∷ _ , _ , _ , _ , ()

-- Decidable membership in the planar hull of a finite list.
dec : ∀ A x → Dec (InHull A x)
dec A x with sw? A x
... | yes s = yes (sw→hull s)
... | no ¬s = no (λ h → ¬s (hull→sw h))

-- Carathéodory reduction exposed: a hull point is a point, a segment point or
-- a nondegenerate-triangle point of A.
hull-small : ∀ {A x} → InHull A x → SW A x
hull-small = hull→sw
