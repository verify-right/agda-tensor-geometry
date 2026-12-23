{-# OPTIONS --safe --without-K #-}
-- Geometry of the cut of a point list along the line of an edge (p, q).
--
-- The cut uses the sign of the orientation, `edgeSign p q x = sign (orient p q x)`.
-- With Z⁺ = open⁺ Z ++ E (Arithmetic.PointCutTree) and E on the line, this module proves
--   side-⁺     conv Z⁺ ⊆ {0 ≤ orient p q}                (Arithmetic.HullHalfPlane.hull-left)
--   inside-⁺   conv Z⁺ ⊆ conv Z   if Z′ ⊆ conv Z and E ⊆ conv Z, where Z⁺ = open⁺ Z′ ++ E
--   hull-trans conv A ⊆ conv B if A ⊆ conv B
-- The one geometric statement not proved is `HalfHull`: conv Z ∩ {0 ≤ orient p q} ⊆ conv Z⁺,
-- which holds when E contains the endpoints of the chord conv Z ∩ line(p, q).
module Arithmetic.EdgeCutGeometry where

open import Arithmetic.ConvexCalculus using (module Calc)
open import Arithmetic.CutMasks using (Sign; ⊕; 0s; ⊖)
open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.HullHalfPlane using (hull-left)
open import Arithmetic.Orientation using (orient)
open import Arithmetic.PlanarHull using (InHull; hull-point)
open import Arithmetic.PlanarSeparationInstance using (hull→conv; conv→hull)
open import Arithmetic.PointCutTree using (ins; part; open⁺; PCut)
open import Arithmetic.WalkTelescope using (QPlane)
open import Arithmetic.Zonogon using (∈L)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁻; ∈-++⁺ˡ; ∈-++⁺ʳ)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product.Base using (_×_; _,_)
open import Data.Nat.Base using (s≤s; z≤n)
open import Data.List.Relation.Unary.All using (All; _∷_; [])
open import Data.Rational.Base using (ℚ; 0ℚ; _≤_; _<_)
import Data.Rational.Properties as Q
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.Definitions using (Tri; tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst)

open Calc QPlane using (Conv; conv-mono; conv-idem)

------------------------------------------------------------------------
-- Hulls.

-- conv A ⊆ conv B when A ⊆ conv B.
hull-trans : ∀ {A B x} → (∀ {y} → y ∈ A → InHull B y) → InHull A x → InHull B x
hull-trans f h = conv→hull (conv-idem (conv-mono (λ {y} m → hull→conv (f m)) (hull→conv h)))

hull-sub : ∀ {A B x} → (∀ {y} → y ∈ A → y ∈ B) → InHull A x → InHull B x
hull-sub f = hull-trans (λ m → hull-point (f m))

------------------------------------------------------------------------
-- The sign of a rational.

cls : ∀ {r} → Tri (0ℚ < r) (0ℚ ≡ r) (r < 0ℚ) → Sign
cls (tri< _ _ _) = ⊕
cls (tri≈ _ _ _) = 0s
cls (tri> _ _ _) = ⊖

sign-of : ℚ → Sign
sign-of r = cls (Q.<-cmp 0ℚ r)

private
  ⊕≢0s : ⊕ ≡ 0s → ⊥
  ⊕≢0s ()
  ⊕≢⊖ : ⊕ ≡ ⊖ → ⊥
  ⊕≢⊖ ()
  0s≢⊕ : 0s ≡ ⊕ → ⊥
  0s≢⊕ ()
  0s≢⊖ : 0s ≡ ⊖ → ⊥
  0s≢⊖ ()
  ⊖≢⊕ : ⊖ ≡ ⊕ → ⊥
  ⊖≢⊕ ()
  ⊖≢0s : ⊖ ≡ 0s → ⊥
  ⊖≢0s ()

module _ (r : ℚ) where
  private
    pos : ∀ t → cls t ≡ ⊕ → 0ℚ < r
    pos (tri< a _ _) _ = a
    pos (tri≈ _ _ _) ()
    pos (tri> _ _ _) ()

    zer : ∀ t → cls t ≡ 0s → 0ℚ ≡ r
    zer (tri< _ _ _) ()
    zer (tri≈ _ a _) _ = a
    zer (tri> _ _ _) ()

    neg : ∀ t → cls t ≡ ⊖ → r < 0ℚ
    neg (tri< _ _ _) ()
    neg (tri≈ _ _ _) ()
    neg (tri> _ _ a) _ = a

    pos′ : 0ℚ < r → ∀ t → cls t ≡ ⊕
    pos′ h (tri< _ _ _) = refl
    pos′ h (tri≈ ¬a _ _) = ⊥-elim (¬a h)
    pos′ h (tri> ¬a _ _) = ⊥-elim (¬a h)

    zer′ : 0ℚ ≡ r → ∀ t → cls t ≡ 0s
    zer′ h (tri< _ ¬b _) = ⊥-elim (¬b h)
    zer′ h (tri≈ _ _ _) = refl
    zer′ h (tri> _ ¬b _) = ⊥-elim (¬b h)

    neg′ : r < 0ℚ → ∀ t → cls t ≡ ⊖
    neg′ h (tri< _ _ ¬c) = ⊥-elim (¬c h)
    neg′ h (tri≈ _ _ ¬c) = ⊥-elim (¬c h)
    neg′ h (tri> _ _ _) = refl

  sign-⊕ : sign-of r ≡ ⊕ → 0ℚ < r
  sign-⊕ = pos (Q.<-cmp 0ℚ r)
  sign-0 : sign-of r ≡ 0s → 0ℚ ≡ r
  sign-0 = zer (Q.<-cmp 0ℚ r)
  sign-⊖ : sign-of r ≡ ⊖ → r < 0ℚ
  sign-⊖ = neg (Q.<-cmp 0ℚ r)
  ⊕-sign : 0ℚ < r → sign-of r ≡ ⊕
  ⊕-sign h = pos′ h (Q.<-cmp 0ℚ r)
  0-sign : 0ℚ ≡ r → sign-of r ≡ 0s
  0-sign h = zer′ h (Q.<-cmp 0ℚ r)
  ⊖-sign : r < 0ℚ → sign-of r ≡ ⊖
  ⊖-sign h = neg′ h (Q.<-cmp 0ℚ r)

------------------------------------------------------------------------
-- Membership in the parts of a list.

private
  ins-∈ : ∀ s t {x y : Point} {r} → x ∈ ins s t y r → (x ≡ y × t ≡ s) ⊎ x ∈ r
  ins-∈ ⊕ ⊕ (here e) = inj₁ (e , refl)
  ins-∈ ⊕ ⊕ (there m) = inj₂ m
  ins-∈ 0s 0s (here e) = inj₁ (e , refl)
  ins-∈ 0s 0s (there m) = inj₂ m
  ins-∈ ⊖ ⊖ (here e) = inj₁ (e , refl)
  ins-∈ ⊖ ⊖ (there m) = inj₂ m
  ins-∈ ⊕ 0s m = inj₂ m
  ins-∈ ⊕ ⊖ m = inj₂ m
  ins-∈ 0s ⊕ m = inj₂ m
  ins-∈ 0s ⊖ m = inj₂ m
  ins-∈ ⊖ ⊕ m = inj₂ m
  ins-∈ ⊖ 0s m = inj₂ m

-- The parts of a list are sublists of the right sign.
part-sound : ∀ s (sg : Point → Sign) (L : List Point) {x} → x ∈ part s sg L → x ∈ L × sg x ≡ s
part-sound s sg [] ()
part-sound s sg (y ∷ L) {x} m = step (ins-∈ s (sg y) m)
  where
  step : (x ≡ y × sg y ≡ s) ⊎ x ∈ part s sg L → x ∈ (y ∷ L) × sg x ≡ s
  step (inj₁ (refl , e)) = here refl , e
  step (inj₂ m′) = let a , b = part-sound s sg L m′ in there a , b

------------------------------------------------------------------------
-- The cut along the line of (p, q).

edgeSign : Point → Point → Point → Sign
edgeSign p q x = sign-of (orient p q x)

module Cut (p q : Point) where
  private sg = edgeSign p q

  -- The generators of Z⁺ = open⁺ Z′ ++ E lie in the half-plane when E is on the line.
  side-⁺ : ∀ {L E : List Point} → (∀ {y} → y ∈ E → 0ℚ ≤ orient p q y) → ∀ {x} →
    InHull (open⁺ sg L ++ E) x → 0ℚ ≤ orient p q x
  side-⁺ {L} {E} hE = hull-left p q gen
    where
    gen : ∀ {a} → a ∈ (open⁺ sg L ++ E) → 0ℚ ≤ orient p q a
    gen {a} m = from (∈-++⁻ (open⁺ sg L) m)
      where
      from : a ∈ open⁺ sg L ⊎ a ∈ E → 0ℚ ≤ orient p q a
      from (inj₁ o) = Q.<⇒≤ (sign-⊕ (orient p q a) (sign-of-part o))
        where
        sign-of-part : a ∈ open⁺ sg L → sign-of (orient p q a) ≡ ⊕
        sign-of-part o′ = let _ , e = part-sound ⊕ sg L o′ in e
      from (inj₂ e) = hE e

  -- The generators of Z⁺ are in conv Z, hence conv Z⁺ ⊆ conv Z.
  inside-⁺ : ∀ {Z L E : List Point} → (∀ {y} → y ∈ L → InHull Z y) → (∀ {y} → y ∈ E → InHull Z y) →
    ∀ {x} → InHull (open⁺ sg L ++ E) x → InHull Z x
  inside-⁺ {Z} {L} {E} hL hE = hull-trans gen
    where
    gen : ∀ {a} → a ∈ (open⁺ sg L ++ E) → InHull Z a
    gen {a} m = from (∈-++⁻ (open⁺ sg L) m)
      where
      from : a ∈ open⁺ sg L ⊎ a ∈ E → InHull Z a
      from (inj₁ o) = hL (let b , _ = part-sound ⊕ sg L o in b)
      from (inj₂ e) = hE e

  -- The statement that remains: the closed positive part of conv L lies in conv Z⁺.
  HalfHull : List Point → List Point → Set
  HalfHull L E = ∀ {x} → InHull L x → 0ℚ ≤ orient p q x → InHull (open⁺ sg L ++ E) x

------------------------------------------------------------------------
-- The seam of the cut: the crossings of the line with conv Z.

-- Data of the cut of Z along the line of (p, q) with seam E = [x₁, x₂].
--   x₁, x₂ lie on the line and in conv Z (Arithmetic.CutCrossHull), and differ;
--   half    conv (Z ++ E) ∩ {0 ≤ orient p q} ⊆ conv (open⁺ (Z ++ E) ++ E)
--           (true when conv Z ∩ line ⊆ conv E; proved in Arithmetic.EdgeCutHalf.half-of-LH).
record Crossings (p q : Point) (Z : List Point) : Set where
  field
    x₁ x₂ : Point
    on₁ : orient p q x₁ ≡ 0ℚ
    on₂ : orient p q x₂ ≡ 0ℚ
    in₁ : InHull Z x₁
    in₂ : InHull Z x₂
    x₁≢x₂ : x₁ ≡ x₂ → ⊥
    half : Cut.HalfHull p q (Z ++ x₁ ∷ x₂ ∷ []) (x₁ ∷ x₂ ∷ [])

  E : List Point
  E = x₁ ∷ x₂ ∷ []

-- The point cut of Z ++ E along the line, given points of Z strictly on both sides.
mk-cut : ∀ {p q Z} (cr : Crossings p q Z) {a b} → a ∈ Z → 0ℚ < orient p q a →
  b ∈ Z → orient p q b < 0ℚ → PCut (Z ++ Crossings.E cr)
mk-cut {p} {q} {Z} cr {a} {b} a∈ a⁺ b∈ b⁻ = record
  { sg = edgeSign p q
  ; E = E
  ; E≤2 = s≤s (s≤s z≤n)
  ; E-line = 0-sign _ (sym on₁) ∷ 0-sign _ (sym on₂) ∷ []
  ; p = x₁
  ; q = x₂
  ; p≢q = x₁≢x₂
  ; p∈ = ∈-++⁺ʳ Z (here refl)
  ; q∈ = ∈-++⁺ʳ Z (there (here refl))
  ; p-line = 0-sign _ (sym on₁)
  ; q-line = 0-sign _ (sym on₂)
  ; a = a
  ; b = b
  ; a∈ = ∈-++⁺ˡ a∈
  ; b∈ = ∈-++⁺ˡ b∈
  ; a⁺ = ⊕-sign _ a⁺
  ; b⁻ = ⊖-sign _ b⁻
  }
  where open Crossings cr
