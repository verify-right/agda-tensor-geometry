{-# OPTIONS --safe --without-K #-}
-- The chord of a cut of an angle-sorted polygon points along (u₂, −u₁).
--
-- Let D ++ U be the closed edge walk of a convex polygon with ⟨u,·⟩ ≤ 0 on D and
-- ≥ 0 on U, both blocks angle-sorted (Arithmetic.ClipRotateSorted), and let
-- X cut it by ⟨u,·⟩ ≥ c (Arithmetic.ClipDecomp) along the exit edge ed. Put
-- h = ⟨(u₂,−u₁), Σ run⟩ (Arithmetic.ClipChordPosition.along).
--
-- Theorem `chord-side`. 0 ≤ h.
--
-- Proof. Put g y = cross ed y. Starting at ed, the closed walk lists the edges
-- as ed, D₃′ (the rest of D), U, D₁ (the start of D). Then g ≥ 0 on D₃′ because
-- D is sorted, g ≤ 0 on D₁ for the same reason, and no x before y in U has
-- g x < 0 < g y (`u-pattern`). Hence no negative g precedes a positive g on the
-- whole cyclic list, and since it sums to 0 every prefix has g-sum ≥ 0
-- (`prefix`). The prefixes ed ∷ M and ed ∷ M ++ ed′ ∷ [] give g(Σ(ed ∷ M)) ≥ 0
-- and g(Σ(ed ∷ M) + ed′) ≥ 0, so g(Σ run) = (1−s) g(ed + ΣM) + s g(ed + ΣM + ed′)
-- ≥ 0, where ed + ΣM is the displacement from q to r. Finally
-- ⟨u,u⟩ g(Σ run) = −h ⟨u,ed⟩ with ⟨u,ed⟩ < 0 (Arithmetic.ClipChordPosition.cross-identity).
--
-- `u-pattern` is the Plücker identity
--     cross x y ⟨u,ed⟩ + cross y ed ⟨u,x⟩ + cross ed x ⟨u,y⟩ = 0.
-- For rising x, y with cross x y ≥ 0, g x < 0 < g y, all three terms are ≤ 0,
-- so ⟨u,x⟩ = ⟨u,y⟩ = 0. Both are then parallel to (u₂,−u₁), g has the sign of
-- ⟨(u₂,−u₁),·⟩ there, and `UOrd` (Arithmetic.ClipZeroOrder) excludes the pair.
module Arithmetic.ClipChordSide where

open import Arithmetic.ClipChordPosition using (along; cross-identity; cut-norm-pos; chord-perp)
open import Arithmetic.ClipDecomp using (Cut)
open import Arithmetic.ClipPerimeter using (run)
open import Arithmetic.ClipExit using (dot-add)
open import Arithmetic.ClipWalk using (walk-total; walk-unique; start∈)
open import Arithmetic.ClipZeroOrder using (vd; UOrd; DOrd)
open import Arithmetic.ConvexSplit using (Point; add; scale)
open import Arithmetic.PolygonPerimeter using (sumV; sumV-++)
open import Arithmetic.ProjectionChain using (Vec; dot; cross; Sorted)
import Arithmetic.ProjectionChain as PC
import Data.List.Relation.Unary.AllPairs as APP
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Properties using (++-assoc; ∷-injective)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All as All
import Data.List.Relation.Unary.All.Properties as All
open import Data.List.Relation.Unary.AllPairs using (AllPairs; []; _∷_)
import Data.List.Relation.Unary.AllPairs.Properties as AP
open import Data.Product.Base using (_×_; _,_; ∃; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _-_; _*_; -_; _≤_; _<_; nonNegative; nonPositive; positive; negative)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst; subst₂)
open import Relation.Nullary.Decidable using (yes; no)

------------------------------------------------------------------------
-- Splitting an equation of lists

split-at : ∀ {A : Set} (xs ys as bs : List A) {z} → xs ++ ys ≡ as ++ z ∷ bs →
  (∃ λ xs′ → xs ≡ as ++ z ∷ xs′ × bs ≡ xs′ ++ ys) ⊎ (∃ λ ys′ → as ≡ xs ++ ys′ × ys ≡ ys′ ++ z ∷ bs)
split-at [] ys as bs eq = inj₂ (as , refl , eq)
split-at (x ∷ xs) ys [] bs refl = inj₁ (xs , refl , refl)
split-at (x ∷ xs) ys (a ∷ as) bs eq with ∷-injective eq
... | refl , eq′ with split-at xs ys as bs eq′
...   | inj₁ (xs′ , e₁ , e₂) = inj₁ (xs′ , cong (x ∷_) e₁ , e₂)
...   | inj₂ (ys′ , e₁ , e₂) = inj₂ (ys′ , cong (x ∷_) e₁ , e₂)

------------------------------------------------------------------------
-- Sign arithmetic

private
  nn* : ∀ {a b} → 0ℚ ≤ a → 0ℚ ≤ b → 0ℚ ≤ a * b
  nn* {a} {b} ha hb = Q.nonNegative⁻¹ (a * b) {{Q.nonNeg*nonNeg⇒nonNeg a {{nonNegative ha}} b {{nonNegative hb}}}}

  np* : ∀ {a b} → 0ℚ ≤ a → b ≤ 0ℚ → a * b ≤ 0ℚ
  np* {a} {b} ha hb = Q.nonPositive⁻¹ (a * b) {{Q.nonNeg*nonPos⇒nonPos a {{nonNegative ha}} b {{nonPositive hb}}}}

  pn* : ∀ {a b} → a ≤ 0ℚ → 0ℚ ≤ b → a * b ≤ 0ℚ
  pn* {a} {b} ha hb = subst (_≤ 0ℚ) (Q.*-comm b a) (np* hb ha)

  neg-inv : ∀ a → - (- a) ≡ a
  neg-inv = solve-∀

  nonneg : ∀ {a} → a ≤ 0ℚ → 0ℚ ≤ - a
  nonneg ha = Q.neg-antimono-≤ ha

  -- b ≠ 0 and a < 0 with a * b = 0.
  neg-zero-factor : ∀ {a b} → a < 0ℚ → a * b ≡ 0ℚ → b ≡ 0ℚ
  neg-zero-factor {a} {b} a<0 p with Q.<-cmp b 0ℚ
  ... | tri< b<0 _ _ = ⊥-elim (Q.<-irrefl (sym p) (Q.positive⁻¹ (a * b) {{Q.neg*neg⇒pos a {{negative a<0}} b {{negative b<0}}}}))
  ... | tri≈ _ eq _ = eq
  ... | tri> _ _ 0<b = ⊥-elim (Q.<-irrefl p (Q.negative⁻¹ (a * b) {{Q.neg*pos⇒neg a {{negative a<0}} b {{positive 0<b}}}}))

  pos*pos : ∀ {a b} → 0ℚ < a → 0ℚ < b → 0ℚ < a * b
  pos*pos {a} {b} ha hb = Q.positive⁻¹ (a * b) {{Q.pos*pos⇒pos a {{positive ha}} b {{positive hb}}}}

  pos*neg : ∀ {a b} → 0ℚ < a → b < 0ℚ → a * b < 0ℚ
  pos*neg {a} {b} ha hb = Q.negative⁻¹ (a * b) {{Q.pos*neg⇒neg a {{positive ha}} b {{negative hb}}}}

  -- a ≤ 0, c ≤ 0, a + b + c = 0 give 0 ≤ b.
  mid≥0 : ∀ {a b c} → a ≤ 0ℚ → c ≤ 0ℚ → a + b + c ≡ 0ℚ → 0ℚ ≤ b
  mid≥0 {a} {b} {c} ha hc e =
    subst (0ℚ ≤_) (lem b) (subst (_≤ (0ℚ + b) + 0ℚ) e (Q.+-mono-≤ (Q.+-mono-≤ ha (Q.≤-refl {b})) hc))
    where
    lem : ∀ b → (0ℚ + b) + 0ℚ ≡ b
    lem = solve-∀

  -- a ≤ 0, b ≤ 0, a + b + c = 0 give 0 ≤ c.
  last≥0 : ∀ {a b c} → a ≤ 0ℚ → b ≤ 0ℚ → a + b + c ≡ 0ℚ → 0ℚ ≤ c
  last≥0 {a} {b} {c} ha hb e =
    subst (0ℚ ≤_) (lem c) (subst (_≤ (0ℚ + 0ℚ) + c) e (Q.+-mono-≤ (Q.+-mono-≤ ha hb) (Q.≤-refl {c})))
    where
    lem : ∀ c → (0ℚ + 0ℚ) + c ≡ c
    lem = solve-∀

  pluecker : ∀ x₁ x₂ y₁ y₂ a₁ a₂ u₁ u₂ →
    (x₁ * y₂ - x₂ * y₁) * (u₁ * a₁ + u₂ * a₂) + (y₁ * a₂ - y₂ * a₁) * (u₁ * x₁ + u₂ * x₂)
      + (a₁ * x₂ - a₂ * x₁) * (u₁ * y₁ + u₂ * y₂) ≡ 0ℚ
  pluecker = solve-∀

  ident3 : ∀ u₁ u₂ a₁ a₂ x₁ x₂ →
    (u₁ * u₁ + u₂ * u₂) * (a₁ * x₂ - a₂ * x₁)
      ≡ (u₁ * x₁ + u₂ * x₂) * (a₁ * u₂ - a₂ * u₁) + (u₂ * x₁ - u₁ * x₂) * (- (u₁ * a₁ + u₂ * a₂))
  ident3 = solve-∀

  swap-cross : ∀ y₁ y₂ a₁ a₂ → y₁ * a₂ - y₂ * a₁ ≡ - (a₁ * y₂ - a₂ * y₁)
  swap-cross = solve-∀

  zl : ∀ k w → 0ℚ * k + w ≡ w
  zl = solve-∀

  nonpos : ∀ {a} → 0ℚ ≤ a → - a ≤ 0ℚ
  nonpos ha = Q.neg-antimono-≤ ha

  neg< : ∀ {a} → 0ℚ < a → - a < 0ℚ
  neg< ha = Q.neg-antimono-< ha

  -- For ⟨u,x⟩ = 0 the sign of cross ed x is that of ⟨(u₂,−u₁),x⟩ when ⟨u,ed⟩ < 0.
  sgn : ∀ u₁ u₂ a₁ a₂ x₁ x₂ → 0ℚ < u₁ * u₁ + u₂ * u₂ → u₁ * a₁ + u₂ * a₂ < 0ℚ →
    u₁ * x₁ + u₂ * x₂ ≡ 0ℚ →
    (a₁ * x₂ - a₂ * x₁ < 0ℚ → u₂ * x₁ - u₁ * x₂ < 0ℚ) × (0ℚ < a₁ * x₂ - a₂ * x₁ → 0ℚ < u₂ * x₁ - u₁ * x₂)
  sgn u₁ u₂ a₁ a₂ x₁ x₂ 0<n d<0 dx = neg , pos
    where
    w = - (u₁ * a₁ + u₂ * a₂)
    0<w : 0ℚ < w
    0<w = Q.neg-antimono-< d<0
    E : (u₁ * u₁ + u₂ * u₂) * (a₁ * x₂ - a₂ * x₁) ≡ (u₂ * x₁ - u₁ * x₂) * w
    E = trans (ident3 u₁ u₂ a₁ a₂ x₁ x₂) (trans (cong (λ z → z * (a₁ * u₂ - a₂ * u₁) + (u₂ * x₁ - u₁ * x₂) * w) dx)
          (zl (a₁ * u₂ - a₂ * u₁) ((u₂ * x₁ - u₁ * x₂) * w)))
    neg : a₁ * x₂ - a₂ * x₁ < 0ℚ → u₂ * x₁ - u₁ * x₂ < 0ℚ
    neg g<0 with Q.<-cmp (u₂ * x₁ - u₁ * x₂) 0ℚ
    ... | tri< v<0 _ _ = v<0
    ... | tri≈ _ v≡0 _ = ⊥-elim (Q.<-irrefl (trans E (trans (cong (_* w) v≡0) (Q.*-zeroˡ w)))
                                   (pos*neg 0<n g<0))
    ... | tri> _ _ 0<v = ⊥-elim (Q.<-asym (subst (_< 0ℚ) E (pos*neg 0<n g<0)) (pos*pos 0<v 0<w))
    pos : 0ℚ < a₁ * x₂ - a₂ * x₁ → 0ℚ < u₂ * x₁ - u₁ * x₂
    pos 0<g with Q.<-cmp (u₂ * x₁ - u₁ * x₂) 0ℚ
    ... | tri> _ _ 0<v = 0<v
    ... | tri≈ _ v≡0 _ = ⊥-elim (Q.<-irrefl (sym (trans E (trans (cong (_* w) v≡0) (Q.*-zeroˡ w))))
                                   (pos*pos 0<n 0<g))
    ... | tri< v<0 _ _ = ⊥-elim (Q.<-asym (subst (0ℚ <_) E (pos*pos 0<n 0<g)) (pos*neg′ v<0 0<w))
      where
      pos*neg′ : ∀ {a b} → a < 0ℚ → 0ℚ < b → a * b < 0ℚ
      pos*neg′ {a} {b} ha hb = Q.negative⁻¹ (a * b) {{Q.neg*pos⇒neg a {{negative ha}} b {{positive hb}}}}

------------------------------------------------------------------------
-- No negative before a positive among the rising edges

NBP : Vec → Vec → Vec → Set
NBP a x y = cross a x < 0ℚ → 0ℚ < cross a y → ⊥

-- Theorem. Rising, angle-sorted edges x before y, with the parallel ones
-- ordered by `UOrd`, never have cross ed x < 0 < cross ed y.
u-pattern : ∀ u ed x y → 0ℚ < dot u u → dot u ed < 0ℚ → 0ℚ ≤ dot u x → 0ℚ ≤ dot u y →
  Sorted x y → UOrd u x y → NBP ed x y
u-pattern (u₁ , u₂) (a₁ , a₂) (x₁ , x₂) (y₁ , y₂) 0<n d<0 rx ry sxy ord gx gy =
  ord dx dy (proj₁ (sgn u₁ u₂ a₁ a₂ x₁ x₂ 0<n d<0 dx) gx) (proj₂ (sgn u₁ u₂ a₁ a₂ y₁ y₂ 0<n d<0 dy) gy)
  where
  T1 T2 T3 : ℚ
  T1 = cross (x₁ , x₂) (y₁ , y₂) * dot (u₁ , u₂) (a₁ , a₂)
  T2 = (y₁ * a₂ - y₂ * a₁) * dot (u₁ , u₂) (x₁ , x₂)
  T3 = (a₁ * x₂ - a₂ * x₁) * dot (u₁ , u₂) (y₁ , y₂)
  t1 : T1 ≤ 0ℚ
  t1 = np* sxy (Q.<⇒≤ d<0)
  cy : y₁ * a₂ - y₂ * a₁ ≤ 0ℚ
  cy = subst (_≤ 0ℚ) (sym (swap-cross y₁ y₂ a₁ a₂)) (nonpos (Q.<⇒≤ gy))
  cy< : y₁ * a₂ - y₂ * a₁ < 0ℚ
  cy< = subst (_< 0ℚ) (sym (swap-cross y₁ y₂ a₁ a₂)) (neg< gy)
  t2 : T2 ≤ 0ℚ
  t2 = pn* cy rx
  t3 : T3 ≤ 0ℚ
  t3 = pn* (Q.<⇒≤ gx) ry
  tot : T1 + T2 + T3 ≡ 0ℚ
  tot = pluecker x₁ x₂ y₁ y₂ a₁ a₂ u₁ u₂
  t2≡0 : T2 ≡ 0ℚ
  t2≡0 = Q.≤-antisym t2 (mid≥0 t1 t3 tot)
  t3≡0 : T3 ≡ 0ℚ
  t3≡0 = Q.≤-antisym t3 (last≥0 t1 t2 tot)
  dx : u₁ * x₁ + u₂ * x₂ ≡ 0ℚ
  dx = neg-zero-factor cy< t2≡0
  dy : u₁ * y₁ + u₂ * y₂ ≡ 0ℚ
  dy = neg-zero-factor gx t3≡0

------------------------------------------------------------------------
-- Prefix sums

gs : Vec → List Vec → ℚ
gs a [] = 0ℚ
gs a (y ∷ ys) = cross a y + gs a ys

private
  cross-add : ∀ a y s → cross a (add y s) ≡ cross a y + cross a s
  cross-add (a₁ , a₂) (y₁ , y₂) (s₁ , s₂) = solve y₁ y₂ s₁ s₂ a₁ a₂
    where
    solve : ∀ y₁ y₂ s₁ s₂ a₁ a₂ → a₁ * (y₂ + s₂) - a₂ * (y₁ + s₁) ≡ (a₁ * y₂ - a₂ * y₁) + (a₁ * s₂ - a₂ * s₁)
    solve = solve-∀

  cross-zero : ∀ a → cross a (0ℚ , 0ℚ) ≡ 0ℚ
  cross-zero (a₁ , a₂) = lem a₁ a₂
    where
    lem : ∀ a₁ a₂ → a₁ * 0ℚ - a₂ * 0ℚ ≡ 0ℚ
    lem = solve-∀

  cross-scale : ∀ a k w → cross a (scale k w) ≡ k * cross a w
  cross-scale (a₁ , a₂) k (w₁ , w₂) = lem a₁ a₂ k w₁ w₂
    where
    lem : ∀ a₁ a₂ k w₁ w₂ → a₁ * (k * w₂) - a₂ * (k * w₁) ≡ k * (a₁ * w₂ - a₂ * w₁)
    lem = solve-∀

  cross-self : ∀ a → cross a a ≡ 0ℚ
  cross-self (a₁ , a₂) = lem a₁ a₂
    where
    lem : ∀ a₁ a₂ → a₁ * a₂ - a₂ * a₁ ≡ 0ℚ
    lem = solve-∀

gs-sumV : ∀ a ys → cross a (sumV ys) ≡ gs a ys
gs-sumV a [] = cross-zero a
gs-sumV a (y ∷ ys) = trans (cross-add a y (sumV ys)) (cong (cross a y +_) (gs-sumV a ys))

gs-++ : ∀ a xs ys → gs a (xs ++ ys) ≡ gs a xs + gs a ys
gs-++ a [] ys = sym (Q.+-identityˡ (gs a ys))
gs-++ a (x ∷ xs) ys = trans (cong (cross a x +_) (gs-++ a xs ys)) (sym (Q.+-assoc (cross a x) (gs a xs) (gs a ys)))

private
  gs-nonneg : ∀ a L → All (λ x → 0ℚ ≤ cross a x) L → 0ℚ ≤ gs a L
  gs-nonneg a [] [] = Q.≤-refl
  gs-nonneg a (x ∷ L) (p ∷ ps) = Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityˡ 0ℚ))) (Q.+-mono-≤ p (gs-nonneg a L ps))

  gs-nonpos : ∀ a L → All (λ x → cross a x ≤ 0ℚ) L → gs a L ≤ 0ℚ
  gs-nonpos a [] [] = Q.≤-refl
  gs-nonpos a (x ∷ L) (p ∷ ps) = Q.≤-trans (Q.+-mono-≤ p (gs-nonpos a L ps)) (Q.≤-reflexive (Q.+-identityˡ 0ℚ))

  either : ∀ a A B → AllPairs (NBP a) (A ++ B) →
    All (λ x → 0ℚ ≤ cross a x) A ⊎ All (λ y → cross a y ≤ 0ℚ) B
  either a [] B ap = inj₁ []
  either a (x ∷ A) B (px ∷ ap) with 0ℚ Q.≤? cross a x
  ... | yes 0≤gx with either a A B ap
  ...   | inj₁ h = inj₁ (0≤gx ∷ h)
  ...   | inj₂ h = inj₂ h
  either a (x ∷ A) B (px ∷ ap) | no ¬0≤gx = inj₂ (All.++⁻ʳ A
    (All.map {P = NBP a x} {Q = λ y → cross a y ≤ 0ℚ}
      (λ {y} f → Q.≮⇒≥ (λ 0<gy → f (Q.≰⇒> ¬0≤gx) 0<gy)) px))

-- Theorem. If no negative g-value precedes a positive one and the g-sum of the
-- whole list is 0, every prefix has g-sum ≥ 0.
prefix : ∀ a A B → AllPairs (NBP a) (A ++ B) → gs a (A ++ B) ≡ 0ℚ → 0ℚ ≤ gs a A
prefix a A B ap tot with either a A B ap
... | inj₁ h = gs-nonneg a A h
... | inj₂ h = subst (0ℚ ≤_) (sym (from-sum (gs a A) (gs a B) (trans (sym (gs-++ a A B)) tot)))
                 (Q.neg-antimono-≤ (gs-nonpos a B h))
  where
  from-sum : ∀ a b → a + b ≡ 0ℚ → a ≡ - b
  from-sum a b h = trans (lem a b) (trans (cong (_+ (- b)) h) (Q.+-identityˡ (- b)))
    where
    lem : ∀ a b → a ≡ (a + b) + (- b)
    lem = solve-∀

------------------------------------------------------------------------
-- Helpers for the main theorem

private
  ap-cat⁻ : ∀ {R : Vec → Vec → Set} xs ys → AllPairs R (xs ++ ys) →
    AllPairs R xs × AllPairs R ys × All (λ x → All (R x) ys) xs
  ap-cat⁻ [] ys h = [] , h , []
  ap-cat⁻ (x ∷ xs) ys (px ∷ h) with ap-cat⁻ xs ys h
  ... | a , b , c = All.++⁻ˡ xs px ∷ a , b , All.++⁻ʳ xs px ∷ c

  zipW : ∀ u ed x → 0ℚ < dot u u → dot u ed < 0ℚ → 0ℚ ≤ dot u x → ∀ L →
    All (λ e → 0ℚ ≤ dot u e) L → All (Sorted x) L → All (UOrd u x) L → All (NBP ed x) L
  zipW u ed x n d rx [] [] [] [] = []
  zipW u ed x n d rx (y ∷ L) (ry ∷ rs) (sy ∷ ss) (oy ∷ os) =
    u-pattern u ed x y n d rx ry sy oy ∷ zipW u ed x n d rx L rs ss os

  u-ap : ∀ u ed → 0ℚ < dot u u → dot u ed < 0ℚ → ∀ L → All (λ e → 0ℚ ≤ dot u e) L →
    AllPairs Sorted L → AllPairs (UOrd u) L → AllPairs (NBP ed) L
  u-ap u ed n d [] [] [] [] = []
  u-ap u ed n d (x ∷ L) (rx ∷ rs) (sx ∷ ss) (ox ∷ os) = zipW u ed x n d rx L rs sx ox ∷ u-ap u ed n d L rs ss os

  np-ge : ∀ a L → All (λ x → 0ℚ ≤ cross a x) L → AllPairs (NBP a) L
  np-ge a [] [] = []
  np-ge a (x ∷ L) (h ∷ hs) = All.universal {P = NBP a x} (λ y neg _ → Q.≤⇒≯ h neg) L ∷ np-ge a L hs

  np-le : ∀ a L → All (λ y → cross a y ≤ 0ℚ) L → AllPairs (NBP a) L
  np-le a [] [] = []
  np-le a (x ∷ L) (h ∷ hs) = All.map {P = λ y → cross a y ≤ 0ℚ} {Q = NBP a x} (λ {y} k neg pos → Q.≤⇒≯ k pos) hs ∷ np-le a L hs

  rev : ∀ y a → 0ℚ ≤ cross y a → cross a y ≤ 0ℚ
  rev (y₁ , y₂) (a₁ , a₂) h = flip≤ (subst (0ℚ ≤_) (swap-cross y₁ y₂ a₁ a₂) h)
    where
    flip≤ : ∀ {a} → 0ℚ ≤ - a → a ≤ 0ℚ
    flip≤ {a} k = subst (_≤ 0ℚ) (neg-inv a) (Q.neg-antimono-≤ k)

  step⁻ : ∀ a b c → a + b < c → c ≤ a → b < 0ℚ
  step⁻ a b c h k = subst (b <_) (Q.+-inverseʳ a) (subst (_< a + (- a)) (lemL a b) (Q.<-≤-trans s1 s2))
    where
    s1 : (a + b) + (- a) < c + (- a)
    s1 = Q.+-mono-<-≤ h (Q.≤-refl { - a })
    s2 : c + (- a) ≤ a + (- a)
    s2 = Q.+-mono-≤ k (Q.≤-refl { - a })
    lemL : ∀ a b → (a + b) + (- a) ≡ b
    lemL = solve-∀

  step⁺ : ∀ a b c → a < c → c ≤ a + b → 0ℚ < b
  step⁺ a b c h k = subst (_< b) (Q.+-inverseʳ a) (subst (a + (- a) <_) (lemL a b) (Q.<-≤-trans s1 s2))
    where
    s1 : a + (- a) < c + (- a)
    s1 = Q.+-mono-<-≤ h (Q.≤-refl { - a })
    s2 : c + (- a) ≤ (a + b) + (- a)
    s2 = Q.+-mono-≤ k (Q.≤-refl { - a })
    lemL : ∀ a b → (a + b) + (- a) ≡ b
    lemL = solve-∀

  neg-div : ∀ {a b} → a < 0ℚ → a * b ≤ 0ℚ → 0ℚ ≤ b
  neg-div {a} {b} a<0 h with Q.<-cmp b 0ℚ
  ... | tri< b<0 _ _ = ⊥-elim (Q.≤⇒≯ h
        (Q.positive⁻¹ (a * b) {{Q.neg*neg⇒pos a {{negative a<0}} b {{negative b<0}}}}))
  ... | tri≈ _ eq _ = Q.≤-reflexive (sym eq)
  ... | tri> _ _ gt = Q.<⇒≤ gt

  closure₁ : ∀ p a e m e′ b → p ≡ ((((p + a) + e) + m) + e′) + b → (e + m) + (e′ + (b + a)) ≡ 0ℚ
  closure₁ p a e m e′ b h = trans (lemS p S) (trans (cong (λ z → z + (- p)) eqS) (Q.+-inverseʳ p))
    where
    S = (e + m) + (e′ + (b + a))
    eqS : p + S ≡ p
    eqS = trans (idS p a e m e′ b) (sym h)
      where
      idS : ∀ p a e m e′ b → p + ((e + m) + (e′ + (b + a))) ≡ ((((p + a) + e) + m) + e′) + b
      idS = solve-∀
    lemS : ∀ p S → S ≡ (p + S) + (- p)
    lemS = solve-∀

  closure : ∀ p a e m e′ b → p ≡ add (add (add (add (add p a) e) m) e′) b →
    add (add e m) (add e′ (add b a)) ≡ (0ℚ , 0ℚ)
  closure (p₁ , p₂) (a₁ , a₂) (e₁ , e₂) (m₁ , m₂) (f₁ , f₂) (b₁ , b₂) h =
    cong₂ _,_ (closure₁ p₁ a₁ e₁ m₁ f₁ b₁ (cong proj₁ h)) (closure₁ p₂ a₂ e₂ m₂ f₂ b₂ (cong proj₂ h))

  1-s≥0 : ∀ {s} → s ≤ 1ℚ → 0ℚ ≤ 1ℚ - s
  1-s≥0 {s} h = subst (_≤ 1ℚ - s) (Q.+-inverseʳ s) (Q.+-mono-≤ h (Q.≤-refl { - s }))

  nn+ : ∀ {a b} → 0ℚ ≤ a → 0ℚ ≤ b → 0ℚ ≤ a + b
  nn+ ha hb = Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityˡ 0ℚ))) (Q.+-mono-≤ ha hb)

  convex : ∀ s G k → 0ℚ ≤ s → s ≤ 1ℚ → 0ℚ ≤ G → 0ℚ ≤ G + k → 0ℚ ≤ G + s * k
  convex s G k 0≤s s≤1 g1 g2 = subst (0ℚ ≤_) (sym (lem s G k)) (nn+ (nn* (1-s≥0 s≤1) g1) (nn* 0≤s g2))
    where
    lem : ∀ s G k → G + s * k ≡ (1ℚ - s) * G + s * (G + k)
    lem = solve-∀

  -- The sum of the cut-off run, seen through g.
  run-cross : ∀ ed M ed′ t s → cross ed (sumV (scale (1ℚ - t) ed ∷ M ++ scale s ed′ ∷ [])) ≡ gs ed M + s * cross ed ed′
  run-cross ed M ed′ t s =
    trans (cross-add ed (scale (1ℚ - t) ed) (sumV (M ++ scale s ed′ ∷ [])))
    (trans (cong₂ _+_ (trans (cross-scale ed (1ℚ - t) ed) (trans (cong ((1ℚ - t) *_) (cross-self ed)) (Q.*-zeroʳ (1ℚ - t))))
                      (trans (cong (cross ed) (sumV-++ M (scale s ed′ ∷ [])))
                      (trans (cross-add ed (sumV M) (add (scale s ed′) (0ℚ , 0ℚ)))
                      (cong₂ _+_ (gs-sumV ed M)
                        (trans (cross-add ed (scale s ed′) (0ℚ , 0ℚ))
                          (trans (cong₂ _+_ (cross-scale ed s ed′) (cross-zero ed)) (Q.+-identityʳ _)))))))
    (Q.+-identityˡ _))

------------------------------------------------------------------------
-- The cyclic edge list of a cut

-- The exit edge falls and the entry edge rises.
exit-neg : ∀ {u c p₀ D U} (X : Cut u c p₀ D U) → dot u (Cut.ed X) < 0ℚ
exit-neg {u} {c} X = step⁻ (dot u q) (dot u ed) c
    (subst (_< c) (dot-add u q ed) (mid-out (start∈ (add q ed) (D₃ ++ U₁)))) q-in
  where open Cut X

entry-pos : ∀ {u c p₀ D U} (X : Cut u c p₀ D U) → 0ℚ < dot u (Cut.ed′ X)
entry-pos {u} {c} X = step⁺ (dot u r) (dot u ed′) c r-out (subst (c ≤_) (dot-add u r ed′) r-in)
  where open Cut X

-- The exit edge lies in D and the entry edge in U; the cut-off edges split accordingly.
cut-split : ∀ {u c p₀ D U} → All (λ e → dot u e ≤ 0ℚ) D → All (λ e → 0ℚ ≤ dot u e) U → (X : Cut u c p₀ D U) →
  ∃ λ D₃′ → ∃ λ U₀ → D ≡ Cut.D₁ X ++ Cut.ed X ∷ D₃′ × U ≡ U₀ ++ Cut.ed′ X ∷ Cut.U₃ X × Cut.D₃ X ++ Cut.U₁ X ≡ D₃′ ++ U₀
cut-split {u} {c} {p₀} {D} {U} fall rise X = case₁ (split-at D U D₁ (M ++ ed′ ∷ U₃) edges-eq)
  where
  open Cut X
  M : List Vec
  M = D₃ ++ U₁
  case₁ : (∃ λ D₃′ → D ≡ D₁ ++ ed ∷ D₃′ × (M ++ ed′ ∷ U₃) ≡ D₃′ ++ U) ⊎
          (∃ λ U′ → D₁ ≡ D ++ U′ × U ≡ U′ ++ ed ∷ (M ++ ed′ ∷ U₃)) →
          ∃ λ D₃′ → ∃ λ U₀ → D ≡ D₁ ++ ed ∷ D₃′ × U ≡ U₀ ++ ed′ ∷ U₃ × M ≡ D₃′ ++ U₀
  case₁ (inj₂ (U′ , _ , eqU)) = ⊥-elim (Q.≤⇒≯ (head (All.++⁻ʳ U′ (subst (All _) eqU rise))) (exit-neg X))
    where
    head : ∀ {e es} → All (λ x → 0ℚ ≤ dot u x) (e ∷ es) → 0ℚ ≤ dot u e
    head (h ∷ _) = h
  case₁ (inj₁ (D₃′ , eqD , eqR)) = case₂ (split-at D₃′ U M U₃ (sym eqR))
    where
    case₂ : (∃ λ xs′ → D₃′ ≡ M ++ ed′ ∷ xs′ × U₃ ≡ xs′ ++ U) ⊎
      (∃ λ U₀ → M ≡ D₃′ ++ U₀ × U ≡ U₀ ++ ed′ ∷ U₃) →
      ∃ λ D₃′ → ∃ λ U₀ → D ≡ D₁ ++ ed ∷ D₃′ × U ≡ U₀ ++ ed′ ∷ U₃ × M ≡ D₃′ ++ U₀
    case₂ (inj₁ (xs′ , eq₁ , _)) = ⊥-elim (Q.≤⇒≯ (head (All.++⁻ʳ M (subst (All _) eq₁ fallD₃′))) (entry-pos X))
      where
      fallD₃′ : All (λ e → dot u e ≤ 0ℚ) D₃′
      fallD₃′ = tail (All.++⁻ʳ D₁ (subst (All _) eqD fall))
        where
        tail : ∀ {e es} → All (λ x → dot u x ≤ 0ℚ) (e ∷ es) → All (λ x → dot u x ≤ 0ℚ) es
        tail (_ ∷ t) = t
      head : ∀ {e es} → All (λ x → dot u x ≤ 0ℚ) (e ∷ es) → dot u e ≤ 0ℚ
      head (h ∷ _) = h
    case₂ (inj₂ (U₀ , eqM , eqU₀)) = D₃′ , U₀ , eqD , eqU₀ , eqM

-- Theorem. Starting at the exit edge, no negative g = cross ed · precedes a positive one.
ed-cyclic : ∀ {u c p₀ D U} → All (λ e → dot u e ≤ 0ℚ) D → All (λ e → 0ℚ ≤ dot u e) U →
  AllPairs Sorted D → AllPairs Sorted U → AllPairs (UOrd u) U → (X : Cut u c p₀ D U) →
  AllPairs (NBP (Cut.ed X)) (Cut.ed X ∷ ((Cut.D₃ X ++ Cut.U₁ X) ++ Cut.ed′ X ∷ Cut.U₃ X) ++ Cut.D₁ X)
ed-cyclic {u} {c} {p₀} {D} {U} fall rise sD sU oU X = go (cut-split fall rise X)
  where
  open Cut X
  M : List Vec
  M = D₃ ++ U₁
  n : 0ℚ < dot u u
  n = cut-norm-pos X
  d<0 : dot u ed < 0ℚ
  d<0 = exit-neg X
  go : (∃ λ D₃′ → ∃ λ U₀ → D ≡ D₁ ++ ed ∷ D₃′ × U ≡ U₀ ++ ed′ ∷ U₃ × M ≡ D₃′ ++ U₀) →
    AllPairs (NBP ed) (ed ∷ (M ++ ed′ ∷ U₃) ++ D₁)
  go (D₃′ , U₀ , eqD , eqU₀ , eqM) = subst (AllPairs (NBP ed)) (sym eqL) apL
    where
    sD′ : AllPairs Sorted (D₁ ++ ed ∷ D₃′)
    sD′ = subst (AllPairs Sorted) eqD sD
    parts = ap-cat⁻ {R = Sorted} D₁ (ed ∷ D₃′) sD′
    allEd : All (Sorted ed) D₃′
    allEd = headAll (proj₁ (proj₂ parts))
      where
      headAll : ∀ {es} → AllPairs Sorted (ed ∷ es) → All (Sorted ed) es
      headAll (h ∷ _) = h
    g₁ : All (λ y → cross ed y ≤ 0ℚ) D₁
    g₁ = All.map {P = λ y → All (Sorted y) (ed ∷ D₃′)} {Q = λ y → cross ed y ≤ 0ℚ} (λ {y} h → rev y ed (headSorted {y} {D₃′} h)) (proj₂ (proj₂ parts))
      where
      headSorted : ∀ {y} {es : List Vec} → All (Sorted y) (ed ∷ es) → Sorted y ed
      headSorted (h ∷ _) = h
    L : List Vec
    L = ed ∷ D₃′ ++ (U ++ D₁)
    apU : AllPairs (NBP ed) U
    apU = u-ap u ed n d<0 U rise sU oU
    apL : AllPairs (NBP ed) L
    apL = All.universal {P = NBP ed ed} (λ y neg _ → ⊥-elim (Q.<-irrefl (cross-self ed) neg)) (D₃′ ++ (U ++ D₁))
      ∷ AP.++⁺ (np-ge ed D₃′ allEd)
          (AP.++⁺ apU (np-le ed D₁ g₁) (All.universal {P = λ x → All (NBP ed x) D₁} (λ x → All.map {P = λ y → cross ed y ≤ 0ℚ} {Q = NBP ed x} (λ {y} h neg pos → Q.≤⇒≯ h pos) g₁) U))
          (All.map {P = Sorted ed} {Q = λ x → All (NBP ed x) (U ++ D₁)} (λ {x} h → All.universal {P = NBP ed x} (λ y neg _ → Q.≤⇒≯ h neg) (U ++ D₁)) allEd)
    eqR : M ++ ed′ ∷ U₃ ≡ D₃′ ++ U
    eqR = trans (cong (_++ ed′ ∷ U₃) eqM) (trans (++-assoc D₃′ U₀ (ed′ ∷ U₃)) (cong (D₃′ ++_) (sym eqU₀)))
    eqL : ed ∷ (M ++ ed′ ∷ U₃) ++ D₁ ≡ L
    eqL = cong (ed ∷_) (trans (cong (_++ D₁) eqR) (++-assoc D₃′ U D₁))

-- Negating u exchanges the roles of falling and rising edges.
private
  dot-neg′ : ∀ u x → dot (PC.neg u) x ≡ - dot u x
  dot-neg′ (u₁ , u₂) (x₁ , x₂) = lem u₁ u₂ x₁ x₂
    where
    lem : ∀ u₁ u₂ x₁ x₂ → (- u₁) * x₁ + (- u₂) * x₂ ≡ - (u₁ * x₁ + u₂ * x₂)
    lem = solve-∀

  vd-neg : ∀ u x → vd (PC.neg u) x ≡ - vd u x
  vd-neg (u₁ , u₂) (x₁ , x₂) = lem u₁ u₂ x₁ x₂
    where
    lem : ∀ u₁ u₂ x₁ x₂ → (- u₂) * x₁ - (- u₁) * x₂ ≡ - (u₂ * x₁ - u₁ * x₂)
    lem = solve-∀

  neg0 : - 0ℚ ≡ 0ℚ
  neg0 = refl

  flipL : ∀ {a} → - a < 0ℚ → 0ℚ < a
  flipL {a} h = subst₂ _<_ neg0 (neg-inv a) (Q.neg-antimono-< h)

  flipR : ∀ {a} → 0ℚ < - a → a < 0ℚ
  flipR {a} h = subst₂ _<_ (neg-inv a) neg0 (Q.neg-antimono-< h)

  unneg : ∀ {a} → - a ≡ 0ℚ → a ≡ 0ℚ
  unneg {a} h = trans (sym (neg-inv a)) (trans (cong (-_) h) neg0)

  uord-neg : ∀ u x y → DOrd u x y → UOrd (PC.neg u) x y
  uord-neg u x y d dx dy vx vy =
    d (unneg (trans (sym (dot-neg′ u x)) dx)) (unneg (trans (sym (dot-neg′ u y)) dy))
      (flipL (subst (_< 0ℚ) (vd-neg u x) vx)) (flipR (subst (0ℚ <_) (vd-neg u y) vy))

  dot-neg-self : ∀ u → dot (PC.neg u) (PC.neg u) ≡ dot u u
  dot-neg-self (u₁ , u₂) = lem u₁ u₂
    where
    lem : ∀ u₁ u₂ → (- u₁) * (- u₁) + (- u₂) * (- u₂) ≡ u₁ * u₁ + u₂ * u₂
    lem = solve-∀

-- Theorem. Starting at the entry edge, no negative g = cross ed′ · precedes a positive one.
-- Proof. Negating u turns the falling block D into a rising one, so `u-pattern` applies to D.
ed′-cyclic : ∀ {u c p₀ D U} → All (λ e → dot u e ≤ 0ℚ) D → All (λ e → 0ℚ ≤ dot u e) U →
  AllPairs Sorted D → AllPairs Sorted U → AllPairs (DOrd u) D → (X : Cut u c p₀ D U) →
  AllPairs (NBP (Cut.ed′ X)) (Cut.ed′ X ∷ Cut.U₃ X ++ (Cut.D₁ X ++ Cut.ed X ∷ (Cut.D₃ X ++ Cut.U₁ X)))
ed′-cyclic {u} {c} {p₀} {D} {U} fall rise sD sU oD X = go (cut-split fall rise X)
  where
  open Cut X
  M : List Vec
  M = D₃ ++ U₁
  n′ : 0ℚ < dot (PC.neg u) (PC.neg u)
  n′ = subst (0ℚ <_) (sym (dot-neg-self u)) (cut-norm-pos X)
  d′<0 : dot (PC.neg u) ed′ < 0ℚ
  d′<0 = subst₂ _<_ (sym (dot-neg′ u ed′)) neg0 (Q.neg-antimono-< (entry-pos X))
  go : (∃ λ D₃′ → ∃ λ U₀ → D ≡ D₁ ++ ed ∷ D₃′ × U ≡ U₀ ++ ed′ ∷ U₃ × M ≡ D₃′ ++ U₀) →
    AllPairs (NBP ed′) (ed′ ∷ U₃ ++ (D₁ ++ ed ∷ M))
  go (D₃′ , U₀ , eqD , eqU₀ , eqM) = subst (AllPairs (NBP ed′)) (sym eqL) apL
    where
    sU′ : AllPairs Sorted (U₀ ++ ed′ ∷ U₃)
    sU′ = subst (AllPairs Sorted) eqU₀ sU
    parts = ap-cat⁻ {R = Sorted} U₀ (ed′ ∷ U₃) sU′
    allU₃ : All (Sorted ed′) U₃
    allU₃ = headAll (proj₁ (proj₂ parts))
      where
      headAll : ∀ {es} → AllPairs Sorted (ed′ ∷ es) → All (Sorted ed′) es
      headAll (h ∷ _) = h
    g₀ : All (λ y → cross ed′ y ≤ 0ℚ) U₀
    g₀ = All.map {P = λ y → All (Sorted y) (ed′ ∷ U₃)} {Q = λ y → cross ed′ y ≤ 0ℚ} (λ {y} h → rev y ed′ (headSorted {y} {U₃} h)) (proj₂ (proj₂ parts))
      where
      headSorted : ∀ {y} {es : List Vec} → All (Sorted y) (ed′ ∷ es) → Sorted y ed′
      headSorted (h ∷ _) = h
    rise′ : All (λ e → 0ℚ ≤ dot (PC.neg u) e) D
    rise′ = All.map (λ {e} h → subst₂ _≤_ neg0 (sym (dot-neg′ u e)) (Q.neg-antimono-≤ h)) fall
    apD : AllPairs (NBP ed′) D
    apD = u-ap (PC.neg u) ed′ n′ d′<0 D rise′ sD (APP.map (λ {x} {y} h → uord-neg u x y h) oD)
    L : List Vec
    L = ed′ ∷ U₃ ++ (D ++ U₀)
    apL : AllPairs (NBP ed′) L
    apL = All.universal {P = NBP ed′ ed′} (λ y neg _ → ⊥-elim (Q.<-irrefl (cross-self ed′) neg)) (U₃ ++ (D ++ U₀))
      ∷ AP.++⁺ (np-ge ed′ U₃ allU₃)
          (AP.++⁺ apD (np-le ed′ U₀ g₀) (All.universal {P = λ x → All (NBP ed′ x) U₀} (λ x → All.map {P = λ y → cross ed′ y ≤ 0ℚ} {Q = NBP ed′ x} (λ {y} h neg pos → Q.≤⇒≯ h pos) g₀) D))
          (All.map {P = Sorted ed′} {Q = λ x → All (NBP ed′ x) (D ++ U₀)} (λ {x} h → All.universal {P = NBP ed′ x} (λ y neg _ → Q.≤⇒≯ h neg) (D ++ U₀)) allU₃)
    eqL : ed′ ∷ U₃ ++ (D₁ ++ ed ∷ M) ≡ L
    eqL = cong (λ z → ed′ ∷ U₃ ++ z) (trans (cong (λ z → D₁ ++ ed ∷ z) eqM)
            (trans (sym (++-assoc D₁ (ed ∷ D₃′) U₀)) (cong (_++ U₀) (sym eqD))))

------------------------------------------------------------------------
-- Main theorem

-- Theorem. For falling D and rising U, both angle-sorted, with the parallel
-- edges of U ordered, a cut of D ++ U has its chord pointing along (u₂, −u₁).
chord-side : ∀ {u c p₀ D U} → All (λ e → dot u e ≤ 0ℚ) D → All (λ e → 0ℚ ≤ dot u e) U →
  AllPairs Sorted D → AllPairs Sorted U → AllPairs (UOrd u) U → (X : Cut u c p₀ D U) →
  0ℚ ≤ along u (sumV (run X))
chord-side {u} {c} {p₀} {D} {U} fall rise sD sU oU X = finish
  where
  open Cut X
  M : List Vec
  M = D₃ ++ U₁

  n : 0ℚ < dot u u
  n = cut-norm-pos X

  d<0 : dot u ed < 0ℚ
  d<0 = exit-neg X

  apL′ : AllPairs (NBP ed) ((ed ∷ M) ++ (ed′ ∷ (U₃ ++ D₁)))
  apL′ = subst (AllPairs (NBP ed)) (cong (ed ∷_) (++-assoc M (ed′ ∷ U₃) D₁)) (ed-cyclic fall rise sD sU oU X)

  -- the walk closes
  q≡ : q ≡ add p₀ (sumV D₁)
  q≡ = walk-unique walk-pre (walk-total p₀ D₁)
  r≡ : r ≡ add (add q ed) (sumV M)
  r≡ = walk-unique walk-mid (walk-total (add q ed) M)
  p₀≡ : p₀ ≡ add (add r ed′) (sumV U₃)
  p₀≡ = walk-unique walk-post (walk-total (add r ed′) U₃)
  p₀≡′ : p₀ ≡ add (add (add (add (add p₀ (sumV D₁)) ed) (sumV M)) ed′) (sumV U₃)
  p₀≡′ = trans p₀≡ (trans (cong (λ z → add (add z ed′) (sumV U₃)) r≡)
           (cong (λ z → add (add (add (add z ed) (sumV M)) ed′) (sumV U₃)) q≡))
  sumL : sumV ((ed ∷ M) ++ (ed′ ∷ (U₃ ++ D₁))) ≡ (0ℚ , 0ℚ)
  sumL = trans (trans (sumV-++ (ed ∷ M) (ed′ ∷ (U₃ ++ D₁)))
            (cong (add (add ed (sumV M))) (cong (add ed′) (sumV-++ U₃ D₁))))
         (closure p₀ (sumV D₁) ed (sumV M) ed′ (sumV U₃) p₀≡′)
  tot : gs ed ((ed ∷ M) ++ (ed′ ∷ (U₃ ++ D₁))) ≡ 0ℚ
  tot = trans (sym (gs-sumV ed ((ed ∷ M) ++ (ed′ ∷ (U₃ ++ D₁))))) (trans (cong (cross ed) sumL) (cross-zero ed))
  eqL₂ : (ed ∷ M ++ ed′ ∷ []) ++ (U₃ ++ D₁) ≡ (ed ∷ M) ++ (ed′ ∷ (U₃ ++ D₁))
  eqL₂ = cong (ed ∷_) (++-assoc M (ed′ ∷ []) (U₃ ++ D₁))
  F₁ : 0ℚ ≤ gs ed (ed ∷ M)
  F₁ = prefix ed (ed ∷ M) (ed′ ∷ (U₃ ++ D₁)) apL′ tot
  F₂ : 0ℚ ≤ gs ed (ed ∷ M ++ ed′ ∷ [])
  F₂ = prefix ed (ed ∷ M ++ ed′ ∷ []) (U₃ ++ D₁) (subst (AllPairs (NBP ed)) (sym eqL₂) apL′)
         (subst (λ l → gs ed l ≡ 0ℚ) (sym eqL₂) tot)
  G₁ : 0ℚ ≤ gs ed M
  G₁ = subst (0ℚ ≤_) (trans (cong (_+ gs ed M) (cross-self ed)) (Q.+-identityˡ _)) F₁
  G₂ : 0ℚ ≤ gs ed M + cross ed ed′
  G₂ = subst (0ℚ ≤_) (trans (cong (_+ gs ed (M ++ ed′ ∷ [])) (cross-self ed)) (trans (Q.+-identityˡ _)
         (trans (gs-++ ed M (ed′ ∷ [])) (cong (gs ed M +_) (Q.+-identityʳ (cross ed ed′)))))) F₂
  C≥0 : 0ℚ ≤ cross ed (sumV (run X))
  C≥0 = subst (0ℚ ≤_) (sym (run-cross ed M ed′ t s)) (convex s (gs ed M) (cross ed ed′) s≥0 s≤1 G₁ G₂)
  -- n · C = −(h · ⟨u,ed⟩)
  ci : dot u u * cross ed (sumV (run X)) ≡ - (along u (sumV (run X)) * dot u ed)
  ci = proj₁ (cross-identity u ed (sumV (run X)) (chord-perp X))
  hd≤0 : along u (sumV (run X)) * dot u ed ≤ 0ℚ
  hd≤0 = flip≤′ (subst (0ℚ ≤_) ci (nn* (Q.<⇒≤ n) C≥0))
    where
    flip≤′ : ∀ {a} → 0ℚ ≤ - a → a ≤ 0ℚ
    flip≤′ {a} k = subst (_≤ 0ℚ) (neg-inv a) (Q.neg-antimono-≤ k)
  finish : 0ℚ ≤ along u (sumV (run X))
  finish = neg-div d<0 (subst (_≤ 0ℚ) (Q.*-comm _ (dot u ed)) hd≤0)
