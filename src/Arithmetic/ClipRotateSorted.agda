{-# OPTIONS --safe --without-K #-}
-- Rotation of a polygon with angle-sorted falling and rising blocks.
--
-- Arithmetic.ClipRotate.rotation splits the closed edge list of a polygon P
-- as d ++ c = D ++ U with ⟨u,·⟩ ≤ 0 on D and ≥ 0 on U. It does not say that
-- D and U are angle-sorted. This module records that:
--
-- Theorem `sorted-rotation`. For every polygon P and direction u there is a
-- `Rotation P u` such that D and U are pairwise `Sorted`
-- (Arithmetic.ProjectionChain): cross x y ≥ 0 for x before y.
--
-- Proof. Follow Arithmetic.ProjectionChain.unimodal-edges. Split `up` and
-- `lo` at the sign changes of ⟨u,·⟩, now keeping track of the first entry of
-- the second block (`splitRise`, `splitFall`); it is strictly signed. Then D
-- and U are concatenations of a block of `up` and a block of `lo`. Each block
-- is sorted as a sublist of a sorted list. For x in `up` and y in `lo`
-- the Cramer identity
--
--     cross x y · u₁ = ⟨u,x⟩ y₂ − ⟨u,y⟩ x₂
--
-- gives cross x y ≥ 0 when u₁ ≠ 0, because x₂ ≥ 0 ≥ y₂ and the signs of ⟨u,x⟩
-- and ⟨u,y⟩ are prescribed by the blocks. When u₁ = 0 the strict first entry
-- forces u₂ < 0 (otherwise the block is empty); then every vector of `up` with
-- ⟨u,·⟩ ≥ 0 lies on the positive x-axis and every vector of `lo` with
-- ⟨u,·⟩ ≤ 0 on the negative x-axis, and the cross product is read off directly.
--
-- Pairwise sortedness does not fix the order of antiparallel edges parallel to
-- the cut line. `t-ordered-rotation` adds it: the same rotation, with the edges
-- ⟨u,·⟩ = 0 ordered by Arithmetic.ClipZeroOrder.ZeroOrder. For u₁ ≥ 0 the
-- blocks are D = B₁ ++ A₂ and U = B₂ ++ A₁ (u₁ < 0: D = B₂ ++ A₁, U = B₁ ++ A₂),
-- and the signs of ⟨v,·⟩ on parallel upper and lower edges are opposite.
module Arithmetic.ClipRotateSorted where

open import Arithmetic.ChainSpread using (pnp; npn)
open import Arithmetic.ClipRotate using (Rotation)
open import Arithmetic.ClipZeroOrder
  using (ZeroOrder; u-cat; d-cat; u-all⁺; d-all⁻; up⁻; lo⁺; up⁺; lo⁻; up⁻₀; lo⁺₀; up⁺₀; lo⁻₀)
open import Arithmetic.ProjectionChain using (Vec; Polygon; Upper; Sorted; dot; cross; neg; up; lo; up-upper; up-sorted; lo-upper; lo-sorted; edges; up-noRise; up-noFall; lo-noRise; lo-noFall)
open import Arithmetic.SignSplit using (NoRise; NoFall)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List; []; _∷_; _++_; map)
open import Data.List.Properties using (++-assoc)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All as All
import Data.List.Relation.Unary.All.Properties as All
open import Data.List.Relation.Unary.AllPairs using (AllPairs; []; _∷_)
import Data.List.Relation.Unary.AllPairs.Properties as AP
open import Data.Product.Base using (_×_; _,_; ∃; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; _+_; _-_; _*_; -_; _≤_; _<_; nonNegative; nonPositive; positive; negative)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Function.Base using (_on_)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary.Decidable using (yes; no)

record SortedRotation (P : Polygon) (u : Vec) : Set where
  field
    base     : Rotation P u
    D-sorted : AllPairs Sorted (Rotation.D base)
    U-sorted : AllPairs Sorted (Rotation.U base)

-- The same, together with the order of the edges parallel to the cut line
-- (Arithmetic.ClipZeroOrder).
record TOrderedRotation (P : Polygon) (u : Vec) : Set where
  field
    sorted : SortedRotation P u
    zeros  : ZeroOrder u (Rotation.D (SortedRotation.base sorted)) (Rotation.U (SortedRotation.base sorted))

------------------------------------------------------------------------
-- Splitting a list of edges at a sign change of ⟨u,·⟩

-- The first entry of a block satisfies Q, if there is one.
data Lead (Q : Vec → Set) : List Vec → Set where
  nil : Lead Q []
  hd  : ∀ {e es} → Q e → Lead Q (e ∷ es)

private
  sign : ∀ x → 0ℚ ≤ x ⊎ x < 0ℚ
  sign x with 0ℚ Q.≤? x
  ... | yes h = inj₁ h
  ... | no h = inj₂ (Q.≰⇒> h)

  sign′ : ∀ x → x ≤ 0ℚ ⊎ 0ℚ < x
  sign′ x with x Q.≤? 0ℚ
  ... | yes h = inj₁ h
  ... | no h = inj₂ (Q.≰⇒> h)

RiseSplit FallSplit : Vec → List Vec → Set
RiseSplit u E = ∃ λ A → ∃ λ B → E ≡ A ++ B × All (λ e → 0ℚ ≤ dot u e) A × All (λ e → dot u e ≤ 0ℚ) B × Lead (λ e → dot u e < 0ℚ) B
FallSplit u E = ∃ λ A → ∃ λ B → E ≡ A ++ B × All (λ e → dot u e ≤ 0ℚ) A × All (λ e → 0ℚ ≤ dot u e) B × Lead (λ e → 0ℚ < dot u e) B

module _ (u : Vec) where
  private
    f = dot u

  after-neg : ∀ {x E} → f x < 0ℚ → All (λ e → NoRise (f x) (f e)) E → All (λ e → f e ≤ 0ℚ) E
  after-neg x<0 [] = []
  after-neg x<0 (h ∷ hs) = Q.≮⇒≥ (λ 0<y → h (x<0 , 0<y)) ∷ after-neg x<0 hs

  after-pos : ∀ {x E} → 0ℚ < f x → All (λ e → NoFall (f x) (f e)) E → All (λ e → 0ℚ ≤ f e) E
  after-pos 0<x [] = []
  after-pos 0<x (h ∷ hs) = Q.≮⇒≥ (λ y<0 → h (0<x , y<0)) ∷ after-pos 0<x hs

  -- A nonnegative block followed by a nonpositive block that starts negatively.
  splitRise : ∀ E → AllPairs (NoRise on f) E → RiseSplit u E
  splitRise [] [] = [] , [] , refl , [] , [] , nil
  splitRise (x ∷ E) (h ∷ hs) with sign (f x)
  ... | inj₁ 0≤x with splitRise E hs
  ...   | A , B , eq , hA , hB , l = x ∷ A , B , cong (x ∷_) eq , 0≤x ∷ hA , hB , l
  splitRise (x ∷ E) (h ∷ hs) | inj₂ x<0 =
    [] , x ∷ E , refl , [] , Q.<⇒≤ x<0 ∷ after-neg x<0 h , hd x<0

  splitFall : ∀ E → AllPairs (NoFall on f) E → FallSplit u E
  splitFall [] [] = [] , [] , refl , [] , [] , nil
  splitFall (x ∷ E) (h ∷ hs) with sign′ (f x)
  ... | inj₁ x≤0 with splitFall E hs
  ...   | A , B , eq , hA , hB , l = x ∷ A , B , cong (x ∷_) eq , x≤0 ∷ hA , hB , l
  splitFall (x ∷ E) (h ∷ hs) | inj₂ 0<x =
    [] , x ∷ E , refl , [] , Q.<⇒≤ 0<x ∷ after-pos 0<x h , hd 0<x

------------------------------------------------------------------------
-- Sign arithmetic

module Arith where
  nn* : ∀ {a b} → 0ℚ ≤ a → 0ℚ ≤ b → 0ℚ ≤ a * b
  nn* {a} {b} ha hb = Q.nonNegative⁻¹ (a * b) {{Q.nonNeg*nonNeg⇒nonNeg a {{nonNegative ha}} b {{nonNegative hb}}}}

  np* : ∀ {a b} → 0ℚ ≤ a → b ≤ 0ℚ → a * b ≤ 0ℚ
  np* {a} {b} ha hb = Q.nonPositive⁻¹ (a * b) {{Q.nonNeg*nonPos⇒nonPos a {{nonNegative ha}} b {{nonPositive hb}}}}

  pn* : ∀ {a b} → a ≤ 0ℚ → 0ℚ ≤ b → a * b ≤ 0ℚ
  pn* {a} {b} ha hb = subst (_≤ 0ℚ) (Q.*-comm b a) (np* hb ha)

  nonneg : ∀ {a} → a ≤ 0ℚ → 0ℚ ≤ - a
  nonneg ha = Q.neg-antimono-≤ ha

  nonpos : ∀ {a} → 0ℚ ≤ a → - a ≤ 0ℚ
  nonpos ha = Q.neg-antimono-≤ ha

  pp* : ∀ {a b} → a ≤ 0ℚ → b ≤ 0ℚ → 0ℚ ≤ a * b
  pp* {a} {b} ha hb = subst (0ℚ ≤_) (lem a b) (nn* (nonneg ha) (nonneg hb))
    where
    lem : ∀ a b → (- a) * (- b) ≡ a * b
    lem = solve-∀

  -- Dividing by a factor of known sign.
  pos-div : ∀ {a b} → 0ℚ < a → 0ℚ ≤ a * b → 0ℚ ≤ b
  pos-div {a} {b} 0<a h with Q.<-cmp b 0ℚ
  ... | tri< b<0 _ _ = ⊥-elim (Q.≤⇒≯ h
        (Q.negative⁻¹ (a * b) {{Q.pos*neg⇒neg a {{positive 0<a}} b {{negative b<0}}}}))
  ... | tri≈ _ eq _ = Q.≤-reflexive (sym eq)
  ... | tri> _ _ gt = Q.<⇒≤ gt

  neg-div : ∀ {a b} → a < 0ℚ → a * b ≤ 0ℚ → 0ℚ ≤ b
  neg-div {a} {b} a<0 h with Q.<-cmp b 0ℚ
  ... | tri< b<0 _ _ = ⊥-elim (Q.≤⇒≯ h
        (Q.positive⁻¹ (a * b) {{Q.neg*neg⇒pos a {{negative a<0}} b {{negative b<0}}}}))
  ... | tri≈ _ eq _ = Q.≤-reflexive (sym eq)
  ... | tri> _ _ gt = Q.<⇒≤ gt

  neg-div′ : ∀ {a b} → a < 0ℚ → 0ℚ ≤ a * b → b ≤ 0ℚ
  neg-div′ {a} {b} a<0 h with Q.<-cmp b 0ℚ
  ... | tri< b<0 _ _ = Q.<⇒≤ b<0
  ... | tri≈ _ eq _ = Q.≤-reflexive eq
  ... | tri> _ _ 0<b = ⊥-elim (Q.≤⇒≯ h
        (Q.negative⁻¹ (a * b) {{Q.neg*pos⇒neg a {{negative a<0}} b {{positive 0<b}}}}))

  neg-inv : ∀ a → - (- a) ≡ a
  neg-inv = solve-∀

  up₂ : ∀ {x₁ x₂} → Upper (x₁ , x₂) → 0ℚ ≤ x₂
  up₂ (inj₁ h) = Q.<⇒≤ h
  up₂ (inj₂ (refl , _)) = Q.≤-refl

  lo₂ : ∀ {y₁ y₂} → Upper (- y₁ , - y₂) → y₂ ≤ 0ℚ
  lo₂ {y₂ = y₂} h = Q.≤-trans (Q.≤-reflexive (sym (neg-inv y₂))) (nonpos (up₂ h))

  cramer : ∀ u₁ u₂ x₁ x₂ y₁ y₂ →
    (x₁ * y₂ - x₂ * y₁) * u₁ ≡ (u₁ * x₁ + u₂ * x₂) * y₂ + (- (u₁ * y₁ + u₂ * y₂)) * x₂
  cramer = solve-∀

  -- Sortedness from the sign of the Cramer expression.
  by⁺ : ∀ u₁ u₂ x₁ x₂ y₁ y₂ → 0ℚ < u₁ →
    0ℚ ≤ (u₁ * x₁ + u₂ * x₂) * y₂ + (- (u₁ * y₁ + u₂ * y₂)) * x₂ → Sorted (x₁ , x₂) (y₁ , y₂)
  by⁺ u₁ u₂ x₁ x₂ y₁ y₂ 0<u₁ h =
    pos-div 0<u₁ (subst (0ℚ ≤_) (trans (sym (cramer u₁ u₂ x₁ x₂ y₁ y₂)) (Q.*-comm _ u₁)) h)

  by⁻ : ∀ u₁ u₂ x₁ x₂ y₁ y₂ → u₁ < 0ℚ →
    (u₁ * x₁ + u₂ * x₂) * y₂ + (- (u₁ * y₁ + u₂ * y₂)) * x₂ ≤ 0ℚ → Sorted (x₁ , x₂) (y₁ , y₂)
  by⁻ u₁ u₂ x₁ x₂ y₁ y₂ u₁<0 h =
    neg-div u₁<0 (subst (_≤ 0ℚ) (trans (sym (cramer u₁ u₂ x₁ x₂ y₁ y₂)) (Q.*-comm _ u₁)) h)

open Arith

------------------------------------------------------------------------
-- Pairs of an upper edge x and a lower edge y (−y is Upper)

module Pairs where
  Lower : Vec → Set
  Lower y = Upper (neg y)

  lower₂ : ∀ {y} → Lower y → proj₂ y ≤ 0ℚ
  lower₂ {y₁ , y₂} = lo₂

  nonpos⁻ : ∀ {a} → 0ℚ ≤ - a → a ≤ 0ℚ
  nonpos⁻ {a} h = Q.≤-trans (Q.≤-reflexive (sym (neg-inv a))) (nonpos h)

  lower₁ : ∀ {y₁ y₂} → Lower (y₁ , y₂) → y₂ ≡ 0ℚ → y₁ ≤ 0ℚ
  lower₁ (inj₁ 0<-y₂) e = ⊥-elim (Q.<-irrefl refl (subst (0ℚ <_) (cong -_ e) 0<-y₂))
  lower₁ (inj₂ (_ , 0<-y₁)) e = nonpos⁻ (Q.<⇒≤ 0<-y₁)

  upper₁ : ∀ {a₁ a₂} → Upper (a₁ , a₂) → a₂ ≡ 0ℚ → 0ℚ < a₁
  upper₁ (inj₁ 0<a₂) e = ⊥-elim (Q.<-irrefl (sym e) 0<a₂)
  upper₁ (inj₂ (_ , h)) e = h

  nn+ : ∀ {a b} → 0ℚ ≤ a → 0ℚ ≤ b → 0ℚ ≤ a + b
  nn+ ha hb = Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityˡ 0ℚ))) (Q.+-mono-≤ ha hb)

  pp+ : ∀ {a b} → a ≤ 0ℚ → b ≤ 0ℚ → a + b ≤ 0ℚ
  pp+ ha hb = Q.≤-trans (Q.+-mono-≤ ha hb) (Q.≤-reflexive (Q.+-identityˡ 0ℚ))

  -- u₁ > 0, both falling: upper x before lower y.
  fall⁺ : ∀ u x y → 0ℚ < proj₁ u → Upper x → Lower y → dot u x ≤ 0ℚ → dot u y ≤ 0ℚ → Sorted x y
  fall⁺ (u₁ , u₂) (x₁ , x₂) (y₁ , y₂) 0<u₁ ux ly gx gy =
    by⁺ u₁ u₂ x₁ x₂ y₁ y₂ 0<u₁ (nn+ (pp* gx (lower₂ {y₁ , y₂} ly)) (nn* (nonneg gy) (up₂ ux)))

  -- u₁ > 0, both rising: lower b before upper a.
  rise⁺ : ∀ u b a → 0ℚ < proj₁ u → Lower b → Upper a → 0ℚ ≤ dot u b → 0ℚ ≤ dot u a → Sorted b a
  rise⁺ (u₁ , u₂) (b₁ , b₂) (a₁ , a₂) 0<u₁ lb ua gb ga =
    by⁺ u₁ u₂ b₁ b₂ a₁ a₂ 0<u₁ (nn+ (nn* gb (up₂ ua)) (pp* (nonpos ga) (lower₂ {b₁ , b₂} lb)))

  -- u₁ < 0, both falling: lower b before upper a.
  fall⁻ : ∀ u b a → proj₁ u < 0ℚ → Lower b → Upper a → dot u b ≤ 0ℚ → dot u a ≤ 0ℚ → Sorted b a
  fall⁻ (u₁ , u₂) (b₁ , b₂) (a₁ , a₂) u₁<0 lb ua gb ga =
    by⁻ u₁ u₂ b₁ b₂ a₁ a₂ u₁<0 (pp+ (pn* gb (up₂ ua)) (np* (nonneg ga) (lower₂ {b₁ , b₂} lb)))

  -- u₁ < 0, both rising: upper x before lower y.
  rise⁻ : ∀ u x y → proj₁ u < 0ℚ → Upper x → Lower y → 0ℚ ≤ dot u x → 0ℚ ≤ dot u y → Sorted x y
  rise⁻ (u₁ , u₂) (x₁ , x₂) (y₁ , y₂) u₁<0 ux ly gx gy =
    by⁻ u₁ u₂ x₁ x₂ y₁ y₂ u₁<0 (pp+ (np* gx (lower₂ {y₁ , y₂} ly)) (pn* (nonpos gy) (up₂ ux)))

  -- u₁ = 0 and u₂ < 0.
  zero-fall : ∀ u₂ x y → u₂ < 0ℚ → Upper x → Lower y → dot (0ℚ , u₂) y ≤ 0ℚ → Sorted x y
  zero-fall u₂ (x₁ , x₂) (y₁ , y₂) u₂<0 ux ly gy = body y₂≡0 y₁≤0
    where
    z1 : ∀ y₁ y₂ → 0ℚ * y₁ + u₂ * y₂ ≡ u₂ * y₂
    z1 = λ y₁ y₂ → solve-hlp y₁ y₂
      where
      solve-hlp : ∀ y₁ y₂ → 0ℚ * y₁ + u₂ * y₂ ≡ u₂ * y₂
      solve-hlp y₁ y₂ = trans (cong (_+ u₂ * y₂) (Q.*-zeroˡ y₁)) (Q.+-identityˡ _)
    0≤y₂ : 0ℚ ≤ y₂
    0≤y₂ = neg-div u₂<0 (subst (_≤ 0ℚ) (z1 y₁ y₂) gy)
    y₂≡0 : y₂ ≡ 0ℚ
    y₂≡0 = Q.≤-antisym (lower₂ {y₁ , y₂} ly) 0≤y₂
    y₁≤0 : y₁ ≤ 0ℚ
    y₁≤0 = lower₁ ly y₂≡0
    lem : ∀ x₁ x₂ y₁ → x₁ * 0ℚ - x₂ * y₁ ≡ x₂ * (- y₁)
    lem = solve-∀
    body : y₂ ≡ 0ℚ → y₁ ≤ 0ℚ → 0ℚ ≤ x₁ * y₂ - x₂ * y₁
    body e h = subst (λ w → 0ℚ ≤ x₁ * w - x₂ * y₁) (sym e)
      (subst (0ℚ ≤_) (sym (lem x₁ x₂ y₁)) (nn* (up₂ ux) (nonneg h)))

  zero-rise : ∀ u₂ b a → u₂ < 0ℚ → Lower b → Upper a → 0ℚ ≤ dot (0ℚ , u₂) a → Sorted b a
  zero-rise u₂ (b₁ , b₂) (a₁ , a₂) u₂<0 lb ua ga = body a₂≡0 0<a₁
    where
    z1 : 0ℚ * a₁ + u₂ * a₂ ≡ u₂ * a₂
    z1 = trans (cong (_+ u₂ * a₂) (Q.*-zeroˡ a₁)) (Q.+-identityˡ _)
    a₂≤0 : a₂ ≤ 0ℚ
    a₂≤0 = neg-div′ u₂<0 (subst (0ℚ ≤_) z1 ga)
    a₂≡0 : a₂ ≡ 0ℚ
    a₂≡0 = Q.≤-antisym a₂≤0 (up₂ ua)
    0<a₁ : 0ℚ < a₁
    0<a₁ = upper₁ ua a₂≡0
    lem : ∀ b₁ b₂ a₁ → b₁ * 0ℚ - b₂ * a₁ ≡ (- b₂) * a₁
    lem = solve-∀
    body : a₂ ≡ 0ℚ → 0ℚ < a₁ → 0ℚ ≤ b₁ * a₂ - b₂ * a₁
    body e h = subst (λ w → 0ℚ ≤ b₁ * w - b₂ * a₁) (sym e)
      (subst (0ℚ ≤_) (sym (lem b₁ b₂ a₁)) (nn* (nonneg (lower₂ {b₁ , b₂} lb)) (Q.<⇒≤ h)))

  -- With u₁ = 0 a block that starts with a strict sign is empty unless u₂ < 0.
  lead-up : ∀ u₂ {B} → Lead (λ e → dot (0ℚ , u₂) e < 0ℚ) B → All Upper B → B ≡ [] ⊎ u₂ < 0ℚ
  lead-up u₂ nil _ = inj₁ refl
  lead-up u₂ (hd {x₁ , x₂} h) (ux ∷ _) with Q.<-cmp u₂ 0ℚ
  ... | tri< u₂<0 _ _ = inj₂ u₂<0
  ... | tri≈ _ eq _ = ⊥-elim (Q.≤⇒≯ (subst (0ℚ ≤_) (sym (z (x₁ , x₂))) (nn* (Q.≤-reflexive (sym eq)) (up₂ ux))) h)
    where
    z : ∀ x → dot (0ℚ , u₂) x ≡ u₂ * proj₂ x
    z (x₁ , x₂) = trans (cong (_+ u₂ * x₂) (Q.*-zeroˡ x₁)) (Q.+-identityˡ _)
  ... | tri> _ _ 0<u₂ = ⊥-elim (Q.≤⇒≯ (subst (0ℚ ≤_) (sym (z (x₁ , x₂))) (nn* (Q.<⇒≤ 0<u₂) (up₂ ux))) h)
    where
    z : ∀ x → dot (0ℚ , u₂) x ≡ u₂ * proj₂ x
    z (x₁ , x₂) = trans (cong (_+ u₂ * x₂) (Q.*-zeroˡ x₁)) (Q.+-identityˡ _)

  lead-lo : ∀ u₂ {B} → Lead (λ e → 0ℚ < dot (0ℚ , u₂) e) B → All Lower B → B ≡ [] ⊎ u₂ < 0ℚ
  lead-lo u₂ nil _ = inj₁ refl
  lead-lo u₂ (hd {x₁ , x₂} h) (lx ∷ _) with Q.<-cmp u₂ 0ℚ
  ... | tri< u₂<0 _ _ = inj₂ u₂<0
  ... | tri≈ _ eq _ = ⊥-elim (Q.≤⇒≯ (subst (_≤ 0ℚ) (sym (z (x₁ , x₂))) (np* (Q.≤-reflexive (sym eq)) (lower₂ {x₁ , x₂} lx))) h)
    where
    z : ∀ x → dot (0ℚ , u₂) x ≡ u₂ * proj₂ x
    z (x₁ , x₂) = trans (cong (_+ u₂ * x₂) (Q.*-zeroˡ x₁)) (Q.+-identityˡ _)
  ... | tri> _ _ 0<u₂ = ⊥-elim (Q.≤⇒≯ (subst (_≤ 0ℚ) (sym (z (x₁ , x₂))) (np* (Q.<⇒≤ 0<u₂) (lower₂ {x₁ , x₂} lx))) h)
    where
    z : ∀ x → dot (0ℚ , u₂) x ≡ u₂ * proj₂ x
    z (x₁ , x₂) = trans (cong (_+ u₂ * x₂) (Q.*-zeroˡ x₁)) (Q.+-identityˡ _)

open Pairs

------------------------------------------------------------------------
-- Assembly

private
  all-zip : ∀ {P Q : Vec → Set} {E} → All P E → All Q E → All (λ e → P e × Q e) E
  all-zip [] [] = []
  all-zip (p ∷ ps) (q ∷ qs) = (p , q) ∷ all-zip ps qs

  all-all : ∀ {X Y : Vec → Set} {R : Vec → Vec → Set} {XS YS} →
    (∀ {x y} → X x → Y y → R x y) → All X XS → All Y YS → All (λ x → All (R x) YS) XS
  all-all f [] _ = []
  all-all f (px ∷ pxs) pys = All.map (f px) pys ∷ all-all f pxs pys

  -- The two blocks of a sorted concatenation are sorted.
  ap-split : ∀ {R : Vec → Vec → Set} (xs ys : List Vec) → AllPairs R (xs ++ ys) → AllPairs R xs × AllPairs R ys
  ap-split [] ys h = [] , h
  ap-split (x ∷ xs) ys (px ∷ h) with ap-split xs ys h
  ... | a , b = All.++⁻ˡ xs px ∷ a , b

  rearr : ∀ (a b c d : List Vec) → (a ++ b) ++ (c ++ d) ≡ a ++ (b ++ c) ++ d
  rearr a b c d = trans (++-assoc a b (c ++ d)) (cong (a ++_) (sym (++-assoc b c d)))

  Fall Rise : Vec → Vec → Set
  Fall u e = dot u e ≤ 0ℚ
  Rise u e = 0ℚ ≤ dot u e

  UF UR LF LR : Vec → Vec → Set
  UF u e = Upper e × Fall u e
  UR u e = Upper e × Rise u e
  LF u e = Lower e × Fall u e
  LR u e = Lower e × Rise u e

  Cross : List Vec → List Vec → Set
  Cross XS YS = All (λ x → All (Sorted x) YS) XS

  cross-fall⁺ : ∀ u → 0ℚ < proj₁ u → ∀ {B A} → All (UF u) B → All (LF u) A → Cross B A
  cross-fall⁺ u 0<u₁ = all-all {X = UF u} {Y = LF u} {R = Sorted}
    (λ {x y} p q → fall⁺ u x y 0<u₁ (proj₁ p) (proj₁ q) (proj₂ p) (proj₂ q))

  cross-rise⁺ : ∀ u → 0ℚ < proj₁ u → ∀ {B A} → All (LR u) B → All (UR u) A → Cross B A
  cross-rise⁺ u 0<u₁ = all-all {X = LR u} {Y = UR u} {R = Sorted}
    (λ {b a} p q → rise⁺ u b a 0<u₁ (proj₁ p) (proj₁ q) (proj₂ p) (proj₂ q))

  cross-fall⁻ : ∀ u → proj₁ u < 0ℚ → ∀ {B A} → All (LF u) B → All (UF u) A → Cross B A
  cross-fall⁻ u u₁<0 = all-all {X = LF u} {Y = UF u} {R = Sorted}
    (λ {b a} p q → fall⁻ u b a u₁<0 (proj₁ p) (proj₁ q) (proj₂ p) (proj₂ q))

  cross-rise⁻ : ∀ u → proj₁ u < 0ℚ → ∀ {B A} → All (UR u) B → All (LR u) A → Cross B A
  cross-rise⁻ u u₁<0 = all-all {X = UR u} {Y = LR u} {R = Sorted}
    (λ {x y} p q → rise⁻ u x y u₁<0 (proj₁ p) (proj₁ q) (proj₂ p) (proj₂ q))

  cross-zero-fall : ∀ u₂ → u₂ < 0ℚ → ∀ {B A} → All Upper B → All (LF (0ℚ , u₂)) A → Cross B A
  cross-zero-fall u₂ u₂<0 = all-all {X = Upper} {Y = LF (0ℚ , u₂)} {R = Sorted}
    (λ {x y} ux q → zero-fall u₂ x y u₂<0 ux (proj₁ q) (proj₂ q))

  cross-zero-rise : ∀ u₂ → u₂ < 0ℚ → ∀ {B A} → All Lower B → All (UR (0ℚ , u₂)) A → Cross B A
  cross-zero-rise u₂ u₂<0 = all-all {X = Lower} {Y = UR (0ℚ , u₂)} {R = Sorted}
    (λ {b a} lb q → zero-rise u₂ b a u₂<0 lb (proj₁ q) (proj₂ q))

  zero-D-sorted : ∀ u₁ u₂ → u₁ ≡ 0ℚ → ∀ {B A} → AllPairs Sorted B → AllPairs Sorted A →
    All Upper B → All (LF (u₁ , u₂)) A → Lead (λ e → dot (u₁ , u₂) e < 0ℚ) B → AllPairs Sorted (B ++ A)
  zero-D-sorted .0ℚ u₂ refl sB sA uB lA l with lead-up u₂ l uB
  ... | inj₁ refl = sA
  ... | inj₂ u₂<0 = AP.++⁺ sB sA (cross-zero-fall u₂ u₂<0 uB lA)

  zero-U-sorted : ∀ u₁ u₂ → u₁ ≡ 0ℚ → ∀ {B A} → AllPairs Sorted B → AllPairs Sorted A →
    All Lower B → All (UR (u₁ , u₂)) A → Lead (λ e → 0ℚ < dot (u₁ , u₂) e) B → AllPairs Sorted (B ++ A)
  zero-U-sorted .0ℚ u₂ refl sB sA lB uA l with lead-lo u₂ l lB
  ... | inj₁ refl = sA
  ... | inj₂ u₂<0 = AP.++⁺ sB sA (cross-zero-rise u₂ u₂<0 lB uA)

  mkP : ∀ P u {EX EY EZ} → All (λ e → 0ℚ ≤ dot u e) EX → All (λ e → dot u e ≤ 0ℚ) EY →
    All (λ e → 0ℚ ≤ dot u e) EZ → edges P ≡ EX ++ EY ++ EZ → Rotation P u
  mkP P u {EX} {EY} {EZ} hX hY hZ es = record
    { c = EX ; d = EY ++ EZ ; D = EY ; U = EZ ++ EX
    ; split = es ; rot = ++-assoc EY EZ EX
    ; falling = hY ; rising = All.++⁺ hZ hX }

  mkN : ∀ P u {EX EY EZ} → All (λ e → dot u e ≤ 0ℚ) EX → All (λ e → 0ℚ ≤ dot u e) EY →
    All (λ e → dot u e ≤ 0ℚ) EZ → edges P ≡ EX ++ EY ++ EZ → Rotation P u
  mkN P u {EX} {EY} {EZ} hX hY hZ es = record
    { c = EX ++ EY ; d = EZ ; D = EZ ++ EX ; U = EY
    ; split = trans es (sym (++-assoc EX EY EZ)) ; rot = sym (++-assoc EZ EX EY)
    ; falling = All.++⁺ hZ hX ; rising = hY }

  ++-edges : ∀ P A₁ B₁ A₂ B₂ → up P ≡ A₁ ++ B₁ → lo P ≡ A₂ ++ B₂ →
    edges P ≡ A₁ ++ (B₁ ++ A₂) ++ B₂
  ++-edges P A₁ B₁ A₂ B₂ e₁ e₂ = trans (cong₂ _++_ e₁ e₂) (rearr A₁ B₁ A₂ B₂)

  -- u₁ = 0: blocks A₁ (+) B₁ (−) of up, A₂ (−) B₂ (+) of lo.
  zero-nn : ∀ u₂ {B₁ A₂ B₂ A₁} → 0ℚ ≤ u₂ → All Lower A₂ → All Upper A₁ →
    B₁ ≡ [] ⊎ u₂ < 0ℚ → B₂ ≡ [] ⊎ u₂ < 0ℚ → ZeroOrder (0ℚ , u₂) (B₁ ++ A₂) (B₂ ++ A₁)
  zero-nn u₂ {A₂ = A₂} {A₁ = A₁} h lA₂ uA₁ (inj₁ refl) (inj₁ refl) = record
    { D-zero = d-all⁻ {0ℚ , u₂} A₂ (lo⁻₀ u₂ h A₂ lA₂) ; U-zero = u-all⁺ {0ℚ , u₂} A₁ (up⁺₀ u₂ h A₁ uA₁) }
  zero-nn u₂ h _ _ (inj₂ n) _ = ⊥-elim (Q.≤⇒≯ h n)
  zero-nn u₂ h _ _ _ (inj₂ n) = ⊥-elim (Q.≤⇒≯ h n)

  zero-zero : ∀ u₂ {B₁ A₂ B₂ A₁} → All Upper B₁ → All Lower A₂ → All Lower B₂ → All Upper A₁ →
    Lead (λ e → dot (0ℚ , u₂) e < 0ℚ) B₁ → Lead (λ e → 0ℚ < dot (0ℚ , u₂) e) B₂ →
    ZeroOrder (0ℚ , u₂) (B₁ ++ A₂) (B₂ ++ A₁)
  zero-zero u₂ {B₁} {A₂} {B₂} {A₁} uB₁ lA₂ lB₂ uA₁ l₁ l₂ with Q.<-cmp u₂ 0ℚ
  ... | tri< u₂<0 _ _ = record
    { D-zero = d-cat {0ℚ , u₂} B₁ A₂ (up⁻₀ u₂ u₂<0 B₁ uB₁) (lo⁺₀ u₂ u₂<0 A₂ lA₂)
    ; U-zero = u-cat {0ℚ , u₂} B₂ A₁ (lo⁺₀ u₂ u₂<0 B₂ lB₂) (up⁻₀ u₂ u₂<0 A₁ uA₁) }
  ... | tri≈ _ eq _ = zero-nn u₂ (Q.≤-reflexive (sym eq)) lA₂ uA₁ (lead-up u₂ l₁ uB₁) (lead-lo u₂ l₂ lB₂)
  ... | tri> _ _ gt = zero-nn u₂ (Q.<⇒≤ gt) lA₂ uA₁ (lead-up u₂ l₁ uB₁) (lead-lo u₂ l₂ lB₂)

  zeros-zero : ∀ u₁ u₂ → u₁ ≡ 0ℚ → ∀ {B₁ A₂ B₂ A₁} → All Upper B₁ → All Lower A₂ → All Lower B₂ → All Upper A₁ →
    Lead (λ e → dot (u₁ , u₂) e < 0ℚ) B₁ → Lead (λ e → 0ℚ < dot (u₁ , u₂) e) B₂ →
    ZeroOrder (u₁ , u₂) (B₁ ++ A₂) (B₂ ++ A₁)
  zeros-zero .0ℚ u₂ refl uB₁ lA₂ lB₂ uA₁ l₁ l₂ = zero-zero u₂ uB₁ lA₂ lB₂ uA₁ l₁ l₂

-- Direction with u₁ ≥ 0: blocks A₁ (+) B₁ (−) of up and A₂ (−) B₂ (+) of lo.
module _ (P : Polygon) (u₁ u₂ : ℚ) (0≤u₁ : 0ℚ ≤ u₁) where
  private
    u = u₁ , u₂

  YesSplit : Set
  YesSplit = RiseSplit u (up P) × FallSplit u (lo P)

  yes-split : YesSplit
  yes-split =
    splitRise u (up P) (AP.map⁻ {R = NoRise} {f = dot u} {xs = up P} (up-noRise u (Q.≤⇒≯ 0≤u₁) (up-upper P) (up-sorted P))) ,
    splitFall u (lo P) (AP.map⁻ {R = NoFall} {f = dot u} {xs = lo P} (lo-noFall u (Q.≤⇒≯ 0≤u₁) (lo-upper P) (lo-sorted P)))

  yes-case : TOrderedRotation P u
  yes-case = assemble yes-split
    where
    assemble : YesSplit → TOrderedRotation P u
    assemble ((A₁ , B₁ , e₁ , hA₁ , hB₁ , l₁) , (A₂ , B₂ , e₂ , hA₂ , hB₂ , l₂)) = record
      { sorted = record
        { base = mkP P u hA₁ (All.++⁺ hB₁ hA₂) hB₂ (++-edges P A₁ B₁ A₂ B₂ e₁ e₂)
        ; D-sorted = D-sorted-yes
        ; U-sorted = U-sorted-yes
        }
      ; zeros = zeros-yes
      }
      where
      upA : All Upper (A₁ ++ B₁)
      upA = subst (All Upper) e₁ (up-upper P)
      loA : All Lower (A₂ ++ B₂)
      loA = subst (All Lower) e₂ (lo-upper P)
      sUp : AllPairs Sorted (A₁ ++ B₁)
      sUp = subst (AllPairs Sorted) e₁ (up-sorted P)
      sLo : AllPairs Sorted (A₂ ++ B₂)
      sLo = subst (AllPairs Sorted) e₂ (lo-sorted P)
      uA₁ = All.++⁻ˡ A₁ upA
      uB₁ = All.++⁻ʳ A₁ upA
      lA₂ = All.++⁻ˡ A₂ loA
      lB₂ = All.++⁻ʳ A₂ loA
      sA₁ = proj₁ (ap-split {R = Sorted} A₁ B₁ sUp)
      sB₁ = proj₂ (ap-split {R = Sorted} A₁ B₁ sUp)
      sA₂ = proj₁ (ap-split {R = Sorted} A₂ B₂ sLo)
      sB₂ = proj₂ (ap-split {R = Sorted} A₂ B₂ sLo)

      D-sorted-yes : AllPairs Sorted (B₁ ++ A₂)
      D-sorted-yes with Q.<-cmp 0ℚ u₁
      ... | tri< 0<u₁ _ _ = AP.++⁺ sB₁ sA₂ (cross-fall⁺ u 0<u₁ (all-zip uB₁ hB₁) (all-zip lA₂ hA₂))
      ... | tri> _ _ u₁<0 = ⊥-elim (Q.≤⇒≯ 0≤u₁ u₁<0)
      ... | tri≈ _ eq _ = zero-D-sorted u₁ u₂ (sym eq) sB₁ sA₂ uB₁ (all-zip lA₂ hA₂) l₁

      zeros-yes : ZeroOrder u (B₁ ++ A₂) (B₂ ++ A₁)
      zeros-yes with Q.<-cmp 0ℚ u₁
      ... | tri< 0<u₁ _ _ = record
        { D-zero = d-cat {u} B₁ A₂ (up⁻ u₁ u₂ 0<u₁ B₁ uB₁) (lo⁺ u₁ u₂ 0<u₁ A₂ lA₂)
        ; U-zero = u-cat {u} B₂ A₁ (lo⁺ u₁ u₂ 0<u₁ B₂ lB₂) (up⁻ u₁ u₂ 0<u₁ A₁ uA₁) }
      ... | tri> _ _ u₁<0 = ⊥-elim (Q.≤⇒≯ 0≤u₁ u₁<0)
      ... | tri≈ _ eq _ = zeros-zero u₁ u₂ (sym eq) uB₁ lA₂ lB₂ uA₁ l₁ l₂

      U-sorted-yes : AllPairs Sorted (B₂ ++ A₁)
      U-sorted-yes with Q.<-cmp 0ℚ u₁
      ... | tri< 0<u₁ _ _ = AP.++⁺ sB₂ sA₁ (cross-rise⁺ u 0<u₁ (all-zip lB₂ hB₂) (all-zip uA₁ hA₁))
      ... | tri> _ _ u₁<0 = ⊥-elim (Q.≤⇒≯ 0≤u₁ u₁<0)
      ... | tri≈ _ eq _ = zero-U-sorted u₁ u₂ (sym eq) sB₂ sA₁ lB₂ (all-zip uA₁ hA₁) l₂

-- Direction with u₁ < 0: blocks A₁ (−) B₁ (+) of up and A₂ (+) B₂ (−) of lo.
module _ (P : Polygon) (u₁ u₂ : ℚ) (u₁<0 : u₁ < 0ℚ) where
  private
    u = u₁ , u₂

  NoSplit : Set
  NoSplit = FallSplit u (up P) × RiseSplit u (lo P)

  no-split : NoSplit
  no-split =
    splitFall u (up P) (AP.map⁻ {R = NoFall} {f = dot u} {xs = up P} (up-noFall u (Q.<-asym u₁<0) (up-upper P) (up-sorted P))) ,
    splitRise u (lo P) (AP.map⁻ {R = NoRise} {f = dot u} {xs = lo P} (lo-noRise u (Q.<-asym u₁<0) (lo-upper P) (lo-sorted P)))

  no-case : TOrderedRotation P u
  no-case = assemble no-split
    where
    assemble : NoSplit → TOrderedRotation P u
    assemble ((A₁ , B₁ , e₁ , hA₁ , hB₁ , l₁) , (A₂ , B₂ , e₂ , hA₂ , hB₂ , l₂)) = record
      { sorted = record
        { base = mkN P u hA₁ (All.++⁺ hB₁ hA₂) hB₂ (++-edges P A₁ B₁ A₂ B₂ e₁ e₂)
        ; D-sorted = AP.++⁺ sB₂ sA₁ (cross-fall⁻ u u₁<0 (all-zip lB₂ hB₂) (all-zip uA₁ hA₁))
        ; U-sorted = AP.++⁺ sB₁ sA₂ (cross-rise⁻ u u₁<0 (all-zip uB₁ hB₁) (all-zip lA₂ hA₂))
        }
      ; zeros = record
        { D-zero = d-cat {u} B₂ A₁ (lo⁻ u₁ u₂ u₁<0 B₂ lB₂) (up⁺ u₁ u₂ u₁<0 A₁ uA₁)
        ; U-zero = u-cat {u} B₁ A₂ (up⁺ u₁ u₂ u₁<0 B₁ uB₁) (lo⁻ u₁ u₂ u₁<0 A₂ lA₂) }
      }
      where
      upA : All Upper (A₁ ++ B₁)
      upA = subst (All Upper) e₁ (up-upper P)
      loA : All Lower (A₂ ++ B₂)
      loA = subst (All Lower) e₂ (lo-upper P)
      sUp : AllPairs Sorted (A₁ ++ B₁)
      sUp = subst (AllPairs Sorted) e₁ (up-sorted P)
      sLo : AllPairs Sorted (A₂ ++ B₂)
      sLo = subst (AllPairs Sorted) e₂ (lo-sorted P)
      uA₁ = All.++⁻ˡ A₁ upA
      uB₁ = All.++⁻ʳ A₁ upA
      lA₂ = All.++⁻ˡ A₂ loA
      lB₂ = All.++⁻ʳ A₂ loA
      sA₁ = proj₁ (ap-split {R = Sorted} A₁ B₁ sUp)
      sB₁ = proj₂ (ap-split {R = Sorted} A₁ B₁ sUp)
      sA₂ = proj₁ (ap-split {R = Sorted} A₂ B₂ sLo)
      sB₂ = proj₂ (ap-split {R = Sorted} A₂ B₂ sLo)

-- Theorem. A polygon has a rotation to angle-sorted falling and rising blocks,
-- in which the edges parallel to the cut line are ordered in the frame
-- (⟨v,·⟩, ⟨u,·⟩) (Arithmetic.ClipZeroOrder).
t-ordered-rotation : (P : Polygon) (u : Vec) → TOrderedRotation P u
t-ordered-rotation P (u₁ , u₂) with 0ℚ Q.≤? u₁
... | yes 0≤u₁ = yes-case P u₁ u₂ 0≤u₁
... | no ¬0≤u₁ = no-case P u₁ u₂ (Q.≰⇒> ¬0≤u₁)

-- Theorem. A polygon has a rotation to angle-sorted falling and rising blocks.
sorted-rotation : (P : Polygon) (u : Vec) → SortedRotation P u
sorted-rotation P u = TOrderedRotation.sorted (t-ordered-rotation P u)
