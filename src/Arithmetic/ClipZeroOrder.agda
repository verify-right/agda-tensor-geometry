{-# OPTIONS --safe --without-K #-}
-- Order of the edges parallel to the cut line.
--
-- Fix a direction u and put v = (u₂, −u₁). An edge x with ⟨u,x⟩ = 0 is a
-- multiple of v, and ⟨v,x⟩ is its signed length along v. Two such edges
-- x, y are antiparallel when ⟨v,x⟩ and ⟨v,y⟩ have opposite signs; then
-- cross x y = 0 in both orders, so the pairwise order `Sorted`
-- (Arithmetic.ProjectionChain) does not tell their cyclic order. This module
-- records the order in the frame x ↦ (⟨v,x⟩, ⟨u,x⟩):
--
--   UOrd u x y   x before y, both parallel to v:  not ⟨v,x⟩ < 0 < ⟨v,y⟩,
--   DOrd u x y   x before y, both parallel to v:  not ⟨v,x⟩ > 0 > ⟨v,y⟩.
--
-- Sign lemma. If x is Upper and ⟨u,x⟩ = 0, then ⟨v,x⟩ ≤ 0 when u₁ > 0 or
-- (u₁ = 0 and u₂ < 0), and ⟨v,x⟩ ≥ 0 otherwise. For lower edges (neg x Upper)
-- the signs reverse. Hence a block of upper edges followed by a block of lower
-- edges (or the reverse) satisfies UOrd or DOrd as soon as the signs match
-- (`u-cat`, `d-cat`).
--
-- Proof of the sign lemma. For ⟨u,x⟩ = 0 the identity
--     u₁ ⟨v,x⟩ + ⟨u,u⟩ x₂ = u₂ ⟨u,x⟩
-- gives sign (u₁ ⟨v,x⟩) = −sign x₂, and x₂ ≥ 0 on Upper edges. If u₁ = 0 then
-- u₂x₂ = 0 and ⟨v,x⟩ = u₂x₁, and an Upper edge has x₂ > 0 (forcing u₂ = 0) or
-- x₂ = 0 < x₁.
module Arithmetic.ClipZeroOrder where

open import Arithmetic.ProjectionChain using (Vec; dot; Upper; neg)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All as All
open import Data.List.Relation.Unary.AllPairs using (AllPairs; []; _∷_)
import Data.List.Relation.Unary.AllPairs.Properties as AP
open import Data.Product.Base using (_×_; _,_)
open import Data.Rational.Base using (ℚ; 0ℚ; _+_; _-_; _*_; -_; _≤_; _<_; nonNegative; nonPositive; positive; negative)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)

-- The component along the cut line (same expression as `along` in
-- Arithmetic.ClipChordPosition).
vd : Vec → Vec → ℚ
vd (u₁ , u₂) (x₁ , x₂) = u₂ * x₁ - u₁ * x₂

Lower : Vec → Set
Lower y = Upper (neg y)

Z⁺ Z⁻ : Vec → Vec → Set
Z⁺ u x = dot u x ≡ 0ℚ → 0ℚ ≤ vd u x
Z⁻ u x = dot u x ≡ 0ℚ → vd u x ≤ 0ℚ

UOrd DOrd : Vec → Vec → Vec → Set
UOrd u x y = dot u x ≡ 0ℚ → dot u y ≡ 0ℚ → vd u x < 0ℚ → 0ℚ < vd u y → ⊥
DOrd u x y = dot u x ≡ 0ℚ → dot u y ≡ 0ℚ → 0ℚ < vd u x → vd u y < 0ℚ → ⊥

record ZeroOrder (u : Vec) (D U : List Vec) : Set where
  field
    D-zero : AllPairs (DOrd u) D
    U-zero : AllPairs (UOrd u) U

------------------------------------------------------------------------
-- Building the pairwise order from block signs

private
  uord⁺ : ∀ {u x} y → Z⁺ u x → UOrd u x y
  uord⁺ y z dx dy vx vy = Q.≤⇒≯ (z dx) vx

  uord⁻ : ∀ {u y} x → Z⁻ u y → UOrd u x y
  uord⁻ x z dx dy vx vy = Q.≤⇒≯ (z dy) vy

  dord⁻ : ∀ {u x} y → Z⁻ u x → DOrd u x y
  dord⁻ y z dx dy vx vy = Q.≤⇒≯ (z dx) vx

  dord⁺ : ∀ {u y} x → Z⁺ u y → DOrd u x y
  dord⁺ x z dx dy vx vy = Q.≤⇒≯ (z dy) vy

  ap-fst : ∀ {P : Vec → Set} {R : Vec → Vec → Set} → (∀ {x} y → P x → R x y) →
    ∀ L → All P L → AllPairs R L
  ap-fst f [] [] = []
  ap-fst f (x ∷ xs) (p ∷ ps) = All.universal (λ y → f y p) xs ∷ ap-fst f xs ps

  ap-snd : ∀ {P : Vec → Set} {R : Vec → Vec → Set} → (∀ {y} x → P y → R x y) →
    ∀ L → All P L → AllPairs R L
  ap-snd f [] [] = []
  ap-snd f (x ∷ xs) (p ∷ ps) = All.map (λ py → f x py) ps ∷ ap-snd f xs ps

-- A list of edges whose parallel members all have ⟨v,·⟩ ≥ 0 (resp. ≤ 0).
u-all⁺ : ∀ {u} L → All (Z⁺ u) L → AllPairs (UOrd u) L
u-all⁺ {u} = ap-fst {P = Z⁺ u} {R = UOrd u} (λ {x} y p → uord⁺ {u} {x} y p)

d-all⁻ : ∀ {u} L → All (Z⁻ u) L → AllPairs (DOrd u) L
d-all⁻ {u} = ap-fst {P = Z⁻ u} {R = DOrd u} (λ {x} y p → dord⁻ {u} {x} y p)

u-cat : ∀ {u} B A → All (Z⁺ u) B → All (Z⁻ u) A → AllPairs (UOrd u) (B ++ A)
u-cat {u} B A pB pA = AP.++⁺ (ap-fst {P = Z⁺ u} {R = UOrd u} (λ {x} y p → uord⁺ {u} {x} y p) B pB) (ap-snd {P = Z⁻ u} {R = UOrd u} (λ {y} x p → uord⁻ {u} {y} x p) A pA)
  (All.map {P = Z⁺ u} {Q = λ x → All (UOrd u x) A} (λ {x} pz → All.universal {P = UOrd u x} (λ y → uord⁺ {u} {x} y pz) A) pB)

d-cat : ∀ {u} B A → All (Z⁻ u) B → All (Z⁺ u) A → AllPairs (DOrd u) (B ++ A)
d-cat {u} B A pB pA = AP.++⁺ (ap-fst {P = Z⁻ u} {R = DOrd u} (λ {x} y p → dord⁻ {u} {x} y p) B pB) (ap-snd {P = Z⁺ u} {R = DOrd u} (λ {y} x p → dord⁺ {u} {y} x p) A pA)
  (All.map {P = Z⁻ u} {Q = λ x → All (DOrd u x) A} (λ {x} pz → All.universal {P = DOrd u x} (λ y → dord⁻ {u} {x} y pz) A) pB)

------------------------------------------------------------------------
-- Sign lemma

private
  nn* : ∀ {a b} → 0ℚ ≤ a → 0ℚ ≤ b → 0ℚ ≤ a * b
  nn* {a} {b} ha hb = Q.nonNegative⁻¹ (a * b) {{Q.nonNeg*nonNeg⇒nonNeg a {{nonNegative ha}} b {{nonNegative hb}}}}

  sq-nonneg : ∀ a → 0ℚ ≤ a * a
  sq-nonneg a with Q.<-cmp a 0ℚ
  ... | tri< a<0 _ _ = Q.<⇒≤ (Q.positive⁻¹ (a * a) {{Q.neg*neg⇒pos a {{negative a<0}} a {{negative a<0}}}})
  ... | tri≈ _ eq _ = Q.≤-reflexive (sym (trans (cong (_* a) eq) (Q.*-zeroˡ a)))
  ... | tri> _ _ 0<a = Q.<⇒≤ (Q.positive⁻¹ (a * a) {{Q.pos*pos⇒pos a {{positive 0<a}} a {{positive 0<a}}}})

  nn+ : ∀ {a b} → 0ℚ ≤ a → 0ℚ ≤ b → 0ℚ ≤ a + b
  nn+ ha hb = Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityˡ 0ℚ))) (Q.+-mono-≤ ha hb)

  up₂ : ∀ {x₁ x₂} → Upper (x₁ , x₂) → 0ℚ ≤ x₂
  up₂ (inj₁ h) = Q.<⇒≤ h
  up₂ (inj₂ (refl , _)) = Q.≤-refl

  pos-div′ : ∀ {a b} → 0ℚ < a → a * b ≤ 0ℚ → b ≤ 0ℚ
  pos-div′ {a} {b} 0<a h with Q.<-cmp b 0ℚ
  ... | tri< b<0 _ _ = Q.<⇒≤ b<0
  ... | tri≈ _ eq _ = Q.≤-reflexive eq
  ... | tri> _ _ 0<b = ⊥-elim (Q.≤⇒≯ h (Q.positive⁻¹ (a * b) {{Q.pos*pos⇒pos a {{positive 0<a}} b {{positive 0<b}}}}))

  neg-div : ∀ {a b} → a < 0ℚ → a * b ≤ 0ℚ → 0ℚ ≤ b
  neg-div {a} {b} a<0 h with Q.<-cmp b 0ℚ
  ... | tri< b<0 _ _ = ⊥-elim (Q.≤⇒≯ h
        (Q.positive⁻¹ (a * b) {{Q.neg*neg⇒pos a {{negative a<0}} b {{negative b<0}}}}))
  ... | tri≈ _ eq _ = Q.≤-reflexive (sym eq)
  ... | tri> _ _ gt = Q.<⇒≤ gt

  -- a + b = 0 with b ≥ 0 gives a ≤ 0.
  sum0 : ∀ {a b} → a + b ≡ 0ℚ → 0ℚ ≤ b → a ≤ 0ℚ
  sum0 {a} {b} h hb = subst (_≤ 0ℚ) (sym (from-sum a b h)) (Q.neg-antimono-≤ hb)
    where
    from-sum : ∀ a b → a + b ≡ 0ℚ → a ≡ - b
    from-sum a b h = trans (lem a b) (trans (cong (_+ (- b)) h) (Q.+-identityˡ (- b)))
      where
      lem : ∀ a b → a ≡ (a + b) + (- b)
      lem = solve-∀

  key : ∀ u₁ u₂ x₁ x₂ → u₁ * (u₂ * x₁ - u₁ * x₂) + (u₁ * u₁ + u₂ * u₂) * x₂ ≡ u₂ * (u₁ * x₁ + u₂ * x₂)
  key = solve-∀

  n≥0 : ∀ u₁ u₂ → 0ℚ ≤ u₁ * u₁ + u₂ * u₂
  n≥0 u₁ u₂ = nn+ (sq-nonneg u₁) (sq-nonneg u₂)

  -- u₁ ⟨v,x⟩ ≤ 0 on parallel upper edges.
  key≤ : ∀ u₁ u₂ x₁ x₂ → 0ℚ ≤ x₂ → u₁ * x₁ + u₂ * x₂ ≡ 0ℚ → u₁ * (u₂ * x₁ - u₁ * x₂) ≤ 0ℚ
  key≤ u₁ u₂ x₁ x₂ 0≤x₂ d = sum0 (trans (key u₁ u₂ x₁ x₂) (trans (cong (u₂ *_) d) (Q.*-zeroʳ u₂)))
    (nn* (n≥0 u₁ u₂) 0≤x₂)

up-pos : ∀ {u₁ u₂ x} → 0ℚ < u₁ → Upper x → Z⁻ (u₁ , u₂) x
up-pos {u₁} {u₂} {x₁ , x₂} 0<u₁ ux d = pos-div′ 0<u₁ (key≤ u₁ u₂ x₁ x₂ (up₂ ux) d)

up-neg : ∀ {u₁ u₂ x} → u₁ < 0ℚ → Upper x → Z⁺ (u₁ , u₂) x
up-neg {u₁} {u₂} {x₁ , x₂} u₁<0 ux d = neg-div u₁<0 (key≤ u₁ u₂ x₁ x₂ (up₂ ux) d)

private
  -- With u₁ = 0: u₂x₂ = 0 and ⟨v,x⟩ = u₂x₁.
  z-dot : ∀ u₂ x₁ x₂ → 0ℚ * x₁ + u₂ * x₂ ≡ u₂ * x₂
  z-dot u₂ x₁ x₂ = trans (cong (_+ u₂ * x₂) (Q.*-zeroˡ x₁)) (Q.+-identityˡ _)

  z-vd : ∀ u₂ x₁ x₂ → u₂ * x₁ - 0ℚ * x₂ ≡ u₂ * x₁
  z-vd = solve-∀

  np* : ∀ {a b} → 0ℚ ≤ a → b ≤ 0ℚ → a * b ≤ 0ℚ
  np* {a} {b} ha hb = Q.nonPositive⁻¹ (a * b) {{Q.nonNeg*nonPos⇒nonPos a {{nonNegative ha}} b {{nonPositive hb}}}}

  pn* : ∀ {a b} → a ≤ 0ℚ → 0ℚ ≤ b → a * b ≤ 0ℚ
  pn* {a} {b} ha hb = subst (_≤ 0ℚ) (Q.*-comm b a) (np* hb ha)

  -- u₂x₂ = 0 with x₂ > 0 forces u₂ = 0.
  zero-factor : ∀ {a b} → 0ℚ < b → a * b ≡ 0ℚ → a ≡ 0ℚ
  zero-factor {a} {b} 0<b p with Q.<-cmp a 0ℚ
  ... | tri< a<0 _ _ = ⊥-elim (Q.<-irrefl p (Q.negative⁻¹ (a * b) {{Q.neg*pos⇒neg a {{negative a<0}} b {{positive 0<b}}}}))
  ... | tri≈ _ eq _ = eq
  ... | tri> _ _ 0<a = ⊥-elim (Q.<-irrefl (sym p) (Q.positive⁻¹ (a * b) {{Q.pos*pos⇒pos a {{positive 0<a}} b {{positive 0<b}}}}))

up-z⁻ : ∀ {u₂ x} → u₂ < 0ℚ → Upper x → Z⁻ (0ℚ , u₂) x
up-z⁻ {u₂} {x₁ , x₂} u₂<0 (inj₁ 0<x₂) d = ⊥-elim (Q.<-irrefl (trans (sym (z-dot u₂ x₁ x₂)) d)
  (Q.negative⁻¹ (u₂ * x₂) {{Q.neg*pos⇒neg u₂ {{negative u₂<0}} x₂ {{positive 0<x₂}}}}))
up-z⁻ {u₂} {x₁ , x₂} u₂<0 (inj₂ (_ , 0<x₁)) d =
  subst (_≤ 0ℚ) (sym (z-vd u₂ x₁ x₂)) (pn* (Q.<⇒≤ u₂<0) (Q.<⇒≤ 0<x₁))

up-z⁺ : ∀ {u₂ x} → 0ℚ ≤ u₂ → Upper x → Z⁺ (0ℚ , u₂) x
up-z⁺ {u₂} {x₁ , x₂} 0≤u₂ (inj₁ 0<x₂) d =
  subst (0ℚ ≤_) (sym (z-vd u₂ x₁ x₂)) (Q.≤-reflexive (sym (trans (cong (_* x₁) e) (Q.*-zeroˡ x₁))))
  where
  e : u₂ ≡ 0ℚ
  e = zero-factor 0<x₂ (trans (sym (z-dot u₂ x₁ x₂)) d)
up-z⁺ {u₂} {x₁ , x₂} 0≤u₂ (inj₂ (_ , 0<x₁)) d =
  subst (0ℚ ≤_) (sym (z-vd u₂ x₁ x₂)) (nn* 0≤u₂ (Q.<⇒≤ 0<x₁))

-- Lower edges: negate.
private
  dot-neg′ : ∀ u₁ u₂ x₁ x₂ → u₁ * (- x₁) + u₂ * (- x₂) ≡ - (u₁ * x₁ + u₂ * x₂)
  dot-neg′ = solve-∀

  vd-neg′ : ∀ u₁ u₂ x₁ x₂ → u₂ * (- x₁) - u₁ * (- x₂) ≡ - (u₂ * x₁ - u₁ * x₂)
  vd-neg′ = solve-∀

  neg0 : - 0ℚ ≡ 0ℚ
  neg0 = refl

  neg-neg′ : ∀ a → - (- a) ≡ a
  neg-neg′ = solve-∀

  flip≤ : ∀ {a} → 0ℚ ≤ - a → a ≤ 0ℚ
  flip≤ {a} h = subst₂′ (Q.neg-antimono-≤ h)
    where
    subst₂′ : - (- a) ≤ - 0ℚ → a ≤ 0ℚ
    subst₂′ k = subst (_≤ 0ℚ) (neg-neg′ a) k

  flip≥ : ∀ {a} → - a ≤ 0ℚ → 0ℚ ≤ a
  flip≥ {a} h = subst (0ℚ ≤_) (neg-neg′ a) (Q.neg-antimono-≤ h)

-- A lower edge x has ⟨v,x⟩ of the opposite sign to its negative.
lo-⁻ : ∀ {u x} → Z⁺ u (neg x) → Z⁻ u x
lo-⁻ {u₁ , u₂} {x₁ , x₂} z d =
  flip≤ (subst (0ℚ ≤_) (vd-neg′ u₁ u₂ x₁ x₂) (z (trans (dot-neg′ u₁ u₂ x₁ x₂) (trans (cong -_ d) neg0))))

lo-⁺ : ∀ {u x} → Z⁻ u (neg x) → Z⁺ u x
lo-⁺ {u₁ , u₂} {x₁ , x₂} z d =
  flip≥ (subst (_≤ 0ℚ) (vd-neg′ u₁ u₂ x₁ x₂) (z (trans (dot-neg′ u₁ u₂ x₁ x₂) (trans (cong -_ d) neg0))))

------------------------------------------------------------------------
-- Block versions

up⁻ : ∀ u₁ u₂ → 0ℚ < u₁ → ∀ L → All Upper L → All (Z⁻ (u₁ , u₂)) L
up⁻ u₁ u₂ h [] [] = []
up⁻ u₁ u₂ h (x ∷ L) (p ∷ ps) = up-pos {u₁} {u₂} {x} h p ∷ up⁻ u₁ u₂ h L ps

lo⁺ : ∀ u₁ u₂ → 0ℚ < u₁ → ∀ L → All Lower L → All (Z⁺ (u₁ , u₂)) L
lo⁺ u₁ u₂ h [] [] = []
lo⁺ u₁ u₂ h (x ∷ L) (p ∷ ps) = lo-⁺ {u₁ , u₂} {x} (up-pos {u₁} {u₂} {neg x} h p) ∷ lo⁺ u₁ u₂ h L ps

up⁺ : ∀ u₁ u₂ → u₁ < 0ℚ → ∀ L → All Upper L → All (Z⁺ (u₁ , u₂)) L
up⁺ u₁ u₂ h [] [] = []
up⁺ u₁ u₂ h (x ∷ L) (p ∷ ps) = up-neg {u₁} {u₂} {x} h p ∷ up⁺ u₁ u₂ h L ps

lo⁻ : ∀ u₁ u₂ → u₁ < 0ℚ → ∀ L → All Lower L → All (Z⁻ (u₁ , u₂)) L
lo⁻ u₁ u₂ h [] [] = []
lo⁻ u₁ u₂ h (x ∷ L) (p ∷ ps) = lo-⁻ {u₁ , u₂} {x} (up-neg {u₁} {u₂} {neg x} h p) ∷ lo⁻ u₁ u₂ h L ps

-- u₁ = 0.
up⁻₀ : ∀ u₂ → u₂ < 0ℚ → ∀ L → All Upper L → All (Z⁻ (0ℚ , u₂)) L
up⁻₀ u₂ h [] [] = []
up⁻₀ u₂ h (x ∷ L) (p ∷ ps) = up-z⁻ {u₂} {x} h p ∷ up⁻₀ u₂ h L ps

lo⁺₀ : ∀ u₂ → u₂ < 0ℚ → ∀ L → All Lower L → All (Z⁺ (0ℚ , u₂)) L
lo⁺₀ u₂ h [] [] = []
lo⁺₀ u₂ h (x ∷ L) (p ∷ ps) = lo-⁺ {0ℚ , u₂} {x} (up-z⁻ {u₂} {neg x} h p) ∷ lo⁺₀ u₂ h L ps

up⁺₀ : ∀ u₂ → 0ℚ ≤ u₂ → ∀ L → All Upper L → All (Z⁺ (0ℚ , u₂)) L
up⁺₀ u₂ h [] [] = []
up⁺₀ u₂ h (x ∷ L) (p ∷ ps) = up-z⁺ {u₂} {x} h p ∷ up⁺₀ u₂ h L ps

lo⁻₀ : ∀ u₂ → 0ℚ ≤ u₂ → ∀ L → All Lower L → All (Z⁻ (0ℚ , u₂)) L
lo⁻₀ u₂ h [] [] = []
lo⁻₀ u₂ h (x ∷ L) (p ∷ ps) = lo-⁻ {0ℚ , u₂} {x} (up-z⁺ {u₂} {neg x} h p) ∷ lo⁻₀ u₂ h L ps
