{-# OPTIONS --safe --without-K #-}
-- Order facts for an angle-sorted window around a cut direction.
--
-- Fix a direction u with ⟨u,u⟩ > 0 and put v = (u₂, −u₁). Call u of
-- pattern A when u₁ > 0 or (u₁ = 0 and u₂ < 0). For pattern A:
--
--   `no-lu-fall`   in a falling list (⟨u,·⟩ ≤ 0) that is `Sorted` and `DOrd`,
--                  no lower edge precedes an upper edge;
--   `no-ul-rise`   in a rising list that is `Sorted` and `UOrd`, no upper edge
--                  precedes a lower edge;
--   `rise-fall-up` a rising upper edge y and a falling upper edge x satisfy
--                  Sorted y x;
--   `fall-rise-lo` a falling lower edge x and a rising lower edge y satisfy
--                  Sorted x y;
--   `chord-lower`  a nonzero edge with ⟨u,·⟩ = 0 and ⟨v,·⟩ ≥ 0 is lower.
--
-- Proof of `no-lu-fall`. If Sorted y x for a lower y and an upper x, the Cramer
-- identity cross y x · u₁ = ⟨u,y⟩x₂ − ⟨u,x⟩y₂ has two terms ≤ 0, so both
-- vanish; with the signs of Upper and Lower this forces ⟨u,x⟩ = ⟨u,y⟩ = 0. By
-- the sign lemma of Arithmetic.ClipZeroOrder, ⟨v,x⟩ < 0 < ⟨v,y⟩, which DOrd
-- excludes. For u₁ = 0 the same argument is a direct computation. The rising
-- statements follow by replacing every edge by its negative.
module Arithmetic.ClipArcsArith where

open import Arithmetic.ClipRotateSorted as CRS using ()
open CRS.Arith using (nn*; np*; pn*; pp*; nonneg; nonpos; neg-div; neg-div′; up₂; lo₂; cramer; by⁺; neg-inv)
open CRS.Pairs using (nn+; pp+; lower₂; upper₁; fall⁺; zero-fall; rise⁺; zero-rise)
open import Arithmetic.ClipZeroOrder using (vd; Lower; Z⁺; Z⁻; UOrd; DOrd; up-pos; up-z⁻; lo-⁺)
open import Arithmetic.ProjectionChain using (Vec; Upper; Sorted; dot; cross; neg)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; _+_; _-_; _*_; -_; _≤_; _<_; positive; negative)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)

-- Pattern A.
PA : Vec → Set
PA (u₁ , u₂) = 0ℚ < u₁ ⊎ (u₁ ≡ 0ℚ × u₂ < 0ℚ)

------------------------------------------------------------------------
-- Arithmetic helpers

private
  -- a product of rationals is zero only if a factor is
  zp : ∀ {a b} → a * b ≡ 0ℚ → a ≡ 0ℚ ⊎ b ≡ 0ℚ
  zp {a} {b} h with Q.<-cmp a 0ℚ
  ... | tri≈ _ eq _ = inj₁ eq
  ... | tri< a<0 _ _ with Q.<-cmp b 0ℚ
  ...   | tri≈ _ eq _ = inj₂ eq
  ...   | tri< b<0 _ _ = ⊥-elim (Q.<-irrefl (sym h) (Q.positive⁻¹ (a * b) {{Q.neg*neg⇒pos a {{negative a<0}} b {{negative b<0}}}}))
  ...   | tri> _ _ 0<b = ⊥-elim (Q.<-irrefl h (Q.negative⁻¹ (a * b) {{Q.neg*pos⇒neg a {{negative a<0}} b {{positive 0<b}}}}))
  zp {a} {b} h | tri> _ _ 0<a with Q.<-cmp b 0ℚ
  ... | tri≈ _ eq _ = inj₂ eq
  ... | tri< b<0 _ _ = ⊥-elim (Q.<-irrefl h (Q.negative⁻¹ (a * b) {{Q.pos*neg⇒neg a {{positive 0<a}} b {{negative b<0}}}}))
  ... | tri> _ _ 0<b = ⊥-elim (Q.<-irrefl (sym h) (Q.positive⁻¹ (a * b) {{Q.pos*pos⇒pos a {{positive 0<a}} b {{positive 0<b}}}}))

  pos* : ∀ {a b} → 0ℚ < a → 0ℚ < b → 0ℚ < a * b
  pos* {a} {b} 0<a 0<b = Q.positive⁻¹ (a * b) {{Q.pos*pos⇒pos a {{positive 0<a}} b {{positive 0<b}}}}

  -- p ≤ 0, q ≤ 0 and 0 ≤ p + q give p = 0 and q = 0.
  sum-zero : ∀ {p q} → p ≤ 0ℚ → q ≤ 0ℚ → 0ℚ ≤ p + q → p ≡ 0ℚ × q ≡ 0ℚ
  sum-zero {p} {q} hp hq h = Q.≤-antisym hp 0≤p , Q.≤-antisym hq 0≤q
    where
    0≤p : 0ℚ ≤ p
    0≤p = Q.≤-trans h (Q.≤-trans (Q.+-monoʳ-≤ p hq) (Q.≤-reflexive (Q.+-identityʳ p)))
    0≤q : 0ℚ ≤ q
    0≤q = Q.≤-trans h (Q.≤-trans (Q.+-monoˡ-≤ q hp) (Q.≤-reflexive (Q.+-identityˡ q)))

  neg0 : ∀ {a} → - a ≡ 0ℚ → a ≡ 0ℚ
  neg0 {a} h = trans (sym (neg-inv a)) (cong -_ h)

  neg<0 : ∀ {a} → 0ℚ < - a → a < 0ℚ
  neg<0 {a} h = subst (_< 0ℚ) (neg-inv a) (Q.neg-antimono-< h)

  up-nz : ∀ {x} → Upper x → x ≡ (0ℚ , 0ℚ) → ⊥
  up-nz (inj₁ h) refl = Q.<-irrefl refl h
  up-nz (inj₂ (_ , h)) refl = Q.<-irrefl refl h

  lo-nz : ∀ {x} → Lower x → x ≡ (0ℚ , 0ℚ) → ⊥
  lo-nz {x} l e = up-nz l (cong neg e)

  -- a vector with ⟨u,x⟩ = ⟨v,x⟩ = 0 is zero
  T-inj : ∀ {u x} → 0ℚ < dot u u → dot u x ≡ 0ℚ → vd u x ≡ 0ℚ → x ≡ (0ℚ , 0ℚ)
  T-inj {u₁ , u₂} {x₁ , x₂} 0<n g v = cong₂ _,_ (zf (trans (i₁ u₁ u₂ x₁ x₂) r₁)) (zf (trans (i₂ u₁ u₂ x₁ x₂) r₂))
    where
    i₁ : ∀ u₁ u₂ x₁ x₂ → (u₁ * u₁ + u₂ * u₂) * x₁ ≡ u₁ * (u₁ * x₁ + u₂ * x₂) + u₂ * (u₂ * x₁ - u₁ * x₂)
    i₁ = solve-∀
    i₂ : ∀ u₁ u₂ x₁ x₂ → (u₁ * u₁ + u₂ * u₂) * x₂ ≡ u₂ * (u₁ * x₁ + u₂ * x₂) - u₁ * (u₂ * x₁ - u₁ * x₂)
    i₂ = solve-∀
    r₁ : u₁ * (u₁ * x₁ + u₂ * x₂) + u₂ * (u₂ * x₁ - u₁ * x₂) ≡ 0ℚ
    r₁ = trans (cong₂ _+_ (trans (cong (u₁ *_) g) (Q.*-zeroʳ u₁)) (trans (cong (u₂ *_) v) (Q.*-zeroʳ u₂))) (Q.+-identityˡ 0ℚ)
    r₂ : u₂ * (u₁ * x₁ + u₂ * x₂) - u₁ * (u₂ * x₁ - u₁ * x₂) ≡ 0ℚ
    r₂ = trans (cong₂ _-_ (trans (cong (u₂ *_) g) (Q.*-zeroʳ u₂)) (trans (cong (u₁ *_) v) (Q.*-zeroʳ u₁))) (Q.+-identityˡ (- 0ℚ))
    zf : ∀ {b} → (u₁ * u₁ + u₂ * u₂) * b ≡ 0ℚ → b ≡ 0ℚ
    zf {b} h with zp {u₁ * u₁ + u₂ * u₂} {b} h
    ... | inj₁ n0 = ⊥-elim (Q.<-irrefl (sym n0) 0<n)
    ... | inj₂ b0 = b0

  -- strict signs of ⟨v,·⟩
  strict⁻ : ∀ {u x} → 0ℚ < dot u u → Upper x → dot u x ≡ 0ℚ → vd u x ≤ 0ℚ → vd u x < 0ℚ
  strict⁻ {u} {x} 0<n ux g h with Q.<-cmp (vd u x) 0ℚ
  ... | tri< lt _ _ = lt
  ... | tri≈ _ eq _ = ⊥-elim (up-nz ux (T-inj {u} {x} 0<n g eq))
  ... | tri> _ _ gt = ⊥-elim (Q.≤⇒≯ h gt)

  strict⁺ : ∀ {u x} → 0ℚ < dot u u → Lower x → dot u x ≡ 0ℚ → 0ℚ ≤ vd u x → 0ℚ < vd u x
  strict⁺ {u} {x} 0<n lx g h with Q.<-cmp 0ℚ (vd u x)
  ... | tri< lt _ _ = lt
  ... | tri≈ _ eq _ = ⊥-elim (lo-nz lx (T-inj {u} {x} 0<n g (sym eq)))
  ... | tri> _ _ gt = ⊥-elim (Q.≤⇒≯ h gt)

  -- ⟨u,u⟩ > 0 and pattern A fix the sign of ⟨v,·⟩ on parallel edges
  pa-up : ∀ {u x} → PA u → Upper x → Z⁻ u x
  pa-up {u₁ , u₂} (inj₁ 0<u₁) ux = up-pos {u₁} {u₂} 0<u₁ ux
  pa-up {.0ℚ , u₂} (inj₂ (refl , u₂<0)) ux = up-z⁻ {u₂} u₂<0 ux

  pa-lo : ∀ {u x} → PA u → Lower x → Z⁺ u x
  pa-lo {u₁ , u₂} (inj₁ 0<u₁) lx = lo-⁺ {u₁ , u₂} (up-pos {u₁} {u₂} 0<u₁ lx)
  pa-lo {.0ℚ , u₂} (inj₂ (refl , u₂<0)) lx = lo-⁺ {0ℚ , u₂} (up-z⁻ {u₂} u₂<0 lx)

  -- Lower y with y₂ = 0 has y₁ < 0.
  lo₁ : ∀ {y₁ y₂} → Lower (y₁ , y₂) → y₂ ≡ 0ℚ → y₁ < 0ℚ
  lo₁ {y₁} {y₂} l e = neg<0 (upper₁ l (cong -_ e))

  dot-z : ∀ u₂ x₁ → 0ℚ * x₁ + u₂ * 0ℚ ≡ 0ℚ
  dot-z u₂ x₁ = trans (cong₂ _+_ (Q.*-zeroˡ x₁) (Q.*-zeroʳ u₂)) (Q.+-identityˡ 0ℚ)

------------------------------------------------------------------------
-- Falling lists: no lower edge before an upper edge

private
  -- both projections vanish, u₁ > 0
  both0⁺ : ∀ u₁ u₂ x₁ x₂ y₁ y₂ → 0ℚ < u₁ → Upper (x₁ , x₂) → Lower (y₁ , y₂) →
    dot (u₁ , u₂) (x₁ , x₂) ≤ 0ℚ → dot (u₁ , u₂) (y₁ , y₂) ≤ 0ℚ → Sorted (y₁ , y₂) (x₁ , x₂) →
    dot (u₁ , u₂) (x₁ , x₂) ≡ 0ℚ × dot (u₁ , u₂) (y₁ , y₂) ≡ 0ℚ
  both0⁺ u₁ u₂ x₁ x₂ y₁ y₂ 0<u₁ ux ly gx gy s = go (zp {h} {x₂} p0) (zp {(- g)} {y₂} q0)
    where
    g = u₁ * x₁ + u₂ * x₂
    h = u₁ * y₁ + u₂ * y₂
    0≤pq : 0ℚ ≤ h * x₂ + (- g) * y₂
    0≤pq = subst (0ℚ ≤_) (cramer u₁ u₂ y₁ y₂ x₁ x₂) (nn* s (Q.<⇒≤ 0<u₁))
    p≤0 : h * x₂ ≤ 0ℚ
    p≤0 = pn* gy (up₂ ux)
    q≤0 : (- g) * y₂ ≤ 0ℚ
    q≤0 = np* (nonneg gx) (lower₂ {y₁ , y₂} ly)
    p0 : h * x₂ ≡ 0ℚ
    p0 = proj₁ (sum-zero p≤0 q≤0 0≤pq)
    q0 : (- g) * y₂ ≡ 0ℚ
    q0 = proj₂ (sum-zero p≤0 q≤0 0≤pq)
    -- x₂ = 0 makes ⟨u,x⟩ positive
    x-pos : x₂ ≡ 0ℚ → 0ℚ < g
    x-pos e = subst (0ℚ <_) (sym (trans (cong (u₁ * x₁ +_) (trans (cong (u₂ *_) e) (Q.*-zeroʳ u₂))) (Q.+-identityʳ (u₁ * x₁))))
      (pos* 0<u₁ (upper₁ ux e))
    -- y₂ = 0 makes ⟨u,y⟩ negative
    y-neg : y₂ ≡ 0ℚ → h < 0ℚ
    y-neg e = subst (_< 0ℚ) (sym (trans (cong (u₁ * y₁ +_) (trans (cong (u₂ *_) e) (Q.*-zeroʳ u₂))) (Q.+-identityʳ (u₁ * y₁))))
      (Q.negative⁻¹ (u₁ * y₁) {{Q.pos*neg⇒neg u₁ {{positive 0<u₁}} y₁ {{negative (lo₁ {y₁} {y₂} ly e)}}}})
    go : h ≡ 0ℚ ⊎ x₂ ≡ 0ℚ → - g ≡ 0ℚ ⊎ y₂ ≡ 0ℚ → dot (u₁ , u₂) (x₁ , x₂) ≡ 0ℚ × dot (u₁ , u₂) (y₁ , y₂) ≡ 0ℚ
    go (inj₁ h0) (inj₁ g0) = neg0 g0 , h0
    go (inj₂ x0) _ = ⊥-elim (Q.≤⇒≯ gx (x-pos x0))
    go (inj₁ h0) (inj₂ y0) = ⊥-elim (Q.<-irrefl h0 (y-neg y0))

  -- both projections vanish, u₁ = 0 and u₂ < 0
  both0⁰ : ∀ u₂ x₁ x₂ y₁ y₂ → u₂ < 0ℚ → Upper (x₁ , x₂) → Lower (y₁ , y₂) →
    dot (0ℚ , u₂) (y₁ , y₂) ≤ 0ℚ → Sorted (y₁ , y₂) (x₁ , x₂) →
    dot (0ℚ , u₂) (x₁ , x₂) ≡ 0ℚ × dot (0ℚ , u₂) (y₁ , y₂) ≡ 0ℚ
  both0⁰ u₂ x₁ x₂ y₁ y₂ u₂<0 ux ly gy s = trans (cong (0ℚ * x₁ +_) (cong (u₂ *_) x₂0)) (dot-z u₂ x₁) ,
    trans (cong (0ℚ * y₁ +_) (cong (u₂ *_) y₂0)) (dot-z u₂ y₁)
    where
    z : ∀ a b → 0ℚ * a + u₂ * b ≡ u₂ * b
    z a b = trans (cong (_+ u₂ * b) (Q.*-zeroˡ a)) (Q.+-identityˡ _)
    0≤y₂ : 0ℚ ≤ y₂
    0≤y₂ = neg-div u₂<0 (subst (_≤ 0ℚ) (z y₁ y₂) gy)
    y₂0 : y₂ ≡ 0ℚ
    y₂0 = Q.≤-antisym (lower₂ {y₁ , y₂} ly) 0≤y₂
    y₁<0 : y₁ < 0ℚ
    y₁<0 = lo₁ {y₁} {y₂} ly y₂0
    s′ : 0ℚ ≤ y₁ * x₂
    s′ = subst (0ℚ ≤_) (trans (cong (λ w → y₁ * x₂ - w * x₁) y₂0) (lem y₁ x₂ x₁)) s
      where
      lem : ∀ a b c → a * b - 0ℚ * c ≡ a * b
      lem = solve-∀
    x₂≤0 : x₂ ≤ 0ℚ
    x₂≤0 = neg-div′ y₁<0 s′
    x₂0 : x₂ ≡ 0ℚ
    x₂0 = Q.≤-antisym x₂≤0 (up₂ ux)

-- In a falling list that is Sorted and DOrd no lower edge precedes an upper edge.
no-lu-fall : ∀ {u} → PA u → 0ℚ < dot u u → ∀ {x y} → Upper x → Lower y →
  dot u x ≤ 0ℚ → dot u y ≤ 0ℚ → Sorted y x → DOrd u y x → ⊥
no-lu-fall {u₁ , u₂} pa 0<n {x₁ , x₂} {y₁ , y₂} ux ly gx gy s d = fin both
  where
  both : dot (u₁ , u₂) (x₁ , x₂) ≡ 0ℚ × dot (u₁ , u₂) (y₁ , y₂) ≡ 0ℚ
  both = pick pa
    where
    pick : PA (u₁ , u₂) → _
    pick (inj₁ 0<u₁) = both0⁺ u₁ u₂ x₁ x₂ y₁ y₂ 0<u₁ ux ly gx gy s
    pick (inj₂ (refl , u₂<0)) = both0⁰ u₂ x₁ x₂ y₁ y₂ u₂<0 ux ly gy s
  fin : dot (u₁ , u₂) (x₁ , x₂) ≡ 0ℚ × dot (u₁ , u₂) (y₁ , y₂) ≡ 0ℚ → ⊥
  fin (g0 , h0) = d h0 g0
    (strict⁺ {u₁ , u₂} {y₁ , y₂} 0<n ly h0 (pa-lo {u₁ , u₂} {y₁ , y₂} pa ly h0))
    (strict⁻ {u₁ , u₂} {x₁ , x₂} 0<n ux g0 (pa-up {u₁ , u₂} {x₁ , x₂} pa ux g0))

------------------------------------------------------------------------
-- Rising and falling upper edges, and the negation symmetry

dot-neg : ∀ u x → dot u (neg x) ≡ - dot u x
dot-neg (u₁ , u₂) (x₁ , x₂) = lem u₁ u₂ x₁ x₂
  where
  lem : ∀ u₁ u₂ x₁ x₂ → u₁ * (- x₁) + u₂ * (- x₂) ≡ - (u₁ * x₁ + u₂ * x₂)
  lem = solve-∀

vd-neg : ∀ u x → vd u (neg x) ≡ - vd u x
vd-neg (u₁ , u₂) (x₁ , x₂) = lem u₁ u₂ x₁ x₂
  where
  lem : ∀ u₁ u₂ x₁ x₂ → u₂ * (- x₁) - u₁ * (- x₂) ≡ - (u₂ * x₁ - u₁ * x₂)
  lem = solve-∀

neg-neg-v : ∀ x → neg (neg x) ≡ x
neg-neg-v (x₁ , x₂) = cong₂ _,_ (neg-inv x₁) (neg-inv x₂)

up-lo : ∀ {x} → Upper x → Lower (neg x)
up-lo {x} ux = subst Upper (sym (neg-neg-v x)) ux

-- Sorted is invariant under negating both edges.
sorted-neg : ∀ x y → Sorted x y → Sorted (neg x) (neg y)
sorted-neg (x₁ , x₂) (y₁ , y₂) = subst (0ℚ ≤_) (sym (lem x₁ x₂ y₁ y₂))
  where
  lem : ∀ x₁ x₂ y₁ y₂ → (- x₁) * (- y₂) - (- x₂) * (- y₁) ≡ x₁ * y₂ - x₂ * y₁
  lem = solve-∀

sorted-neg⁻ : ∀ x y → Sorted (neg x) (neg y) → Sorted x y
sorted-neg⁻ (x₁ , x₂) (y₁ , y₂) = subst (0ℚ ≤_) (lem x₁ x₂ y₁ y₂)
  where
  lem : ∀ x₁ x₂ y₁ y₂ → (- x₁) * (- y₂) - (- x₂) * (- y₁) ≡ x₁ * y₂ - x₂ * y₁
  lem = solve-∀

pos-neg : ∀ {a} → - a < 0ℚ → 0ℚ < a
pos-neg {a} h = subst (0ℚ <_) (neg-inv a) (Q.neg-antimono-< h)

-- A rising upper edge y precedes a falling upper edge x.
rise-fall-up : ∀ {u} → PA u → ∀ {x y} → Upper y → 0ℚ ≤ dot u y → Upper x → dot u x ≤ 0ℚ → Sorted y x
rise-fall-up {u₁ , u₂} pa {x₁ , x₂} {y₁ , y₂} uy gy ux gx = pick pa
  where
  pick : PA (u₁ , u₂) → Sorted (y₁ , y₂) (x₁ , x₂)
  pick (inj₁ 0<u₁) = by⁺ u₁ u₂ y₁ y₂ x₁ x₂ 0<u₁ (nn+ (nn* gy (up₂ ux)) (nn* (nonneg gx) (up₂ uy)))
  pick (inj₂ (refl , u₂<0)) = subst (0ℚ ≤_) (sym (trans (cong (λ w → y₁ * x₂ - w * x₁) y₂0) (lem y₁ x₂ x₁)))
    (nn* (Q.<⇒≤ (upper₁ uy y₂0)) (up₂ ux))
    where
    lem : ∀ a b c → a * b - 0ℚ * c ≡ a * b
    lem = solve-∀
    z : 0ℚ * y₁ + u₂ * y₂ ≡ u₂ * y₂
    z = trans (cong (_+ u₂ * y₂) (Q.*-zeroˡ y₁)) (Q.+-identityˡ _)
    y₂≤0 : y₂ ≤ 0ℚ
    y₂≤0 = neg-div′ u₂<0 (subst (0ℚ ≤_) z gy)
    y₂0 : y₂ ≡ 0ℚ
    y₂0 = Q.≤-antisym y₂≤0 (up₂ uy)

-- A falling lower edge x precedes a rising lower edge y.
fall-rise-lo : ∀ {u} → PA u → ∀ {x y} → Lower x → dot u x ≤ 0ℚ → Lower y → 0ℚ ≤ dot u y → Sorted x y
fall-rise-lo {u} pa {x} {y} lx gx ly gy = sorted-neg⁻ x y
  (rise-fall-up {u} pa {neg y} {neg x} lx (subst (0ℚ ≤_) (sym (dot-neg u x)) (nonneg gx))
    ly (subst (_≤ 0ℚ) (sym (dot-neg u y)) (nonpos gy)))

-- In a rising list that is Sorted and UOrd no upper edge precedes a lower edge.
no-ul-rise : ∀ {u} → PA u → 0ℚ < dot u u → ∀ {a b} → Upper a → Lower b →
  0ℚ ≤ dot u a → 0ℚ ≤ dot u b → Sorted a b → UOrd u a b → ⊥
no-ul-rise {u} pa 0<n {a} {b} ua lb ga gb s uo =
  no-lu-fall {u} pa 0<n {neg b} {neg a} lb (up-lo ua)
    (subst (_≤ 0ℚ) (sym (dot-neg u b)) (nonpos gb)) (subst (_≤ 0ℚ) (sym (dot-neg u a)) (nonpos ga))
    (sorted-neg a b s)
    (λ da db va vb → uo (neg0 (trans (sym (dot-neg u a)) da)) (neg0 (trans (sym (dot-neg u b)) db))
      (neg<0 (subst (0ℚ <_) (vd-neg u a) va)) (pos-neg (subst (_< 0ℚ) (vd-neg u b) vb)))

-- A nonzero edge along the cut line in the positive direction is lower.
chord-not-upper : ∀ {u} → PA u → 0ℚ < dot u u → ∀ {c} → Upper c → dot u c ≡ 0ℚ → 0ℚ ≤ vd u c → ⊥
chord-not-upper {u} pa 0<n {c} uc d h = up-nz uc (T-inj {u} {c} 0<n d (Q.≤-antisym (pa-up pa uc d) h))
