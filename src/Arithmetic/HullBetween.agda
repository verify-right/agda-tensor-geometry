{-# OPTIONS --safe --without-K #-}
-- A point between two edges of a convex polygon lies in the hull of their
-- end points.
--
-- Let a <ˡ b be an edge on the right of a polygon (counterclockwise, upwards)
-- and d <ˡ c an edge on its left (downwards, c→d). If a ⪯ z ⪯ b, d ⪯ z ⪯ c, and
-- z lies left of a→b and of c→d, then the horizontal line through z meets the
-- two edges at points α, β with β₁ ≤ z₁ ≤ α₁, so z is a convex combination of
-- α and β.
--
-- Theorem `between`. If a, b, c, d satisfy W, then z ∈ Conv W.
open import Arithmetic.ConvexSplit using (Point)
module Arithmetic.HullBetween (W : Point → Set) where

open import Arithmetic.ConvexCalculus using (module Calc)
open import Arithmetic.HullPop
open import Arithmetic.LexOrder
open import Arithmetic.Orientation using (orient)
open import Arithmetic.WalkTelescope using (QPlane)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂; ∃)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _-_; _*_; -_; _≤_; _<_; positive; negative; nonNegative; 1/_)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst; subst₂)

open Calc QPlane using (Conv; gen; conv-mix)

private
  nn* : ∀ {a b} → 0ℚ ≤ a → 0ℚ ≤ b → 0ℚ ≤ a * b
  nn* {a} {b} ha hb = Q.nonNegative⁻¹ (a * b) {{Q.nonNeg*nonNeg⇒nonNeg a {{nonNegative ha}} b {{nonNegative hb}}}}

  pos-cancel : ∀ {c x} → 0ℚ < c → 0ℚ ≤ c * x → 0ℚ ≤ x
  pos-cancel {c} {x} 0<c h with Q.<-cmp x 0ℚ
  ... | tri< x<0 _ _ = ⊥-elim (Q.≤⇒≯ h (Q.negative⁻¹ (c * x) {{Q.pos*neg⇒neg c {{positive 0<c}} x {{negative x<0}}}}))
  ... | tri≈ _ e _ = Q.≤-reflexive (sym e)
  ... | tri> _ _ 0<x = Q.<⇒≤ 0<x

  sub-nn : ∀ {a b} → a ≤ b → 0ℚ ≤ b - a
  sub-nn {a} {b} h = subst (_≤ b - a) (Q.+-inverseʳ a) (Q.+-monoˡ-≤ (- a) h)

  nn-sub : ∀ {a b} → 0ℚ ≤ b - a → a ≤ b
  nn-sub {a} {b} h = subst₂ _≤_ (Q.+-identityʳ a) (lem a b) (Q.+-monoʳ-≤ a h)
    where
    lem : ∀ a b → a + (b - a) ≡ b
    lem = solve-∀

-- t > 0, 0 ≤ n ≤ t give s ∈ [0,1] with s·t = n.
frac : ∀ {t n} → 0ℚ < t → 0ℚ ≤ n → n ≤ t → ∃ λ s → 0ℚ ≤ s × s ≤ 1ℚ × s * t ≡ n
frac {t} {n} 0<t 0≤n n≤t = s , 0≤s , s≤1 , st
  where
  nz = Q.pos⇒nonZero t {{positive 0<t}}
  r = (1/ t) {{nz}}
  0<r : 0ℚ < r
  0<r = Q.positive⁻¹ r {{Q.1/pos⇒pos t {{positive 0<t}}}}
  s = n * r
  0≤s : 0ℚ ≤ s
  0≤s = nn* 0≤n (Q.<⇒≤ 0<r)
  st : s * t ≡ n
  st = trans (Q.*-assoc n r t) (trans (cong (n *_) (Q.*-inverseˡ t {{nz}})) (Q.*-identityʳ n))
  s≤1 : s ≤ 1ℚ
  s≤1 = nn-sub (pos-cancel 0<t (subst (0ℚ ≤_) (sym lem) (sub-nn n≤t)))
    where
    lem : t * (1ℚ - s) ≡ t - n
    lem = trans (solve-lem t s) (cong (λ q → t - q) (trans (Q.*-comm t s) st))
      where
      solve-lem : ∀ t s → t * (1ℚ - s) ≡ t - t * s
      solve-lem = solve-∀

-- The point (1−s)a + s b.
seg : Point → Point → ℚ → Point
seg (a₁ , a₂) (b₁ , b₂) s = (1ℚ - s) * a₁ + s * b₁ , (1ℚ - s) * a₂ + s * b₂

seg-in : ∀ {a b} s → W a → W b → 0ℚ ≤ s → s ≤ 1ℚ → Conv W (seg a b s)
seg-in {a} {b} s wa wb 0≤s s≤1 = conv-mix (1ℚ - s) s (sub-nn s≤1) 0≤s lem (gen wa) (gen wb)
  where
  lem : (1ℚ - s) + s ≡ 1ℚ
  lem = solve-lem s
    where
    solve-lem : ∀ s → (1ℚ - s) + s ≡ 1ℚ
    solve-lem = solve-∀

private
  idR : ∀ a₁ a₂ b₁ b₂ z₁ z₂ s →
    (b₂ - a₂) * (((1ℚ - s) * a₁ + s * b₁) - z₁)
    ≡ ((b₁ - a₁) * (z₂ - a₂) - (b₂ - a₂) * (z₁ - a₁)) + (s * (b₂ - a₂) - (z₂ - a₂)) * (b₁ - a₁)
  idR = solve-∀

  idL : ∀ c₁ c₂ d₁ d₂ z₁ z₂ s →
    (c₂ - d₂) * (z₁ - ((1ℚ - s) * c₁ + s * d₁))
    ≡ ((d₁ - c₁) * (z₂ - c₂) - (d₂ - c₂) * (z₁ - c₁)) + ((c₂ - z₂) - s * (c₂ - d₂)) * (d₁ - c₁)
  idL = solve-∀

  keyR : ∀ a₁ a₂ b₁ b₂ z₁ z₂ s → s * (b₂ - a₂) - (z₂ - a₂) ≡ 0ℚ →
    (b₂ - a₂) * (((1ℚ - s) * a₁ + s * b₁) - z₁) ≡ (b₁ - a₁) * (z₂ - a₂) - (b₂ - a₂) * (z₁ - a₁)
  keyR a₁ a₂ b₁ b₂ z₁ z₂ s e0 = trans (idR a₁ a₂ b₁ b₂ z₁ z₂ s)
    (trans (cong (λ q → ((b₁ - a₁) * (z₂ - a₂) - (b₂ - a₂) * (z₁ - a₁)) + q * (b₁ - a₁)) e0)
      (trans (cong (λ q → ((b₁ - a₁) * (z₂ - a₂) - (b₂ - a₂) * (z₁ - a₁)) + q) (Q.*-zeroˡ (b₁ - a₁)))
        (Q.+-identityʳ ((b₁ - a₁) * (z₂ - a₂) - (b₂ - a₂) * (z₁ - a₁)))))

  keyL : ∀ c₁ c₂ d₁ d₂ z₁ z₂ s → (c₂ - z₂) - s * (c₂ - d₂) ≡ 0ℚ →
    (c₂ - d₂) * (z₁ - ((1ℚ - s) * c₁ + s * d₁)) ≡ (d₁ - c₁) * (z₂ - c₂) - (d₂ - c₂) * (z₁ - c₁)
  keyL c₁ c₂ d₁ d₂ z₁ z₂ s e0 = trans (idL c₁ c₂ d₁ d₂ z₁ z₂ s)
    (trans (cong (λ q → ((d₁ - c₁) * (z₂ - c₂) - (d₂ - c₂) * (z₁ - c₁)) + q * (d₁ - c₁)) e0)
      (trans (cong (λ q → ((d₁ - c₁) * (z₂ - c₂) - (d₂ - c₂) * (z₁ - c₁)) + q) (Q.*-zeroˡ (d₁ - c₁)))
        (Q.+-identityʳ ((d₁ - c₁) * (z₂ - c₂) - (d₂ - c₂) * (z₁ - c₁)))))

  h₂R : ∀ a₂ b₂ s → (1ℚ - s) * a₂ + s * b₂ ≡ a₂ + s * (b₂ - a₂)
  h₂R = solve-∀

  h₂L : ∀ c₂ d₂ s → (1ℚ - s) * c₂ + s * d₂ ≡ c₂ - s * (c₂ - d₂)
  h₂L = solve-∀

  tie-fst : ∀ {a b} → a <ˡ b → proj₂ a ≡ proj₂ b → proj₁ a < proj₁ b
  tie-fst (inj₁ h) e = ⊥-elim (Q.<-irrefl e h)
  tie-fst (inj₂ (_ , h)) _ = h

  tie-fst′ : ∀ {a b} → a ⪯ˡ b → proj₂ a ≡ proj₂ b → proj₁ a ≤ proj₁ b
  tie-fst′ (inj₁ h) e = Q.<⇒≤ (tie-fst h e)
  tie-fst′ (inj₂ refl) _ = Q.≤-refl

pos-diff : ∀ {a b} → a < b → 0ℚ < b - a
pos-diff {a} {b} h = subst (_< b - a) (Q.+-inverseʳ a) (Q.+-monoˡ-< (- a) h)

-- The right edge a→b meets the height of z at α, on the right of z.
slice-R-lt : ∀ {a₁ a₂ b₁ b₂ z₁ z₂} → W (a₁ , a₂) → W (b₁ , b₂) → a₂ < b₂ → a₂ ≤ z₂ → z₂ ≤ b₂ →
  0ℚ ≤ orient (a₁ , a₂) (b₁ , b₂) (z₁ , z₂) →
  ∃ λ α → Conv W α × proj₂ α ≡ z₂ × z₁ ≤ proj₁ α
slice-R-lt {a₁} {a₂} {b₁} {b₂} {z₁} {z₂} wa wb a<b az zb f = at (frac (pos-diff a<b) (sub-nn az) (Q.+-monoˡ-≤ (- a₂) zb))
  where
  at : (∃ λ s → 0ℚ ≤ s × s ≤ 1ℚ × s * (b₂ - a₂) ≡ z₂ - a₂) → ∃ λ α → Conv W α × proj₂ α ≡ z₂ × z₁ ≤ proj₁ α
  at (s , 0≤s , s≤1 , st) = seg (a₁ , a₂) (b₁ , b₂) s , seg-in s wa wb 0≤s s≤1
    , trans (h₂R a₂ b₂ s) (trans (cong (a₂ +_) st) (solve-n a₂ z₂))
    , nn-sub (pos-cancel (pos-diff a<b) (subst (0ℚ ≤_) (sym key) f))
    where
    solve-n : ∀ a z → a + (z - a) ≡ z
    solve-n = solve-∀
    e0 : s * (b₂ - a₂) - (z₂ - a₂) ≡ 0ℚ
    e0 = trans (cong (_- (z₂ - a₂)) st) (Q.+-inverseʳ (z₂ - a₂))
    key : (b₂ - a₂) * (((1ℚ - s) * a₁ + s * b₁) - z₁) ≡ (b₁ - a₁) * (z₂ - a₂) - (b₂ - a₂) * (z₁ - a₁)
    key = keyR a₁ a₂ b₁ b₂ z₁ z₂ s e0

slice-R : ∀ {a b z} → W a → W b → a <ˡ b → a ⪯ˡ z → z ⪯ˡ b → 0ℚ ≤ orient a b z →
  ∃ λ α → Conv W α × proj₂ α ≡ proj₂ z × proj₁ z ≤ proj₁ α
slice-R {a₁ , a₂} {b₁ , b₂} {z₁ , z₂} wa wb ab az zb f with Q.<-cmp a₂ b₂
... | tri< a₂<b₂ _ _ = slice-R-lt wa wb a₂<b₂ (⪯ˡ⇒≤₂ az) (⪯ˡ⇒≤₂ zb) f
... | tri≈ _ e _ = (b₁ , b₂) , gen wb , zeq , tie-fst′ zb (sym zeq)
  where
  zeq : b₂ ≡ z₂
  zeq = Q.≤-antisym (subst (_≤ z₂) e (⪯ˡ⇒≤₂ az)) (⪯ˡ⇒≤₂ zb)
... | tri> _ _ b₂<a₂ = ⊥-elim (Q.<-irrefl refl (Q.<-≤-trans b₂<a₂ (<ˡ⇒≤₂ ab)))

-- The left edge c→d meets the height of z at β, on the left of z.
slice-L-lt : ∀ {c₁ c₂ d₁ d₂ z₁ z₂} → W (c₁ , c₂) → W (d₁ , d₂) → d₂ < c₂ → d₂ ≤ z₂ → z₂ ≤ c₂ →
  0ℚ ≤ orient (c₁ , c₂) (d₁ , d₂) (z₁ , z₂) →
  ∃ λ β → Conv W β × proj₂ β ≡ z₂ × proj₁ β ≤ z₁
slice-L-lt {c₁} {c₂} {d₁} {d₂} {z₁} {z₂} wc wd d<c dz zc f = at (frac (pos-diff d<c) (sub-nn zc) (lem dz))
  where
  lem : d₂ ≤ z₂ → c₂ - z₂ ≤ c₂ - d₂
  lem h = Q.+-monoʳ-≤ c₂ (Q.neg-antimono-≤ h)
  at : (∃ λ s → 0ℚ ≤ s × s ≤ 1ℚ × s * (c₂ - d₂) ≡ c₂ - z₂) → ∃ λ β → Conv W β × proj₂ β ≡ z₂ × proj₁ β ≤ z₁
  at (s , 0≤s , s≤1 , st) = seg (c₁ , c₂) (d₁ , d₂) s , seg-in s wc wd 0≤s s≤1
    , trans (h₂L c₂ d₂ s) (trans (cong (λ q → c₂ - q) st) (solve-n c₂ z₂))
    , nn-sub (pos-cancel (pos-diff d<c) (subst (0ℚ ≤_) (sym key) f))
    where
    solve-n : ∀ c z → c - (c - z) ≡ z
    solve-n = solve-∀
    e0 : (c₂ - z₂) - s * (c₂ - d₂) ≡ 0ℚ
    e0 = trans (cong (λ q → (c₂ - z₂) - q) st) (Q.+-inverseʳ (c₂ - z₂))
    key : (c₂ - d₂) * (z₁ - ((1ℚ - s) * c₁ + s * d₁)) ≡ (d₁ - c₁) * (z₂ - c₂) - (d₂ - c₂) * (z₁ - c₁)
    key = keyL c₁ c₂ d₁ d₂ z₁ z₂ s e0

slice-L : ∀ {c d z} → W c → W d → d <ˡ c → d ⪯ˡ z → z ⪯ˡ c → 0ℚ ≤ orient c d z →
  ∃ λ β → Conv W β × proj₂ β ≡ proj₂ z × proj₁ β ≤ proj₁ z
slice-L {c₁ , c₂} {d₁ , d₂} {z₁ , z₂} wc wd dc dz zc f with Q.<-cmp d₂ c₂
... | tri< d₂<c₂ _ _ = slice-L-lt wc wd d₂<c₂ (⪯ˡ⇒≤₂ dz) (⪯ˡ⇒≤₂ zc) f
... | tri≈ _ e _ = (d₁ , d₂) , gen wd , zeq , tie-fst′ dz zeq
  where
  zeq : d₂ ≡ z₂
  zeq = Q.≤-antisym (⪯ˡ⇒≤₂ dz) (subst (z₂ ≤_) (sym e) (⪯ˡ⇒≤₂ zc))
... | tri> _ _ c₂<d₂ = ⊥-elim (Q.<-irrefl refl (Q.<-≤-trans c₂<d₂ (<ˡ⇒≤₂ dc)))

-- A point between two points of the hull on its horizontal line.
combine-at : ∀ {α₁ α₂ β₁ β₂ z₁ z₂} → Conv W (α₁ , α₂) → Conv W (β₁ , β₂) → α₂ ≡ z₂ → β₂ ≡ z₂ →
  (∃ λ l → 0ℚ ≤ l × l ≤ 1ℚ × l * (α₁ - β₁) ≡ z₁ - β₁) → Conv W (z₁ , z₂)
combine-at {α₁} {α₂} {β₁} {β₂} {z₁} {z₂} ca cb e₁ e₂ (l , 0≤l , l≤1 , lt) =
  subst (Conv W) (cong₂ _,_ c₁ c₂) (conv-mix l (1ℚ - l) 0≤l (sub-nn l≤1) lem ca cb)
  where
  lem : l + (1ℚ - l) ≡ 1ℚ
  lem = solve-lem l
    where
    solve-lem : ∀ l → l + (1ℚ - l) ≡ 1ℚ
    solve-lem = solve-∀
  c₁ : l * α₁ + (1ℚ - l) * β₁ ≡ z₁
  c₁ = trans (mixid l α₁ β₁) (trans (cong (β₁ +_) lt) (solve-n β₁ z₁))
    where
    mixid : ∀ l a b → l * a + (1ℚ - l) * b ≡ b + l * (a - b)
    mixid = solve-∀
    solve-n : ∀ b z → b + (z - b) ≡ z
    solve-n = solve-∀
  c₂ : l * α₂ + (1ℚ - l) * β₂ ≡ z₂
  c₂ = trans (cong₂ (λ x y → l * x + (1ℚ - l) * y) e₁ e₂) (mixz l z₂)
    where
    mixz : ∀ l z → l * z + (1ℚ - l) * z ≡ z
    mixz = solve-∀

combine : ∀ {α β z} → Conv W α → Conv W β → proj₂ α ≡ proj₂ z → proj₂ β ≡ proj₂ z →
  proj₁ β ≤ proj₁ z → proj₁ z ≤ proj₁ α → Conv W z
combine {α₁ , α₂} {β₁ , β₂} {z₁ , z₂} ca cb e₁ e₂ bz za with Q.<-cmp β₁ α₁
... | tri< β<α _ _ = combine-at ca cb e₁ e₂ (frac (pos-diff β<α) (sub-nn bz) (Q.+-monoˡ-≤ (- β₁) za))
... | tri≈ _ eq _ = subst (Conv W) (cong₂ _,_ (Q.≤-antisym (subst (_≤ z₁) eq bz) za) e₁) ca
... | tri> _ _ α<β = ⊥-elim (Q.<-irrefl refl (Q.<-≤-trans α<β (Q.≤-trans bz za)))

between : ∀ {a b c d z} → W a → W b → W c → W d →
  a <ˡ b → a ⪯ˡ z → z ⪯ˡ b → 0ℚ ≤ orient a b z →
  d <ˡ c → d ⪯ˡ z → z ⪯ˡ c → 0ℚ ≤ orient c d z → Conv W z
between wa wb wc wd ab az zb f dc dz zc g with slice-R wa wb ab az zb f | slice-L wc wd dc dz zc g
... | α , ca , e₁ , za | β , cb , e₂ , bz = combine ca cb e₁ e₂ bz za
