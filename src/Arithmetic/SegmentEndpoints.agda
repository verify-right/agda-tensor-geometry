{-# OPTIONS --safe --without-K #-}
-- Two segments that contain each other's endpoints have the same endpoints.
--
-- Seg x y z: z lies on the segment [x, y]. If c₁ ≠ c₂, a, b ∈ [c₁, c₂] and c₁, c₂ ∈ [a, b],
-- then {a, b} = {c₁, c₂} (`endpoints`): either (a, b) = (c₁, c₂) or (a, b) = (c₂, c₁).
--
-- Proof. Write a = α c₁ + β c₂, b = α′ c₁ + β′ c₂ and c₁ = λ a + μ b with weights in [0,1] summing
-- to 1. Then c₁ = c₁ + (λβ + μβ′)(c₂ − c₁), so λβ + μβ′ = 0 since c₁ ≠ c₂. All terms are
-- non-negative, so λβ = 0 and μβ′ = 0. Either λ ≠ 0, then β = 0 and a = c₁, or μ ≠ 0, then
-- β′ = 0 and b = c₁ (`core`). Exchanging c₁ and c₂ gives a = c₂ or b = c₂.
module Arithmetic.SegmentEndpoints where

open import Arithmetic.ConvexSplit using (Point; add; scale)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Integer.Base using (+_)
open import Data.Product.Base using (_×_; _,_; ∃; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _<_; _≤_; _+_; _-_; _*_; -_; ↥_; nonNegative; positive)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary.Decidable using (yes; no)

-- z lies on the segment [x, y].
Seg : Point → Point → Point → Set
Seg x y z = ∃ λ α → ∃ λ β → 0ℚ ≤ α × 0ℚ ≤ β × α + β ≡ 1ℚ × z ≡ add (scale α x) (scale β y)

private
  nn-cases : ∀ {x} → 0ℚ ≤ x → 0ℚ < x ⊎ 0ℚ ≡ x
  nn-cases {x} h with Q.<-cmp 0ℚ x
  ... | tri< l _ _ = inj₁ l
  ... | tri≈ _ e _ = inj₂ e
  ... | tri> _ _ g = ⊥-elim (Q.≤⇒≯ h g)

  pos-prod : ∀ {x y} → 0ℚ < x → 0ℚ < y → 0ℚ < x * y
  pos-prod {x} {y} px py = subst (_< x * y) (Q.*-zeroˡ y) (Q.*-monoˡ-<-pos y {{positive py}} px)

  nn-prod : ∀ {x y} → 0ℚ ≤ x → 0ℚ ≤ y → 0ℚ ≤ x * y
  nn-prod {x} {y} hx hy = Q.nonNegative⁻¹ (x * y)
    {{Q.nonNeg*nonNeg⇒nonNeg x {{nonNegative hx}} y {{nonNegative hy}}}}

  nn-zero : ∀ {x y} → 0ℚ ≤ x → 0ℚ ≤ y → x * y ≡ 0ℚ → x ≡ 0ℚ ⊎ y ≡ 0ℚ
  nn-zero hx hy e with nn-cases hx | nn-cases hy
  ... | inj₂ ex | _ = inj₁ (sym ex)
  ... | _ | inj₂ ey = inj₂ (sym ey)
  ... | inj₁ px | inj₁ py = ⊥-elim (Q.<-irrefl (sym e) (pos-prod px py))

  neg-mul : ∀ B d → B * (- d) ≡ - (B * d)
  neg-mul = solve-∀

  -- A non-negative B with B·d = 0 and d ≠ 0 vanishes.
  nz-factor : ∀ {B d} → 0ℚ ≤ B → (d ≡ 0ℚ → ⊥) → B * d ≡ 0ℚ → B ≡ 0ℚ
  nz-factor {B} {d} hB nd e with nn-cases hB
  ... | inj₂ eB = sym eB
  ... | inj₁ pB with Q.<-cmp 0ℚ d
  ...   | tri< pd _ _ = ⊥-elim (Q.<-irrefl (sym e) (pos-prod pB pd))
  ...   | tri≈ _ ed _ = ⊥-elim (nd (sym ed))
  ...   | tri> _ _ d<0 = ⊥-elim (Q.<-irrefl (sym e′) (pos-prod pB (Q.neg-antimono-< d<0)))
    where e′ : B * (- d) ≡ 0ℚ
          e′ = trans (neg-mul B d) (cong -_ e)

  sub0 : ∀ {x y} → y - x ≡ 0ℚ → x ≡ y
  sub0 {x} {y} h = trans (r x y) (trans (cong (λ t → y - t) h) (z y))
    where
    r : ∀ x y → x ≡ y - (y - x)
    r = solve-∀
    z : ∀ y → y - 0ℚ ≡ y
    z = solve-∀

  1≢0 : 1ℚ ≡ 0ℚ → ⊥
  1≢0 e = go (cong ↥_ e)
    where go : + 1 ≡ + 0 → ⊥
          go ()

  eq-sub : ∀ p q → p + q ≡ 1ℚ → q ≡ 1ℚ - p
  eq-sub p q s = trans (sym (r p q)) (cong (λ t → t - p) s)
    where r : ∀ p q → (p + q) - p ≡ q
          r = solve-∀

  key : ∀ l α α′ x y →
    (l * (1ℚ - α) + (1ℚ - l) * (1ℚ - α′)) * (y - x) ≡
    (l * (α * x + (1ℚ - α) * y) + (1ℚ - l) * (α′ * x + (1ℚ - α′) * y)) - x
  key = solve-∀

  -- A component of the identity c₁ = λa + μb.
  comp : ∀ l m α β α′ β′ x y → l + m ≡ 1ℚ → α + β ≡ 1ℚ → α′ + β′ ≡ 1ℚ →
    x ≡ l * (α * x + β * y) + m * (α′ * x + β′ * y) → (l * β + m * β′) * (y - x) ≡ 0ℚ
  comp l m α β α′ β′ x y s1 s2 s3 h
    rewrite eq-sub l m s1 | eq-sub α β s2 | eq-sub α′ β′ s3 =
    trans (key l α α′ x y) (trans (cong (λ t → t - x) (sym h)) (Q.+-inverseʳ x))

  sum-zero : ∀ {s t} → 0ℚ ≤ s → 0ℚ ≤ t → s + t ≡ 0ℚ → s ≡ 0ℚ × t ≡ 0ℚ
  sum-zero {s} {t} hs ht e = one hs ht e , one ht hs (trans (Q.+-comm t s) e)
    where
    one : ∀ {s t} → 0ℚ ≤ s → 0ℚ ≤ t → s + t ≡ 0ℚ → s ≡ 0ℚ
    one {s} {t} hs ht e = Q.≤-antisym
      (Q.≤-trans (Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityʳ s))) (Q.+-monoʳ-≤ s ht)) (Q.≤-reflexive e)) hs

  w10 : ∀ α β x y → α ≡ 1ℚ → β ≡ 0ℚ → α * x + β * y ≡ x
  w10 α β x y refl refl = l x y
    where l : ∀ x y → 1ℚ * x + 0ℚ * y ≡ x
          l = solve-∀

  -- If a ∈ [c₁,c₂], b ∈ [c₁,c₂] and c₁ ∈ [a,b], then a = c₁ or b = c₁.
  core : ∀ {c₁ c₂ a b} → (c₁ ≡ c₂ → ⊥) → Seg c₁ c₂ a → Seg c₁ c₂ b → Seg a b c₁ → a ≡ c₁ ⊎ b ≡ c₁
  core {x₁ , y₁} {x₂ , y₂} {a₁ , a₂} {b₁ , b₂} ne (α , β , hα , hβ , sα , ea) (α′ , β′ , hα′ , hβ′ , sα′ , eb)
    (l , m , hl , hm , sl , ec) = go
    where
    ea₁ = cong proj₁ ea
    ea₂ = cong proj₂ ea
    eb₁ = cong proj₁ eb
    eb₂ = cong proj₂ eb
    h₁ : x₁ ≡ l * (α * x₁ + β * x₂) + m * (α′ * x₁ + β′ * x₂)
    h₁ = trans (cong proj₁ ec) (cong₂ _+_ (cong (l *_) ea₁) (cong (m *_) eb₁))
    h₂ : y₁ ≡ l * (α * y₁ + β * y₂) + m * (α′ * y₁ + β′ * y₂)
    h₂ = trans (cong proj₂ ec) (cong₂ _+_ (cong (l *_) ea₂) (cong (m *_) eb₂))
    B = l * β + m * β′
    hB : 0ℚ ≤ B
    hB = Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityˡ 0ℚ))) (Q.+-mono-≤ (nn-prod hl hβ) (nn-prod hm hβ′))
    B0 : B ≡ 0ℚ
    B0 with x₁ Q.≟ x₂ | y₁ Q.≟ y₂
    ... | no n | _ = nz-factor hB (λ d → n (sub0 d)) (comp l m α β α′ β′ x₁ x₂ sl sα sα′ h₁)
    ... | yes _ | no n = nz-factor hB (λ d → n (sub0 d)) (comp l m α β α′ β′ y₁ y₂ sl sα sα′ h₂)
    ... | yes e₁ | yes e₂ = ⊥-elim (ne (cong₂ _,_ e₁ e₂))
    lβ0 : l * β ≡ 0ℚ
    lβ0 = proj₁ (sum-zero (nn-prod hl hβ) (nn-prod hm hβ′) B0)
    mβ0 : m * β′ ≡ 0ℚ
    mβ0 = proj₂ (sum-zero (nn-prod hl hβ) (nn-prod hm hβ′) B0)
    α1 : β ≡ 0ℚ → α ≡ 1ℚ
    α1 e = trans (sym (Q.+-identityʳ α)) (trans (cong (λ t → α + t) (sym e)) sα)
    α1′ : β′ ≡ 0ℚ → α′ ≡ 1ℚ
    α1′ e = trans (sym (Q.+-identityʳ α′)) (trans (cong (λ t → α′ + t) (sym e)) sα′)
    isA : β ≡ 0ℚ → (a₁ , a₂) ≡ (x₁ , y₁)
    isA e = cong₂ _,_ (trans ea₁ (w10 α β x₁ x₂ (α1 e) e)) (trans ea₂ (w10 α β y₁ y₂ (α1 e) e))
    isB : β′ ≡ 0ℚ → (b₁ , b₂) ≡ (x₁ , y₁)
    isB e = cong₂ _,_ (trans eb₁ (w10 α′ β′ x₁ x₂ (α1′ e) e)) (trans eb₂ (w10 α′ β′ y₁ y₂ (α1′ e) e))
    go : (a₁ , a₂) ≡ (x₁ , y₁) ⊎ (b₁ , b₂) ≡ (x₁ , y₁)
    go with nn-zero hl hβ lβ0
    ... | inj₂ e = inj₁ (isA e)
    ... | inj₁ l0 with nn-zero hm hβ′ mβ0
    ...   | inj₂ e = inj₂ (isB e)
    ...   | inj₁ m0 = ⊥-elim (1≢0 (trans (sym sl) (trans (cong₂ _+_ l0 m0) (Q.+-identityˡ 0ℚ))))

  add-comm : ∀ p q → add p q ≡ add q p
  add-comm (p₁ , p₂) (q₁ , q₂) = cong₂ _,_ (Q.+-comm p₁ q₁) (Q.+-comm p₂ q₂)

  swap : ∀ {x y z} → Seg x y z → Seg y x z
  swap {x₁ , x₂} {y₁ , y₂} (α , β , hα , hβ , s , e) = β , α , hβ , hα , trans (Q.+-comm β α) s , trans e (add-comm (scale α (x₁ , x₂)) (scale β (y₁ , y₂)))

-- Theorem. Segments with each other's endpoints have the same endpoints.
endpoints : ∀ {c₁ c₂ a b} → (c₁ ≡ c₂ → ⊥) → Seg c₁ c₂ a → Seg c₁ c₂ b → Seg a b c₁ → Seg a b c₂ →
  (a ≡ c₁ × b ≡ c₂) ⊎ (a ≡ c₂ × b ≡ c₁)
endpoints {c₁} {c₂} {a} {b} ne sa sb s1 s2 = comb (core ne sa sb s1) (core (λ e → ne (sym e)) (swap sa) (swap sb) s2)
  where
  comb : a ≡ c₁ ⊎ b ≡ c₁ → a ≡ c₂ ⊎ b ≡ c₂ → (a ≡ c₁ × b ≡ c₂) ⊎ (a ≡ c₂ × b ≡ c₁)
  comb (inj₁ a1) (inj₁ a2) = ⊥-elim (ne (trans (sym a1) a2))
  comb (inj₁ a1) (inj₂ b2) = inj₁ (a1 , b2)
  comb (inj₂ b1) (inj₁ a2) = inj₂ (a2 , b1)
  comb (inj₂ b1) (inj₂ b2) = ⊥-elim (ne (trans (sym b1) b2))
