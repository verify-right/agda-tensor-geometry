{-# OPTIONS --safe --without-K #-}
-- Pop lemmas for the monotone chain (Andrew, 1979) in the order of
-- Arithmetic.LexOrder.
--
-- A new point p with p <ˡ b <ˡ a replaces the chain edge b→a by p→a when
-- the turn p,b,a is not strictly left (orient p b a ≤ 0).
--
-- Theorem `pop₁`. If b ⪯ z ⪯ a and z is left of b→a, then p ⪯ z ⪯ a and z is
-- left of p→a.
-- Theorem `pop₂`. If p ⪯ z ⪯ a, z is left of p→a and orient p a a′ ≤ 0 with
-- a <ˡ a′, then z is left of p→a′.
--
-- Proof. Both are sign arguments on the identities
--   (a₂−b₂)·orient p a z = (a₂−p₂)·orient b a z + (a₂−z₂)·orient p a b,
--   (a₂−p₂)·orient p a′ z = orient p a′ a·(z₂−p₂) + orient p a z·(a′₂−p₂),
-- with the case a₂ = p₂ (resp. a₂ = b₂) treated separately.
module Arithmetic.HullPop where

open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.LexOrder
open import Arithmetic.Orientation using (orient; orient-swap; orient-swap′)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; _+_; _-_; _*_; -_; _≤_; _<_; nonNegative; nonPositive; positive; negative)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)

infix 4 _⪯ˡ_

_⪯ˡ_ : Point → Point → Set
a ⪯ˡ b = a <ˡ b ⊎ a ≡ b

<ˡ⇒≤₂ : ∀ {a b} → a <ˡ b → proj₂ a ≤ proj₂ b
<ˡ⇒≤₂ (inj₁ h) = Q.<⇒≤ h
<ˡ⇒≤₂ (inj₂ (e , _)) = Q.≤-reflexive e

⪯ˡ⇒≤₂ : ∀ {a b} → a ⪯ˡ b → proj₂ a ≤ proj₂ b
⪯ˡ⇒≤₂ (inj₁ h) = <ˡ⇒≤₂ h
⪯ˡ⇒≤₂ (inj₂ refl) = Q.≤-refl

<ˡ-⪯ˡ-trans : ∀ {a b c} → a <ˡ b → b ⪯ˡ c → a <ˡ c
<ˡ-⪯ˡ-trans h (inj₁ k) = <ˡ-trans h k
<ˡ-⪯ˡ-trans h (inj₂ refl) = h

⪯ˡ-<ˡ-trans : ∀ {a b c} → a ⪯ˡ b → b <ˡ c → a <ˡ c
⪯ˡ-<ˡ-trans (inj₁ h) k = <ˡ-trans h k
⪯ˡ-<ˡ-trans (inj₂ refl) k = k

⪯ˡ-trans : ∀ {a b c} → a ⪯ˡ b → b ⪯ˡ c → a ⪯ˡ c
⪯ˡ-trans (inj₁ h) k = inj₁ (<ˡ-⪯ˡ-trans h k)
⪯ˡ-trans (inj₂ refl) k = k

private
  nn* : ∀ {a b} → 0ℚ ≤ a → 0ℚ ≤ b → 0ℚ ≤ a * b
  nn* {a} {b} ha hb = Q.nonNegative⁻¹ (a * b) {{Q.nonNeg*nonNeg⇒nonNeg a {{nonNegative ha}} b {{nonNegative hb}}}}

  -- c > 0 and 0 ≤ c·x give 0 ≤ x.
  pos-cancel : ∀ {c x} → 0ℚ < c → 0ℚ ≤ c * x → 0ℚ ≤ x
  pos-cancel {c} {x} 0<c h with Q.<-cmp x 0ℚ
  ... | tri< x<0 _ _ = ⊥-elim (Q.≤⇒≯ h (Q.negative⁻¹ (c * x) {{Q.pos*neg⇒neg c {{positive 0<c}} x {{negative x<0}}}}))
  ... | tri≈ _ e _ = Q.≤-reflexive (sym e)
  ... | tri> _ _ 0<x = Q.<⇒≤ 0<x

  -- 0 ≤ c·x and c·x ≤ 0 with c > 0 give c·x = 0, hence x = 0.
  nonpos : ∀ {x} → x ≤ 0ℚ → 0ℚ ≤ - x
  nonpos {x} h = Q.neg-antimono-≤ h

  -- 0 < a₁ and a₁·y ≤ 0 give y ≤ 0.
  pos-nonpos : ∀ {c y} → 0ℚ < c → c * y ≤ 0ℚ → y ≤ 0ℚ
  pos-nonpos {c} {y} 0<c h with Q.<-cmp 0ℚ y
  ... | tri< 0<y _ _ = ⊥-elim (Q.≤⇒≯ h (Q.positive⁻¹ (c * y) {{Q.pos*pos⇒pos c {{positive 0<c}} y {{positive 0<y}}}}))
  ... | tri≈ _ e _ = Q.≤-reflexive (sym e)
  ... | tri> _ _ y<0 = Q.<⇒≤ y<0

  sub-nn : ∀ {a b} → a ≤ b → 0ℚ ≤ b - a
  sub-nn {a} {b} h = subst (_≤ b - a) (Q.+-inverseʳ a) (Q.+-monoˡ-≤ (- a) h)

  sub-pos : ∀ {a b} → a < b → 0ℚ < b - a
  sub-pos {a} {b} h = subst (_< b - a) (Q.+-inverseʳ a) (Q.+-monoˡ-< (- a) h)

  nonpos-sub : ∀ {a b} → a - b ≤ 0ℚ → a ≤ b
  nonpos-sub {a} {b} h = Q.≤-trans (Q.≤-reflexive (sym (lem a b))) (Q.≤-trans (Q.+-monoˡ-≤ b h) (Q.≤-reflexive (Q.+-identityˡ b)))
    where
    lem : ∀ a b → (a - b) + b ≡ a
    lem = solve-∀

  antisym : ∀ {a b} → a ≤ b → b ≤ a → a ≡ b
  antisym = Q.≤-antisym

  -- the two identities
  id₁ : ∀ p₁ p₂ a₁ a₂ b₁ b₂ z₁ z₂ →
    (a₂ - b₂) * ((a₁ - p₁) * (z₂ - p₂) - (a₂ - p₂) * (z₁ - p₁))
    ≡ (a₂ - p₂) * ((a₁ - b₁) * (z₂ - b₂) - (a₂ - b₂) * (z₁ - b₁))
      + (a₂ - z₂) * ((a₁ - p₁) * (b₂ - p₂) - (a₂ - p₂) * (b₁ - p₁))
  id₁ = solve-∀

  id₂ : ∀ p₁ p₂ a₁ a₂ c₁ c₂ z₁ z₂ →
    (a₂ - p₂) * ((c₁ - p₁) * (z₂ - p₂) - (c₂ - p₂) * (z₁ - p₁))
    ≡ ((c₁ - p₁) * (a₂ - p₂) - (c₂ - p₂) * (a₁ - p₁)) * (z₂ - p₂)
      + ((a₁ - p₁) * (z₂ - p₂) - (a₂ - p₂) * (z₁ - p₁)) * (c₂ - p₂)
  id₂ = solve-∀

  lex-tie : ∀ {a b} → a <ˡ b → proj₂ a ≡ proj₂ b → proj₁ a < proj₁ b
  lex-tie (inj₁ h) e = ⊥-elim (Q.<-irrefl e h)
  lex-tie (inj₂ (_ , h)) _ = h

  lex-tie′ : ∀ {a b} → a ⪯ˡ b → proj₂ a ≡ proj₂ b → proj₁ a ≤ proj₁ b
  lex-tie′ (inj₁ h) e = Q.<⇒≤ (lex-tie h e)
  lex-tie′ (inj₂ refl) _ = Q.≤-refl

  tie₁ : ∀ a₁ a₂ p₁ p₂ z₁ → (a₂ - p₂) * (a₁ - z₁) ≡ (a₁ - p₁) * (a₂ - p₂) - (a₂ - p₂) * (z₁ - p₁)
  tie₁ = solve-∀

  zero₂ : ∀ c₁ p₁ p₂ z₁ → (c₁ - p₁) * (p₂ - p₂) - (p₂ - p₂) * (z₁ - p₁) ≡ 0ℚ
  zero₂ = solve-∀

  cross-red : ∀ a₁ p₁ c₂ p₂ c₁ → (a₁ - p₁) * (c₂ - p₂) - (p₂ - p₂) * (c₁ - p₁) ≡ (a₁ - p₁) * (c₂ - p₂)
  cross-red = solve-∀

pop₁ : ∀ {p b a z} → p <ˡ b → b <ˡ a → b ⪯ˡ z → z ⪯ˡ a →
  0ℚ ≤ orient b a z → orient p b a ≤ 0ℚ → 0ℚ ≤ orient p a z
pop₁ {p₁ , p₂} {b₁ , b₂} {a₁ , a₂} {z₁ , z₂} pb ba bz za g pba = go (Q.<-cmp b₂ a₂)
  where
  p₂≤b₂ : p₂ ≤ b₂
  p₂≤b₂ = <ˡ⇒≤₂ pb
  fb : 0ℚ ≤ (a₁ - p₁) * (b₂ - p₂) - (a₂ - p₂) * (b₁ - p₁)
  fb = subst (0ℚ ≤_) (sym (orient-swap′ (p₁ , p₂) (b₁ , b₂) (a₁ , a₂))) (nonpos pba)
  z≤a : z₂ ≤ a₂
  z≤a = ⪯ˡ⇒≤₂ za
  go : _ → 0ℚ ≤ (a₁ - p₁) * (z₂ - p₂) - (a₂ - p₂) * (z₁ - p₁)
  go (tri< b₂<a₂ _ _) = pos-cancel (sub-pos b₂<a₂)
    (subst (0ℚ ≤_) (sym (id₁ p₁ p₂ a₁ a₂ b₁ b₂ z₁ z₂))
      (Q.+-mono-≤ (nn* (sub-nn (Q.≤-trans p₂≤b₂ (Q.<⇒≤ b₂<a₂))) g)
                  (nn* (sub-nn z≤a) fb)))
  go (tri≈ _ e _) = fin (antisym (subst (_≤ z₂) e (⪯ˡ⇒≤₂ bz)) z≤a)
    where
    fin : a₂ ≡ z₂ → 0ℚ ≤ (a₁ - p₁) * (z₂ - p₂) - (a₂ - p₂) * (z₁ - p₁)
    fin refl = subst (0ℚ ≤_) (tie₁ a₁ a₂ p₁ p₂ z₁)
      (nn* (sub-nn (Q.≤-trans p₂≤b₂ (Q.≤-reflexive e))) (sub-nn (lex-tie′ za refl)))
  go (tri> _ _ a₂<b₂) = ⊥-elim (Q.<-irrefl refl (Q.<-≤-trans a₂<b₂ (<ˡ⇒≤₂ ba)))

pop₂ : ∀ {p a c z} → p <ˡ a → a <ˡ c → p ⪯ˡ z → z ⪯ˡ a →
  0ℚ ≤ orient p a z → orient p a c ≤ 0ℚ → 0ℚ ≤ orient p c z
pop₂ {p₁ , p₂} {a₁ , a₂} {c₁ , c₂} {z₁ , z₂} pa ac pz za f pac = go pa
  where
  p₂≤z₂ : p₂ ≤ z₂
  p₂≤z₂ = ⪯ˡ⇒≤₂ pz
  p₂≤a₂ : p₂ ≤ a₂
  p₂≤a₂ = <ˡ⇒≤₂ pa
  p₂≤c₂ : p₂ ≤ c₂
  p₂≤c₂ = Q.≤-trans p₂≤a₂ (<ˡ⇒≤₂ ac)
  oca : 0ℚ ≤ (c₁ - p₁) * (a₂ - p₂) - (c₂ - p₂) * (a₁ - p₁)
  oca = subst (0ℚ ≤_) (sym (orient-swap′ (p₁ , p₂) (a₁ , a₂) (c₁ , c₂))) (nonpos pac)
  go : (p₁ , p₂) <ˡ (a₁ , a₂) → 0ℚ ≤ (c₁ - p₁) * (z₂ - p₂) - (c₂ - p₂) * (z₁ - p₁)
  go (inj₁ p₂<a₂) = pos-cancel (sub-pos p₂<a₂)
    (subst (0ℚ ≤_) (sym (id₂ p₁ p₂ a₁ a₂ c₁ c₂ z₁ z₂))
      (Q.+-mono-≤ (nn* oca (sub-nn p₂≤z₂)) (nn* f (sub-nn p₂≤c₂))))
  go (inj₂ (e , p₁<a₁)) = fin e
    where
    -- here a₂ = p₂, so z₂ = p₂ and c₂ = p₂
    fin : p₂ ≡ a₂ → _
    fin refl = fin′ (antisym (⪯ˡ⇒≤₂ za) p₂≤z₂) cc
      where
      cc : c₂ ≡ p₂
      cc = antisym (nonpos-sub (pos-nonpos (sub-pos p₁<a₁) (subst (_≤ 0ℚ) (cross-red a₁ p₁ c₂ p₂ c₁) pac′))) p₂≤c₂′
        where
        pac′ : (a₁ - p₁) * (c₂ - p₂) - (p₂ - p₂) * (c₁ - p₁) ≤ 0ℚ
        pac′ = pac
        p₂≤c₂′ : p₂ ≤ c₂
        p₂≤c₂′ = p₂≤c₂
      fin′ : z₂ ≡ p₂ → c₂ ≡ p₂ → 0ℚ ≤ (c₁ - p₁) * (z₂ - p₂) - (c₂ - p₂) * (z₁ - p₁)
      fin′ refl refl = subst (0ℚ ≤_) (sym (zero₂ c₁ p₁ p₂ z₁)) Q.≤-refl
