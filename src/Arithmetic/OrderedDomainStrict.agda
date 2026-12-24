{-# OPTIONS --safe --without-K #-}
-- Equality in Minkowski's inequality for the lengths of Arithmetic.OrderedDomainLength
-- puts the middle point on the segment, for every ordered domain K with an embedding of ℚ.
-- If a + b ≤ c for lengths a = |z - p|, b = |q - z|, c = |q - p|, then c = a + b, so
-- ι(v·w) = ab. Then ι((v·w)²) = ι(‖v‖²‖w‖²), and Lagrange's identity in ℚ gives
-- cross(v, w)² = 0 after `ι-inj0`. Also v·w ≥ 0, since ι(v·w) = ab ≥ 0 and ι reflects 0.
-- Arithmetic.SegmentCollinear.collinear-seg then yields `Seg p q z`.
open import Arithmetic.OrderedDomain using (OrderedDomain; module Lemmas)
open import Arithmetic.OrderedDomainLength using (Embedding; module Lengths)
module Arithmetic.OrderedDomainStrict (K : OrderedDomain) (E : Embedding K) where

open import Arithmetic.ConvexSplit using (Point; add; diff)
open import Arithmetic.EuclidLength using (norm²; dot; lagrange)
open import Arithmetic.LengthLaws using (LengthLaws)
open import Arithmetic.ProjectionChain using (cross)
open import Arithmetic.Segment using (Seg)
open import Arithmetic.SegmentCollinear using (collinear-seg)
open import Data.Empty using (⊥-elim)
open import Data.Product.Base using (_,_)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ) renaming (_+_ to _+ℚ_; _-_ to _-ℚ_; _*_ to _*ℚ_; _≤_ to _≤ℚ_)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)

private module Len = Lengths K E
open Len using (IsLenK; lengths)
open OrderedDomain K
open Lemmas K
open Embedding E
open S using (solve; _:+_; _:*_; _:=_)

private
  half : ∀ {x y} → x + x ≡ y + y → x ≡ y
  half {x} {y} e with ≤-total x y
  ... | inj₁ h = +-cancelʳ y (≤-antisym (+-mono-≤ h ≤-refl) (≤-trans (≤-reflexive (sym e)) (+-mono-≤ ≤-refl h)))
  ... | inj₂ h = sym (+-cancelʳ x (≤-antisym (+-mono-≤ h ≤-refl) (≤-trans (≤-reflexive e) (+-mono-≤ ≤-refl h))))

  cancelˡ : ∀ {p x y} → p + x ≡ p + y → x ≡ y
  cancelˡ {p} {x} {y} e = +-cancelʳ p (trans (+-comm x p) (trans e (+-comm p y)))

  idʳ : ∀ x → x + 0# ≡ x
  idʳ x = trans (+-comm x 0#) (+-identityˡ x)

  expand : ∀ a b → (a + b) * (a + b) ≡ (a * a + b * b) + (a * b + a * b)
  expand = λ a b → solve 2 (λ a b → ((a :+ b) :* (a :+ b)) := (((a :* a) :+ (b :* b)) :+ ((a :* b) :+ (a :* b)))) refl a b

  sq-prod : ∀ a b → (a * b) * (a * b) ≡ (a * a) * (b * b)
  sq-prod = λ a b → solve 2 (λ a b → ((a :* b) :* (a :* b)) := ((a :* a) :* (b :* b))) refl a b

  norm²-add : ∀ x₁ y₁ x₂ y₂ → norm² (add (x₁ , y₁) (x₂ , y₂)) ≡
    norm² (x₁ , y₁) +ℚ norm² (x₂ , y₂) +ℚ (dot (x₁ , y₁) (x₂ , y₂) +ℚ dot (x₁ , y₁) (x₂ , y₂))
  norm²-add = go
    where
    go : ∀ x₁ y₁ x₂ y₂ → (x₁ +ℚ x₂) *ℚ (x₁ +ℚ x₂) +ℚ (y₁ +ℚ y₂) *ℚ (y₁ +ℚ y₂)
      ≡ (x₁ *ℚ x₁ +ℚ y₁ *ℚ y₁) +ℚ (x₂ *ℚ x₂ +ℚ y₂ *ℚ y₂) +ℚ ((x₁ *ℚ x₂ +ℚ y₁ *ℚ y₂) +ℚ (x₁ *ℚ x₂ +ℚ y₁ *ℚ y₂))
    go = solve-∀

  re : ∀ n d → n ≡ d +ℚ (n -ℚ d)
  re = solve-∀

  sq-zero : ∀ t → t *ℚ t ≡ 0ℚ → t ≡ 0ℚ
  sq-zero t h with Q.p*q≡0⇒p≡0∨q≡0 {t} {t} h
  ... | inj₁ e = e
  ... | inj₂ e = e

  -- ι(v·w) = ab under equality in Minkowski.
  parallel-dot : ∀ {x₁ y₁ x₂ y₂ a b c} → IsLenK (x₁ , y₁) a → IsLenK (x₂ , y₂) b →
    IsLenK (add (x₁ , y₁) (x₂ , y₂)) c → c ≡ a + b → ι (dot (x₁ , y₁) (x₂ , y₂)) ≡ a * b
  parallel-dot {x₁} {y₁} {x₂} {y₂} {a} {b} {c} A B C c≡ = half (cancelˡ e1)
    where
    v = x₁ , y₁
    w = x₂ , y₂
    cc : c * c ≡ (ι (norm² v) + ι (norm² w)) + (ι (dot v w) + ι (dot v w))
    cc = trans (Len.IsLenK.square C) (trans (cong ι (norm²-add x₁ y₁ x₂ y₂))
      (trans (ι-+ _ _) (cong₂ _+_ (ι-+ _ _) (ι-+ _ _))))
    e1 : (ι (norm² v) + ι (norm² w)) + (ι (dot v w) + ι (dot v w))
       ≡ (ι (norm² v) + ι (norm² w)) + (a * b + a * b)
    e1 = trans (sym cc) (trans (cong (λ t → t * t) c≡) (trans (expand a b)
      (cong₂ _+_ (cong₂ _+_ (Len.IsLenK.square A) (Len.IsLenK.square B)) refl)))

  strict-cross : ∀ {x₁ y₁ x₂ y₂ a b c} → IsLenK (x₁ , y₁) a → IsLenK (x₂ , y₂) b →
    IsLenK (add (x₁ , y₁) (x₂ , y₂)) c → c ≡ a + b → x₁ *ℚ y₂ -ℚ y₁ *ℚ x₂ ≡ 0ℚ
  strict-cross {x₁} {y₁} {x₂} {y₂} {a} {b} {c} A B C c≡ = trans (sym ring) (sq-zero _ cr0)
    where
    v = x₁ , y₁
    w = x₂ , y₂
    dd = dot v w *ℚ dot v w
    P = ι (dot v w)
    sqD : ι dd ≡ ι (norm² v *ℚ norm² w)
    sqD = trans (ι-* _ _) (trans (cong₂ _*_ (parallel-dot A B C c≡) (parallel-dot A B C c≡))
      (trans (sq-prod a b) (trans (cong₂ _*_ (Len.IsLenK.square A) (Len.IsLenK.square B)) (sym (ι-* _ _)))))
    tl : norm² v *ℚ norm² w ≡ dd +ℚ ((x₁ *ℚ y₂ -ℚ x₂ *ℚ y₁) *ℚ (x₁ *ℚ y₂ -ℚ x₂ *ℚ y₁))
    tl = trans (re _ dd) (cong (dd +ℚ_) (lagrange x₁ y₁ x₂ y₂))
    e2 : ι dd + ι ((x₁ *ℚ y₂ -ℚ x₂ *ℚ y₁) *ℚ (x₁ *ℚ y₂ -ℚ x₂ *ℚ y₁)) ≡ ι dd + 0#
    e2 = trans (sym (ι-+ _ _)) (trans (cong ι (sym tl)) (trans (sym sqD) (sym (idʳ _))))
    cr0 : (x₁ *ℚ y₂ -ℚ x₂ *ℚ y₁) *ℚ (x₁ *ℚ y₂ -ℚ x₂ *ℚ y₁) ≡ 0ℚ
    cr0 = ι-inj0 (cancelˡ e2)
    ring : x₁ *ℚ y₂ -ℚ x₂ *ℚ y₁ ≡ x₁ *ℚ y₂ -ℚ y₁ *ℚ x₂
    ring = rg x₁ y₁ x₂ y₂
      where
      rg : ∀ x₁ y₁ x₂ y₂ → x₁ *ℚ y₂ -ℚ x₂ *ℚ y₁ ≡ x₁ *ℚ y₂ -ℚ y₁ *ℚ x₂
      rg = solve-∀

  dot-nonneg : ∀ {x₁ y₁ x₂ y₂ a b c} → IsLenK (x₁ , y₁) a → IsLenK (x₂ , y₂) b →
    IsLenK (add (x₁ , y₁) (x₂ , y₂)) c → c ≡ a + b → 0ℚ ≤ℚ dot (x₁ , y₁) (x₂ , y₂)
  dot-nonneg {x₁} {y₁} {x₂} {y₂} {a} {b} {c} A B C c≡ with Q.<-cmp (dot (x₁ , y₁) (x₂ , y₂)) 0ℚ
  ... | tri> _ _ pos = Q.<⇒≤ pos
  ... | tri≈ _ z _ = Q.≤-reflexive (sym z)
  ... | tri< neg _ _ = ⊥-elim (Q.<-irrefl (ι-inj0 i0) neg)
    where
    ab0 : 0# ≤ a * b
    ab0 = mul⁺ (IsLenK.nonneg A) (IsLenK.nonneg B)
    le : ι (dot (x₁ , y₁) (x₂ , y₂)) ≤ 0#
    le = subst (λ t → ι (dot (x₁ , y₁) (x₂ , y₂)) ≤ t) ι-0 (ι-≤ (Q.<⇒≤ neg))
    i0 : ι (dot (x₁ , y₁) (x₂ , y₂)) ≡ 0#
    i0 = ≤-antisym le (subst (0# ≤_) (sym (parallel-dot A B C c≡)) ab0)

  add-diff : ∀ p z q → add (diff z p) (diff q z) ≡ diff q p
  add-diff (p₁ , p₂) (z₁ , z₂) (q₁ , q₂) = cong₂ _,_ (e p₁ z₁ q₁) (e p₂ z₂ q₂)
    where
    e : ∀ p z q → (z -ℚ p) +ℚ (q -ℚ z) ≡ q -ℚ p
    e = solve-∀

  strict-at : ∀ p z q {a b c} → IsLenK (diff z p) a → IsLenK (diff q z) b → IsLenK (diff q p) c →
    a + b ≤ c → Seg p q z
  strict-at (p₁ , p₂) (z₁ , z₂) (q₁ , q₂) {a} {b} {c} A B C h =
    collinear-seg (p₁ , p₂) (z₁ , z₂) (q₁ , q₂)
      (strict-cross A B C' c≡)
      (dot-nonneg A B C' c≡)
    where
    C' : IsLenK (add (z₁ -ℚ p₁ , z₂ -ℚ p₂) (q₁ -ℚ z₁ , q₂ -ℚ z₂)) c
    C' = subst (λ u → IsLenK u c) (sym (add-diff (p₁ , p₂) (z₁ , z₂) (q₁ , q₂))) C
    c≡ : c ≡ a + b
    c≡ = ≤-antisym (LengthLaws.len-triangle lengths A B C') h

-- Strict convexity in the form `StrictSegments.strict` takes.
ordered-strict : ∀ {p z q a b c} → IsLenK (diff z p) a → IsLenK (diff q z) b → IsLenK (diff q p) c →
  a + b ≤ c → Seg p q z
ordered-strict {p} {z} {q} = strict-at p z q
