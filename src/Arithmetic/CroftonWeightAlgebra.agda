{-# OPTIONS --safe --without-K #-}
-- Additivity of the boundary value φV and of the sector weight in the gap.
--
-- For a gap d ∈ ℚ² and a vector A, φV d A = (ι cross(A,d) , ℓA) is linear in d
-- because cross(A,·) is. Over the fractions of K (Arithmetic.CroftonPrice):
--
--   φV-add   φV (d ⊞ e) A ≈ φV d A ⊞ φV e A
--   φV-neg   φV (−d) A    ≈ −(φV d A)
--   wt-add   wt (d ⊞ e) A B ≈ wt d A B ⊞ wt e A B
--   wt-neg   wt (−d) A B    ≈ −(wt d A B)
--
-- The ℚ-to-K bridge is `ι-neg` and `cross-add`: ι is additive, hence
-- ι(−x) = −ι x, and cross A (d + e) = cross A d + cross A e in ℚ.
module Arithmetic.CroftonWeightAlgebra where

open import Arithmetic.CroftonRay using (isZero?; zeroP)
import Arithmetic.CroftonPrice as CP
import Arithmetic.CroftonRay as CR
import Arithmetic.CroftonSum as CS
open import Arithmetic.CroftonSectors renaming (_⊞_ to _⊞v_)
open import Arithmetic.CroftonWeight using (crossℚ)
open import Arithmetic.OrderedDomain using (OrderedDomain; module Lemmas)
open import Arithmetic.OrderedDomainLength using (Embedding; module Lengths)
open import Arithmetic.ProjectionChain using (Vec; neg)
open import Data.Integer.Base using (+_)
open import Data.Product.Base using (Σ; _,_; proj₁)
open import Data.Rational.Base as ℚ using (ℚ) renaming (_+_ to _+ℚ_; _*_ to _*ℚ_; _-_ to _-ℚ_; -_ to -ℚ_)
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Relation.Nullary.Decidable using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)

cross-add : ∀ A d e → crossℚ A (d ⊞v e) ≡ crossℚ A d +ℚ crossℚ A e
cross-add (a₁ , a₂) (d₁ , d₂) (e₁ , e₂) = go a₁ a₂ d₁ d₂ e₁ e₂
  where
  go : ∀ a₁ a₂ d₁ d₂ e₁ e₂ → a₁ *ℚ (d₂ +ℚ e₂) -ℚ a₂ *ℚ (d₁ +ℚ e₁) ≡ (a₁ *ℚ d₂ -ℚ a₂ *ℚ d₁) +ℚ (a₁ *ℚ e₂ -ℚ a₂ *ℚ e₁)
  go = solve-∀

cross-neg : ∀ A d → crossℚ A (neg d) ≡ -ℚ crossℚ A d
cross-neg (a₁ , a₂) (d₁ , d₂) = go a₁ a₂ d₁ d₂
  where
  go : ∀ a₁ a₂ d₁ d₂ → a₁ *ℚ (-ℚ d₂) -ℚ a₂ *ℚ (-ℚ d₁) ≡ -ℚ (a₁ *ℚ d₂ -ℚ a₂ *ℚ d₁)
  go = solve-∀

module _ (K : OrderedDomain) (E : Embedding K) where
  open OrderedDomain K using (Carrier; 0#; 1#; _+_; _*_; -_)
  open Lemmas K
  open S using (solve; _:+_; _:*_; :-_; _:=_; con)
  open Embedding E
  open Lengths K E using (IsLenK)
  open CP.Frac
  private
    Frac = CP.Frac K E
    fr = CP.fr K E
    infix 4 _≈_
    infixl 6 _⊞F_ _⊟F_
    _≈_ : Frac → Frac → Set
    _≈_ = CP._≈_ K E
    _⊞F_ _⊟F_ : Frac → Frac → Frac
    _⊞F_ = CP._⊞_ K E
    _⊟F_ = CP._⊟_ K E

  -- ι is a homomorphism for negation
  ι-neg : ∀ x → ι (-ℚ x) ≡ - ι x
  ι-neg x = trans (sym (add-cancel (ι (-ℚ x)) (ι x)))
    (trans (cong (λ t → t + - ι x) (trans (sym (ι-+ (-ℚ x) x)) (trans (cong ι (neg-inv x)) ι-0)))
      (zl (- ι x)))
    where
    neg-inv : ∀ x → -ℚ x +ℚ x ≡ ℚ.0ℚ
    neg-inv = solve-∀
    add-cancel : ∀ a b → a + b + - b ≡ a
    add-cancel = λ a b → solve 2 (λ a b → ((a :+ b) :+ (:- b)) := a) refl a b
    zl : ∀ a → 0# + a ≡ a
    zl = λ a → solve 1 (λ a → (con (+ 0) :+ a) := a) refl a

  -- the negative of a fraction
  negF : Frac → Frac
  negF x = CP._/_[_] (- num x) (den x) (den≢0 x)

  negF-⊟ : ∀ a b → negF a ⊟F negF b ≈ negF (a ⊟F b)
  negF-⊟ a b = go (num a) (num b) (den a) (den b)
    where
    go : ∀ n m d e → ((- n) * e + - ((- m) * d)) * (d * e) ≡ (- (n * e + - (m * d))) * (d * e)
    go = λ n m d e → solve 4 (λ n m d e → (((:- n) :* e) :+ (:- ((:- m) :* d))) :* (d :* e)
      := (:- ((n :* e) :+ (:- (m :* d)))) :* (d :* e)) refl n m d e

  ⊟⊞-dist : ∀ a₁ a₂ b₁ b₂ → (a₁ ⊞F a₂) ⊟F (b₁ ⊞F b₂) ≈ (a₁ ⊟F b₁) ⊞F (a₂ ⊟F b₂)
  ⊟⊞-dist a₁ a₂ b₁ b₂ = go (num a₁) (num a₂) (num b₁) (num b₂) (den a₁) (den a₂) (den b₁) (den b₂)
    where
    go : ∀ n₁ n₂ m₁ m₂ d₁ d₂ e₁ e₂ →
      ((n₁ * d₂ + n₂ * d₁) * (e₁ * e₂) + - ((m₁ * e₂ + m₂ * e₁) * (d₁ * d₂))) * (((d₁ * e₁) * (d₂ * e₂)))
      ≡ ((n₁ * e₁ + - (m₁ * d₁)) * (d₂ * e₂) + (n₂ * e₂ + - (m₂ * d₂)) * (d₁ * e₁)) * ((d₁ * d₂) * (e₁ * e₂))
    go = λ n₁ n₂ m₁ m₂ d₁ d₂ e₁ e₂ → solve 8 (λ n₁ n₂ m₁ m₂ d₁ d₂ e₁ e₂ →
      ((((n₁ :* d₂) :+ (n₂ :* d₁)) :* (e₁ :* e₂)) :+ (:- (((m₁ :* e₂) :+ (m₂ :* e₁)) :* (d₁ :* d₂)))) :* ((d₁ :* e₁) :* (d₂ :* e₂))
      := ((((n₁ :* e₁) :+ (:- (m₁ :* d₁))) :* (d₂ :* e₂)) :+ (((n₂ :* e₂) :+ (:- (m₂ :* d₂))) :* (d₁ :* e₁))) :* ((d₁ :* d₂) :* (e₁ :* e₂)))
      refl n₁ n₂ m₁ m₂ d₁ d₂ e₁ e₂

  module WithTotal (tl : ∀ v → Σ Carrier (IsLenK v)) where
    open CR.WithTotal K E tl using (φV; φV-go)

    private
      -- the Dec-split value of φV at a nonzero A is ι cross(A,d)/ℓA
      φV-add-go : ∀ d e A (t : Dec (A ≡ zeroP)) → CP._≈_ K E (φV-go (d ⊞v e) A t) (φV-go d A t ⊞F φV-go e A t)
      φV-add-go d e A (yes _) = go
        where go : 0# * (1# * 1#) ≡ (0# * 1# + 0# * 1#) * 1#
              go = solve 0 (con (+ 0) :* (con (+ 1) :* con (+ 1)) := (((con (+ 0) :* con (+ 1)) :+ (con (+ 0) :* con (+ 1))) :* con (+ 1))) refl
      φV-add-go d e A (no nz) = trans (cong (λ t → t * (L * L)) h) (go (ι (crossℚ A d)) (ι (crossℚ A e)) L)
        where
        L = proj₁ (tl A)
        h = trans (cong ι (cross-add A d e)) (ι-+ _ _)
        go : ∀ x y L → (x + y) * (L * L) ≡ (x * L + y * L) * L
        go = λ x y L → solve 3 (λ x y L → ((x :+ y) :* (L :* L)) := (((x :* L) :+ (y :* L)) :* L)) refl x y L

      φV-neg-go : ∀ d A (t : Dec (A ≡ zeroP)) → CP._≈_ K E (φV-go (neg d) A t) (negF (φV-go d A t))
      φV-neg-go d A (yes _) = go
        where go : 0# * 1# ≡ (- 0#) * 1#
              go = solve 0 ((con (+ 0) :* con (+ 1)) := ((:- con (+ 0)) :* con (+ 1))) refl
      φV-neg-go d A (no nz) = cong (λ t → t * L) (trans (cong ι (cross-neg A d)) (ι-neg _))
        where L = proj₁ (tl A)

    φV-add : ∀ d e A → φV (d ⊞v e) A ≈ φV d A ⊞F φV e A
    φV-add d e A = φV-add-go d e A (isZero? A)

    φV-neg : ∀ d A → φV (neg d) A ≈ negF (φV d A)
    φV-neg d A = φV-neg-go d A (isZero? A)

    open CS.WithTotal K E tl using (wt)

    wt-add : ∀ d e A B → wt (d ⊞v e) A B ≈ wt d A B ⊞F wt e A B
    wt-add d e A B = CP.≈-trans K E {wt (d ⊞v e) A B} {(φV d A ⊞F φV e A) ⊟F (φV d B ⊞F φV e B)} {wt d A B ⊞F wt e A B}
      (CP.⊟-cong K E {φV (d ⊞v e) A} {φV d A ⊞F φV e A} {φV (d ⊞v e) B} {φV d B ⊞F φV e B} (φV-add d e A) (φV-add d e B))
      (⊟⊞-dist (φV d A) (φV e A) (φV d B) (φV e B))

    wt-neg : ∀ d A B → wt (neg d) A B ≈ negF (wt d A B)
    wt-neg d A B = CP.≈-trans K E {wt (neg d) A B} {negF (φV d A) ⊟F negF (φV d B)} {negF (wt d A B)}
      (CP.⊟-cong K E {φV (neg d) A} {negF (φV d A)} {φV (neg d) B} {negF (φV d B)} (φV-neg d A) (φV-neg d B))
      (negF-⊟ (φV d A) (φV d B))
