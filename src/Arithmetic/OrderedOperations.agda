{-# OPTIONS --safe --without-K #-}
-- Strict order, minimum, maximum and absolute value on an ordered domain.
--
-- `Operations K` asks for a strict order, two operators and an absolute value
-- together with the laws that determine them. `standard K` defines all of them
-- from the decidable order, with the standard library's
-- Algebra.Construct.NaturalChoice. A carrier with its own operations, such as
-- ℚ, can supply those instead. `Laws` derives the order facts used by
-- Arithmetic.ChainSpreadOver, SignSplitOver and ProjectionChainOver.
module Arithmetic.OrderedOperations where

open import Algebra.Bundles using (Monoid; CommutativeRing)
open import Algebra.Construct.NaturalChoice.Base using (MinOperator; MaxOperator)
import Algebra.Construct.NaturalChoice.Max as Max
import Algebra.Construct.NaturalChoice.Min as Min
import Algebra.Construct.NaturalChoice.MinMaxOp as MinMaxOp
open import Arithmetic.OrderedDomain using (OrderedDomain; module Lemmas)
open import Data.Product.Base using (_,_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Level using (0ℓ)
open import Relation.Binary.Bundles using (TotalOrder; TotalPreorder)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Binary.Structures using (IsDecTotalOrder)
open import Relation.Nullary.Decidable using (Dec; yes; no)
open import Relation.Nullary.Negation.Core using (¬_; contradiction)

totalOrder : OrderedDomain → TotalOrder 0ℓ 0ℓ 0ℓ
totalOrder K = record { isTotalOrder = IsDecTotalOrder.isTotalOrder (OrderedDomain.isDecTotalOrder K) }

record Operations (K : OrderedDomain) : Set₁ where
  open OrderedDomain K
  infix 4 _<_
  field
    _<_         : Carrier → Carrier → Set
    <⇒≱         : ∀ {a b} → a < b → ¬ (b ≤ a)
    ≰⇒>         : ∀ {a b} → ¬ (a ≤ b) → b < a
    minOperator : MinOperator (TotalOrder.totalPreorder (totalOrder K))
    maxOperator : MaxOperator (TotalOrder.totalPreorder (totalOrder K))
    ∣_∣         : Carrier → Carrier
    0≤p⇒∣p∣≡p   : ∀ {p} → 0# ≤ p → ∣ p ∣ ≡ p
    p≤0⇒∣p∣≡-p  : ∀ {p} → p ≤ 0# → ∣ p ∣ ≡ - p

  open MinOperator minOperator public using (_⊓_)
  open MaxOperator maxOperator public using (_⊔_)

module _ (K : OrderedDomain) where
  open OrderedDomain K
  private module L = Lemmas K

  private
    -0≡0 : - 0# ≡ 0#
    -0≡0 = trans (sym (L.+-identityˡ (- 0#))) (L.+-inverseʳ 0#)

    abs : Carrier → Carrier
    abs p with L.≤-total 0# p
    ... | inj₁ _ = p
    ... | inj₂ _ = - p

    abs-nonNeg : ∀ {p} → 0# ≤ p → abs p ≡ p
    abs-nonNeg {p} h with L.≤-total 0# p
    ... | inj₁ _   = refl
    ... | inj₂ p≤0 = subst (λ q → - q ≡ q) (L.≤-antisym h p≤0) -0≡0

    abs-nonPos : ∀ {p} → p ≤ 0# → abs p ≡ - p
    abs-nonPos {p} h with L.≤-total 0# p
    ... | inj₁ 0≤p = subst (λ q → q ≡ - q) (L.≤-antisym 0≤p h) (sym -0≡0)
    ... | inj₂ _   = refl

    ≰⇒>′ : ∀ {a b} → ¬ (a ≤ b) → b L.< a
    ≰⇒>′ {a} {b} h with L.≤-total a b
    ... | inj₁ a≤b = contradiction a≤b h
    ... | inj₂ b≤a = b≤a , λ e → h (L.≤-reflexive (sym e))

  -- The strict order of Arithmetic.OrderedDomain, and minimum, maximum and
  -- absolute value by comparison.
  standard : Operations K
  standard = record
    { _<_         = L._<_
    ; <⇒≱         = λ (a≤b , a≢b) b≤a → a≢b (L.≤-antisym a≤b b≤a)
    ; ≰⇒>         = ≰⇒>′
    ; minOperator = Min.minOperator (totalOrder K)
    ; maxOperator = Max.maxOperator (totalOrder K)
    ; ∣_∣         = abs
    ; 0≤p⇒∣p∣≡p   = abs-nonNeg
    ; p≤0⇒∣p∣≡-p  = abs-nonPos
    }

module Laws (K : OrderedDomain) (Op : Operations K) where
  open OrderedDomain K hiding (+-mono-≤; mul⁺)
  open Operations Op public using (<⇒≱; ≰⇒>; 0≤p⇒∣p∣≡p; p≤0⇒∣p∣≡-p)
  open Operations Op using (_<_; _⊓_; _⊔_; ∣_∣; minOperator; maxOperator)
  private module L = Lemmas K
  open L public using
    ( ≤-refl; ≤-trans; ≤-antisym; ≤-total; ≤-reflexive; _≤?_
    ; +-identityˡ; +-identityʳ; +-assoc; +-comm; *-comm; *-zeroʳ
    ; +-monoˡ-≤; +-monoʳ-≤; neg-nonneg; ≤0 )
  open OrderedDomain K public using (+-mono-≤; mul⁺)
  open MinMaxOp minOperator maxOperator public using
    ( ⊓-assoc; ⊔-assoc; ⊓-idem; ⊔-idem; ⊓-sel; ⊔-sel )
    renaming ( x⊓y≤x to p⊓q≤p; x⊓y≤y to p⊓q≤q; x≤x⊔y to p≤p⊔q; x≤y⊔x to p≤q⊔p )
  open MinOperator minOperator public using ()
    renaming (x≤y⇒x⊓y≈x to p≤q⇒p⊓q≡p; x≥y⇒x⊓y≈y to p≥q⇒p⊓q≡q)
  open MaxOperator maxOperator public using ()
    renaming (x≤y⇒x⊔y≈y to p≤q⇒p⊔q≡q; x≥y⇒x⊔y≈x to p≥q⇒p⊔q≡p)
  open L.S using (solve; _:+_; :-_; _:=_)

  +-0-monoid : Monoid 0ℓ 0ℓ
  +-0-monoid = CommutativeRing.+-monoid commutativeRing

  -- Strict and weak order
  <⇒≤ : ∀ {a b} → a < b → a ≤ b
  <⇒≤ {a} {b} a<b with ≤-total a b
  ... | inj₁ a≤b = a≤b
  ... | inj₂ b≤a = contradiction b≤a (<⇒≱ a<b)

  ≮⇒≥ : ∀ {a b} → ¬ (a < b) → b ≤ a
  ≮⇒≥ {a} {b} h with b ≤? a
  ... | yes b≤a = b≤a
  ... | no  b≰a = contradiction (≰⇒> b≰a) h

  ≤⇒≯ : ∀ {a b} → a ≤ b → ¬ (b < a)
  ≤⇒≯ a≤b b<a = <⇒≱ b<a a≤b

  <-asym : ∀ {a b} → a < b → ¬ (b < a)
  <-asym a<b b<a = <⇒≱ a<b (<⇒≤ b<a)

  <-≤-trans : ∀ {a b c} → a < b → b ≤ c → a < c
  <-≤-trans a<b b≤c = ≰⇒> (λ c≤a → <⇒≱ a<b (≤-trans b≤c c≤a))

  _<?_ : ∀ a b → Dec (a < b)
  a <? b with b ≤? a
  ... | yes b≤a = no (≤⇒≯ b≤a)
  ... | no  b≰a = yes (≰⇒> b≰a)

  -- Signs
  neg-involutive : ∀ a → - (- a) ≡ a
  neg-involutive = λ a → solve 1 (λ a → :- (:- a) := a) refl a

  neg-distrib-+ : ∀ a b → - (a + b) ≡ - a + - b
  neg-distrib-+ = λ a b → solve 2 (λ a b → :- (a :+ b) := (:- a) :+ (:- b)) refl a b

  -0≡0 : - 0# ≡ 0#
  -0≡0 = trans (sym (+-identityˡ (- 0#))) (L.+-inverseʳ 0#)

  nonneg-neg : ∀ {a} → 0# ≤ a → - a ≤ 0#
  nonneg-neg {a} h = ≤0 (≤-trans h (≤-reflexive (sym (neg-involutive a))))

  neg<0 : ∀ {a} → 0# < a → - a < 0#
  neg<0 {a} h = ≰⇒> (λ 0≤-a → <⇒≱ h (≤0 0≤-a))

  0<neg : ∀ {a} → a < 0# → 0# < - a
  0<neg {a} h = ≰⇒> (λ -a≤0 → <⇒≱ h (≤-trans (neg-nonneg -a≤0) (≤-reflexive (neg-involutive a))))

  0<neg⇒<0 : ∀ a → 0# < - a → a < 0#
  0<neg⇒<0 a h = ≰⇒> (λ 0≤a → <⇒≱ h (nonneg-neg 0≤a))

  *-nonneg-nonpos : ∀ {a b} → 0# ≤ a → b ≤ 0# → a * b ≤ 0#
  *-nonneg-nonpos {a} ha hb = ≤-trans (L.*-monoˡ-≤-nonneg a ha hb) (≤-reflexive (*-zeroʳ a))

  *-pos : ∀ {a b} → 0# < a → 0# < b → 0# < a * b
  *-pos {a} {b} ha hb = ≰⇒> zero-factor
    where
    zero-factor : ¬ (a * b ≤ 0#)
    zero-factor h with no-zero-divisors (≤-antisym h (mul⁺ (<⇒≤ ha) (<⇒≤ hb)))
    ... | inj₁ a≡0 = <⇒≱ ha (≤-reflexive a≡0)
    ... | inj₂ b≡0 = <⇒≱ hb (≤-reflexive b≡0)

  ∣-p∣≡∣p∣ : ∀ p → ∣ - p ∣ ≡ ∣ p ∣
  ∣-p∣≡∣p∣ p with ≤-total 0# p
  ... | inj₁ h = trans (p≤0⇒∣p∣≡-p (nonneg-neg h)) (trans (neg-involutive p) (sym (0≤p⇒∣p∣≡p h)))
  ... | inj₂ h = trans (0≤p⇒∣p∣≡p (neg-nonneg h)) (sym (p≤0⇒∣p∣≡-p h))

  private
    half : ∀ {a b} → a ≤ b → a + a ≡ b + b → b ≤ a
    half {a} {b} a≤b eq = ≤-reflexive (L.+-cancelʳ b
      (≤-antisym (≤-trans (≤-reflexive (sym eq)) (+-monoʳ-≤ a a≤b)) (+-monoˡ-≤ b a≤b)))

  -- Doubling is injective.
  double-inj : ∀ {a b} → a + a ≡ b + b → a ≡ b
  double-inj {a} {b} eq with ≤-total a b
  ... | inj₁ a≤b = ≤-antisym a≤b (half a≤b eq)
  ... | inj₂ b≤a = ≤-antisym (half b≤a (sym eq)) b≤a
