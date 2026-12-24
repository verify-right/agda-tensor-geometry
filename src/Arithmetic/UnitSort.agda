{-# OPTIONS --safe --without-K #-}
-- Sorting vectors of the closed upper half plane by angle, over an ordered domain K.
--
-- On `Upper` vectors, `Before p q` (p × q ≥ 0) is a total preorder. Transitivity uses the
-- Plücker identity (a × c) b = (a × b) c + (b × c) a: its second coordinate settles b₂ > 0, and
-- for b₂ = 0 (b on the positive x-axis) a × b ≥ 0 forces a₂ = 0.  Insertion sort then gives a
-- list sorted by `Before` with the same members.
open import Arithmetic.OrderedDomain using (OrderedDomain; module Lemmas)
open import Arithmetic.OrderedOperations using (standard; Operations; module Laws)
module Arithmetic.UnitSort (K : OrderedDomain) where

open OrderedDomain K
open Lemmas K hiding (_<_)
open Operations (standard K) using (_<_)
open S using (solve; _:+_; _:*_; :-_; _:=_; con)
open import Arithmetic.UnitChord K
open import Arithmetic.UnitChain K using (Before; cross-flip; cross-self)
import Arithmetic.ProjectionChainOver K (standard K) as P
open import Data.Empty using (⊥-elim)
open import Data.Integer.Base using (+_)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All as All
open import Data.List.Relation.Unary.AllPairs using (AllPairs; []; _∷_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂; ∃)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary.Decidable using (yes; no)
private module Q = Laws K (standard K)

private
  nn* : ∀ {a b} → 0# ≤ a → 0# ≤ b → 0# ≤ a * b
  nn* = mul⁺

  0≤upper₂ : ∀ {x} → P.Upper x → 0# ≤ proj₂ x
  0≤upper₂ (inj₁ h) = Q.<⇒≤ h
  0≤upper₂ (inj₂ (z , _)) = ≤-reflexive (sym z)

  <⇒nz : ∀ {x} → 0# < x → x ≢ 0#
  <⇒nz h e = Q.<⇒≱ h (≤-reflexive e)

  plucker₂ : ∀ a b c → crossV a c * proj₂ b ≡ crossV a b * proj₂ c + crossV b c * proj₂ a
  plucker₂ (a₁ , a₂) (b₁ , b₂) (c₁ , c₂) = solve 6 (λ a₁ a₂ b₁ b₂ c₁ c₂ →
    ((a₁ :* c₂ :+ :- (a₂ :* c₁)) :* b₂) := ((a₁ :* b₂ :+ :- (a₂ :* b₁)) :* c₂ :+ (b₁ :* c₂ :+ :- (b₂ :* c₁)) :* a₂)) refl a₁ a₂ b₁ b₂ c₁ c₂

  -- a × b ≥ 0 with b on the positive x-axis and a upper forces a₂ = 0.
  a2zero : ∀ {a b : V} → P.Upper a → 0# < proj₁ b → proj₂ b ≡ 0# → 0# ≤ crossV a b → proj₂ a ≡ 0#
  a2zero {a₁ , a₂} {b₁ , b₂} Ua pb z c = ≤-antisym a2≤0 (0≤upper₂ Ua)
    where
    e : crossV (a₁ , a₂) (b₁ , b₂) ≡ - (b₁ * a₂)
    e = trans (cong (λ t → a₁ * t + - (a₂ * b₁)) z)
          (solve 3 (λ a₁ a₂ b₁ → (a₁ :* con (+ 0) :+ :- (a₂ :* b₁)) := (:- (b₁ :* a₂))) refl a₁ a₂ b₁)
    ba2 : b₁ * a₂ ≤ 0#
    ba2 = ≤0 (≤-trans c (≤-reflexive e))
    a2≤0 : a₂ ≤ 0#
    a2≤0 = neg-cancel (Q.<⇒≤ pb) (<⇒nz pb) ba2

Before-trans : ∀ {a b c : V} → P.Upper a → P.Upper b → P.Upper c → Before a b → Before b c → Before a c
Before-trans {a} {b} {c} Ua Ub Uc ab bc with Ub
... | inj₁ pb₂ = pos-cancel (Q.<⇒≤ pb₂) (<⇒nz pb₂)
      (subst (0# ≤_) (trans (sym (plucker₂ a b c)) (*-comm (crossV a c) (proj₂ b))) (add⁺ (nn* ab (0≤upper₂ Uc)) (nn* bc (0≤upper₂ Ua))))
... | inj₂ (z , pb₁) with a2zero Ua pb₁ z ab | Ua
...   | a₂0 | inj₁ pa₂ = ⊥-elim (<⇒nz pa₂ a₂0)
...   | a₂0 | inj₂ (_ , pa₁) = subst (0# ≤_) (sym (trans (cong (λ t → proj₁ a * proj₂ c + - (t * proj₁ c)) a₂0) (e (proj₁ a) (proj₂ c) (proj₁ c)))) (nn* (Q.<⇒≤ pa₁) (0≤upper₂ Uc))
  where
  e : ∀ x y w → x * y + - (0# * w) ≡ x * y
  e x y w = trans (cong (λ t → x * y + - t) (*-zeroˡ w)) (trans (cong (λ t → x * y + t) Q.-0≡0) (+-identityʳ _))

Before-total : ∀ p q → Before p q ⊎ Before q p
Before-total p q with ≤-total 0# (crossV p q)
... | inj₁ h = inj₁ h
... | inj₂ h = inj₂ (subst (0# ≤_) (sym (cross-flip p q)) (neg-nonneg h))

ins : V → List V → List V
ins x [] = x ∷ []
ins x (y ∷ ys) with 0# ≤? crossV x y
... | yes _ = x ∷ y ∷ ys
... | no _ = y ∷ ins x ys

isort : List V → List V
isort [] = []
isort (x ∷ xs) = ins x (isort xs)

ins-∈⁺ : ∀ {z} x ys → z ∈ (x ∷ ys) → z ∈ ins x ys
ins-∈⁺ x [] m = m
ins-∈⁺ x (y ∷ ys) m with 0# ≤? crossV x y
... | yes _ = m
... | no _ with m
...   | here e = there (ins-∈⁺ x ys (here e))
...   | there (here e) = here e
...   | there (there m′) = there (ins-∈⁺ x ys (there m′))

ins-∈⁻ : ∀ {z} x ys → z ∈ ins x ys → z ∈ (x ∷ ys)
ins-∈⁻ x [] m = m
ins-∈⁻ x (y ∷ ys) m with 0# ≤? crossV x y
... | yes _ = m
... | no _ with m
...   | here e = there (here e)
...   | there m′ with ins-∈⁻ x ys m′
...     | here e = here e
...     | there m″ = there (there m″)

ins-sorted : ∀ {x ys} → P.Upper x → All P.Upper ys → AllPairs Before ys → AllPairs Before (ins x ys)
ins-sorted {x} {[]} Ux _ _ = [] ∷ []
ins-sorted {x} {y ∷ ys} Ux (Uy ∷ Uys) (py ∷ sorted) with 0# ≤? crossV x y
... | yes r = (r ∷ All.map (λ { (Uz , byz) → Before-trans Ux Uy Uz r byz }) (All.zip (Uys , py))) ∷ (py ∷ sorted)
... | no ¬r = All.tabulate (λ {z} m → ok z (ins-∈⁻ x ys m)) ∷ ins-sorted Ux Uys sorted
  where
  yx : Before y x
  yx with Before-total x y
  ... | inj₁ r = ⊥-elim (¬r r)
  ... | inj₂ r = r
  ok : ∀ z → z ∈ (x ∷ ys) → Before y z
  ok z (here refl) = yx
  ok z (there m) = All.lookup py m

isort-sorted : ∀ xs → All P.Upper xs → AllPairs Before (isort xs)
isort-sorted [] _ = []
isort-sorted (x ∷ xs) (Ux ∷ Uxs) = ins-sorted Ux (isort-upper xs Uxs) (isort-sorted xs Uxs)
  where
  isort-upper : ∀ ys → All P.Upper ys → All P.Upper (isort ys)
  isort-upper [] _ = []
  isort-upper (y ∷ ys) (Uy ∷ Uys) = All.tabulate (λ {z} m → go z (ins-∈⁻ y (isort ys) m))
    where
    go : ∀ z → z ∈ (y ∷ isort ys) → P.Upper z
    go z (here refl) = Uy
    go z (there m) = All.lookup (isort-upper ys Uys) m

isort-∈⁺ : ∀ {z} xs → z ∈ xs → z ∈ isort xs
isort-∈⁺ (x ∷ xs) (here e) = ins-∈⁺ x (isort xs) (here e)
isort-∈⁺ (x ∷ xs) (there m) = ins-∈⁺ x (isort xs) (there (isort-∈⁺ xs m))

isort-∈⁻ : ∀ {z} xs → z ∈ isort xs → z ∈ xs
isort-∈⁻ (x ∷ xs) m with ins-∈⁻ x (isort xs) m
... | here e = here e
... | there m′ = there (isort-∈⁻ xs m′)
