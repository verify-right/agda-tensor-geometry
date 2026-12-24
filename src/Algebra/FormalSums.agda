{-# OPTIONS --safe --without-K #-}
-- Formal sums over a monoid.
--
-- A list of elements of a monoid (A, ∙, ε) is a formal sum. Addition is `_++_`. Multiplication combines every element of
-- the first list with every element of the second:
--
--     (a + b) ⊛ (c + d) = a∙c + a∙d + b∙c + b∙d
--
-- This is `cartesianProductWith _∙_` of the standard library. Up to the order of the summands, formal sums are a
-- semiring (`semiring`), commutative if ∙ is (`⊛-comm`). It is the monoid semiring ℕ[A], see N. Bourbaki, Algebra I,
-- III §2.6. Associativity, both units and right distributivity hold as equality of lists; only left distributivity and
-- commutativity reorder.
--
--   `Product`     laws of `cartesianProductWith f` for any f : A → B → C
--   `evaluate`    a sum over all pairs is the product of the sums: Σᵢⱼ gᵢ * kⱼ = (Σᵢ gᵢ) * (Σⱼ kⱼ) in any semiring
--   `subsets`     Π (ε + eᵢ) lists the combinations of all sublists of e; `subsets-++`, `subsets-↭`
module Algebra.FormalSums where

open import Algebra.Bundles using (Monoid; CommutativeMonoid; Semiring)
open import Algebra.FoldMap using (IsFoldMap; rules; module Laws; module CommutativeLaws)
open import Algebra.Structures using (IsMonoid)
open import Data.List.Base using (List; []; _∷_; _++_; map; length; cartesianProductWith)
open import Data.List.Properties
open import Data.List.Relation.Binary.Permutation.Propositional
  using (_↭_; prep; ↭-refl; ↭-sym; ↭-trans; ↭-reflexive)
open import Data.List.Relation.Binary.Permutation.Propositional.Properties
  using (++⁺; ++⁺ˡ; ++⁺ʳ; ++-comm; map⁺; ++-isCommutativeMonoid)
open import Data.Nat.Base using (_*_; _+_)
open import Data.Product.Base using (_,_)
open import Function.Base using (_∘_; flip)
open import Level using (Level)
open import Relation.Binary.PropositionalEquality as ≡ using (_≡_; cong; cong₂)

private variable
  a b c d e ℓ : Level
  A : Set a
  B : Set b
  C : Set c
  D : Set d
  E : Set e

------------------------------------------------------------------------
-- Products of lists

module Product where
  private prod = cartesianProductWith

  prod-cong : ∀ {f g : A → B → C} → (∀ x y → f x y ≡ g x y) → ∀ xs ys → prod f xs ys ≡ prod g xs ys
  prod-cong eq []       ys = ≡.refl
  prod-cong eq (x ∷ xs) ys = cong₂ _++_ (map-cong (eq x) ys) (prod-cong eq xs ys)

  -- naturality in the three types
  map-prod : ∀ (g : C → D) (f : A → B → C) xs ys → map g (prod f xs ys) ≡ prod (λ x y → g (f x y)) xs ys
  map-prod g f []       ys = ≡.refl
  map-prod g f (x ∷ xs) ys = ≡.trans (map-++ g (map (f x) ys) _) (cong₂ _++_ (≡.sym (map-∘ ys)) (map-prod g f xs ys))

  prod-mapˡ : ∀ (g : D → A) (f : A → B → C) xs ys → prod f (map g xs) ys ≡ prod (f ∘ g) xs ys
  prod-mapˡ g f []       ys = ≡.refl
  prod-mapˡ g f (x ∷ xs) ys = cong (map (f (g x)) ys ++_) (prod-mapˡ g f xs ys)

  prod-mapʳ : ∀ (g : D → B) (f : A → B → C) xs ys → prod f xs (map g ys) ≡ prod (λ x → f x ∘ g) xs ys
  prod-mapʳ g f []       ys = ≡.refl
  prod-mapʳ g f (x ∷ xs) ys = cong₂ _++_ (≡.sym (map-∘ ys)) (prod-mapʳ g f xs ys)

  length-prod : ∀ (f : A → B → C) xs ys → length (prod f xs ys) ≡ length xs * length ys
  length-prod f []       ys = ≡.refl
  length-prod f (x ∷ xs) ys = ≡.trans (length-++ (map (f x) ys)) (cong₂ _+_ (length-map (f x) ys) (length-prod f xs ys))

  prod-assoc : ∀ {f : A → B → C} {g : C → D → E} {h : B → D → C} {k : A → C → E} →
    (∀ x y z → g (f x y) z ≡ k x (h y z)) → ∀ xs ys zs → prod g (prod f xs ys) zs ≡ prod k xs (prod h ys zs)
  prod-assoc eq [] ys zs = ≡.refl
  prod-assoc {f = f} {g} {h} {k} eq (x ∷ xs) ys zs =
    ≡.trans (cartesianProductWith-distribʳ-++ g (map (f x) ys) (prod f xs ys) zs)
      (cong₂ _++_ (≡.trans (prod-mapˡ (f x) g ys zs) (≡.trans (prod-cong (eq x) ys zs) (≡.sym (map-prod (k x) h ys zs))))
                  (prod-assoc eq xs ys zs))

  private
    exchange : ∀ (xs ys zs : List A) → xs ++ ys ++ zs ↭ ys ++ xs ++ zs
    exchange xs ys zs = ↭-trans (↭-reflexive (≡.sym (++-assoc xs ys zs)))
      (↭-trans (++⁺ʳ zs (++-comm xs ys)) (↭-reflexive (++-assoc ys xs zs)))

  prod-∷ʳ : ∀ (f : A → B → C) xs y ys → prod f xs (y ∷ ys) ↭ map (flip f y) xs ++ prod f xs ys
  prod-∷ʳ f []       y ys = ↭-refl
  prod-∷ʳ f (x ∷ xs) y ys =
    prep _ (↭-trans (++⁺ˡ (map (f x) ys) (prod-∷ʳ f xs y ys)) (exchange (map (f x) ys) (map (flip f y) xs) _))

  prod-flip : ∀ (f : A → B → C) xs ys → prod f xs ys ↭ prod (flip f) ys xs
  prod-flip f xs []       = ↭-reflexive (cartesianProductWith-zeroʳ f xs)
  prod-flip f xs (y ∷ ys) = ↭-trans (prod-∷ʳ f xs y ys) (++⁺ˡ (map (flip f y) xs) (prod-flip f xs ys))

  prod-↭ʳ : ∀ (f : A → B → C) xs {ys ys′} → ys ↭ ys′ → prod f xs ys ↭ prod f xs ys′
  prod-↭ʳ f []       p = ↭-refl
  prod-↭ʳ f (x ∷ xs) p = ++⁺ (map⁺ (f x) p) (prod-↭ʳ f xs p)

  prod-↭ˡ : ∀ (f : A → B → C) {xs xs′} ys → xs ↭ xs′ → prod f xs ys ↭ prod f xs′ ys
  prod-↭ˡ f ys p = ↭-trans (prod-flip f _ ys) (↭-trans (prod-↭ʳ (flip f) ys p) (↭-sym (prod-flip f _ ys)))

open Product

------------------------------------------------------------------------
-- A sum over all pairs is the product of the sums.

module Evaluate (S : Semiring c ℓ) where
  open Semiring S renaming (_*_ to _·_; _+_ to _⊕_)

  evaluate : ∀ {f : A → B → C} {g k h} {Σg Σk Σh} →
    IsFoldMap +-monoid g Σg → IsFoldMap +-monoid k Σk → IsFoldMap +-monoid h Σh →
    (∀ x y → h (f x y) ≈ g x · k y) → ∀ xs ys → Σh (cartesianProductWith f xs ys) ≈ Σg xs · Σk ys
  evaluate {f = f} {g} {k} {h} {Σg} {Σk} {Σh} G K H eq = go
    where
    module G = IsFoldMap G ; module K = IsFoldMap K ; module H = IsFoldMap H
    row : ∀ x ys → Σh (map (f x) ys) ≈ g x · Σk ys
    row x []       = trans H.at-[] (sym (trans (*-congˡ K.at-[]) (zeroʳ _)))
    row x (y ∷ ys) = trans (H.at-∷ _ _) (trans (+-cong (eq x y) (row x ys))
      (trans (sym (distribˡ _ _ _)) (*-congˡ (sym (K.at-∷ y ys)))))
    go : ∀ xs ys → Σh (cartesianProductWith f xs ys) ≈ Σg xs · Σk ys
    go []       ys = trans H.at-[] (sym (trans (*-congʳ G.at-[]) (zeroˡ _)))
    go (x ∷ xs) ys = trans (Laws.++-homo +-monoid H (map (f x) ys) _) (trans (+-cong (row x ys) (go xs ys))
      (trans (sym (distribʳ _ _ _)) (*-congʳ (sym (G.at-∷ x xs)))))

------------------------------------------------------------------------
-- The semiring of formal sums

module FormalSums {A : Set a} {_∙_ : A → A → A} {ε : A} (M : IsMonoid _≡_ _∙_ ε) where
  open IsMonoid M using (assoc; identityˡ; identityʳ)

  infixl 7 _⊛_
  _⊛_ : List A → List A → List A
  _⊛_ = cartesianProductWith _∙_

  one : List A
  one = ε ∷ []

  ⊛-assoc : ∀ xs ys zs → (xs ⊛ ys) ⊛ zs ≡ xs ⊛ (ys ⊛ zs)
  ⊛-assoc = prod-assoc assoc

  ⊛-identityˡ : ∀ xs → one ⊛ xs ≡ xs
  ⊛-identityˡ xs = ≡.trans (++-identityʳ _) (≡.trans (map-cong identityˡ xs) (map-id xs))

  ⊛-identityʳ : ∀ xs → xs ⊛ one ≡ xs
  ⊛-identityʳ []       = ≡.refl
  ⊛-identityʳ (x ∷ xs) = cong₂ _∷_ (identityʳ x) (⊛-identityʳ xs)

  ⊛-distribˡ : ∀ xs ys zs → xs ⊛ (ys ++ zs) ↭ xs ⊛ ys ++ xs ⊛ zs
  ⊛-distribˡ xs ys zs = ↭-trans (prod-flip _∙_ xs (ys ++ zs))
    (↭-trans (↭-reflexive (cartesianProductWith-distribʳ-++ (flip _∙_) ys zs xs))
      (++⁺ (↭-sym (prod-flip _∙_ xs ys)) (↭-sym (prod-flip _∙_ xs zs))))

  ⊛-comm : (∀ x y → x ∙ y ≡ y ∙ x) → ∀ xs ys → xs ⊛ ys ↭ ys ⊛ xs
  ⊛-comm comm xs ys = ↭-trans (prod-flip _∙_ xs ys) (↭-reflexive (prod-cong (λ y x → comm x y) ys xs))

  ⊛-monoid : Monoid a a
  ⊛-monoid = record { _≈_ = _≡_ ; _∙_ = _⊛_ ; ε = one ; isMonoid = record
    { isSemigroup = record { isMagma = record { isEquivalence = ≡.isEquivalence ; ∙-cong = cong₂ _⊛_ } ; assoc = ⊛-assoc }
    ; identity = ⊛-identityˡ , ⊛-identityʳ } }

  semiring : Semiring a a
  semiring = record { _≈_ = _↭_ ; _+_ = _++_ ; _*_ = _⊛_ ; 0# = [] ; 1# = one ; isSemiring = record
    { isSemiringWithoutAnnihilatingZero = record
      { +-isCommutativeMonoid = ++-isCommutativeMonoid
      ; *-cong = λ {_} {xs′} {ys} p q → ↭-trans (prod-↭ˡ _∙_ ys p) (prod-↭ʳ _∙_ xs′ q)
      ; *-assoc = λ xs ys zs → ↭-reflexive (⊛-assoc xs ys zs)
      ; *-identity = ↭-reflexive ∘ ⊛-identityˡ , ↭-reflexive ∘ ⊛-identityʳ
      ; distrib = ⊛-distribˡ , λ xs ys zs → ↭-reflexive (cartesianProductWith-distribʳ-++ _∙_ ys zs xs) }
    ; zero = (λ _ → ↭-refl) , ↭-reflexive ∘ cartesianProductWith-zeroʳ _∙_ } }

  ----------------------------------------------------------------------
  -- Π (ε + eᵢ): one summand for each sublist of e

  subsets : List A → List A
  subsets []       = one
  subsets (x ∷ xs) = subsets xs ++ map (x ∙_) (subsets xs)

  subsets-product : IsFoldMap ⊛-monoid (λ x → ε ∷ x ∷ []) subsets
  subsets-product = rules ≡.refl λ x xs →
    ≡.sym (cong₂ _++_ (≡.trans (map-cong identityˡ (subsets xs)) (map-id (subsets xs))) (++-identityʳ (map (x ∙_) (subsets xs))))

  subsets-++ : ∀ xs ys → subsets (xs ++ ys) ≡ subsets xs ⊛ subsets ys
  subsets-++ = Laws.++-homo ⊛-monoid subsets-product

  length-subsets-++ : ∀ xs ys → length (subsets (xs ++ ys)) ≡ length (subsets xs) * length (subsets ys)
  length-subsets-++ xs ys = ≡.trans (cong length (subsets-++ xs ys)) (length-prod _∙_ (subsets xs) (subsets ys))

  -- Reordering e reorders the sums, if ∙ is commutative.
  subsets-↭ : (∀ x y → x ∙ y ≡ y ∙ x) → ∀ {xs ys} → xs ↭ ys → subsets xs ↭ subsets ys
  subsets-↭ comm = CommutativeLaws.↭-invariant products {g = λ x → ε ∷ x ∷ []}
    (rules (↭-reflexive (IsFoldMap.at-[] subsets-product)) λ x xs → ↭-reflexive (IsFoldMap.at-∷ subsets-product x xs))
    where
    products : CommutativeMonoid a a
    products = record { isCommutativeMonoid = record { isMonoid = Semiring.*-isMonoid semiring ; comm = ⊛-comm comm } }
