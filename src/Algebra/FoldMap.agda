{-# OPTIONS --safe --without-K #-}
-- Laws of functions on lists that satisfy the computation rules of foldMap.
--
-- Let M be a monoid and g : A → M. A function h : List A → M with
--     h [] = ε   and   h (x ∷ xs) = g x ∙ h xs                                            (`IsFoldMap`)
-- is equal to `foldMap g` of the standard library (`unique`), because lists are the free monoid: g extends to exactly
-- one monoid homomorphism. The laws below therefore hold for every such h, however it is defined. A module that
-- defines its own sum, product, maximum or union over a list gets them from the two rules, usually `refl` twice.
--
--   ++-homo      h (xs ++ ys) = h xs ∙ h ys              associativity and a left identity suffice (`++-homoˡ`)
--   map-fusion   h (map f xs) = k xs                     if k is the foldMap of g ∘ f
--   hom          φ (h xs) = k xs                         if φ is a homomorphism and k is the foldMap of φ ∘ g
--   closed       P (h xs)                                if P holds at ε and at all g x and is preserved by ∙
--   ↭-invariant  h xs = h ys for a permutation           if M is commutative
--   ∙-homo       the foldMap of x ↦ g x ∙ k x is h ∙ h′  if M is commutative
--
-- `Algebra.BoundedSum` is the counterpart for sums over i < n.
module Algebra.FoldMap where

open import Algebra.Bundles using (Monoid; CommutativeMonoid; Semigroup)
open import Algebra.Morphism.Structures using (IsMonoidHomomorphism)
import Algebra.Properties.CommutativeSemigroup as CommutativeSemigroup
open import Data.List.Base using (List; []; _∷_; _++_; map; concat)
open import Data.List.Effectful.Foldable using (foldMap)
open import Data.List.Relation.Binary.Permutation.Propositional as Perm using (_↭_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Function.Base using (_∘_)
open import Level using (Level; _⊔_)

private variable
  a b c ℓ d ℓ′ r : Level
  A : Set a
  B : Set b

-- The computation rules.
record IsFoldMap (M : Monoid c ℓ) {A : Set a} (g : A → Monoid.Carrier M) (h : List A → Monoid.Carrier M) :
    Set (a ⊔ c ⊔ ℓ) where
  constructor rules
  open Monoid M
  field
    at-[] : h [] ≈ ε
    at-∷  : ∀ x xs → h (x ∷ xs) ≈ g x ∙ h xs

-- Related elements have related images. All laws that do not split a list are instances.
related : (M : Monoid c ℓ) (N : Monoid d ℓ′) → let module M = Monoid M ; module N = Monoid N in
  ∀ {g : A → M.Carrier} {k : A → N.Carrier} {h h′} → IsFoldMap M g h → IsFoldMap N k h′ → (R : M.Carrier → N.Carrier → Set r) →
  (∀ {a a′ b b′} → a M.≈ a′ → b N.≈ b′ → R a′ b′ → R a b) →
  R M.ε N.ε → (∀ {a a′ b b′} → R a b → R a′ b′ → R (a M.∙ a′) (b N.∙ b′)) →
  ∀ {xs} → All (λ x → R (g x) (k x)) xs → R (h xs) (h′ xs)
related M N f f′ R resp Rε R∙ []       = resp (IsFoldMap.at-[] f) (IsFoldMap.at-[] f′) Rε
related M N f f′ R resp Rε R∙ (p ∷ ps) = resp (IsFoldMap.at-∷ f _ _) (IsFoldMap.at-∷ f′ _ _)
  (R∙ p (related M N f f′ R resp Rε R∙ ps))

-- A homomorphism maps a foldMap to the foldMap of the images.
hom : (M : Monoid c ℓ) (N : Monoid d ℓ′) → let module M = Monoid M ; module N = Monoid N in
  ∀ {g : A → M.Carrier} {h φ} → IsFoldMap M g h → IsMonoidHomomorphism M.rawMonoid N.rawMonoid φ → IsFoldMap N (φ ∘ g) (φ ∘ h)
hom M N f φ-hom = rules (N.trans (φ.⟦⟧-cong at-[]) φ.ε-homo) (λ x xs → N.trans (φ.⟦⟧-cong (at-∷ x xs)) (φ.homo _ _))
  where module N = Monoid N ; module φ = IsMonoidHomomorphism φ-hom ; open IsFoldMap f

-- The law for ++ needs only associativity and a left identity e; e need not be a right identity.
++-homoˡ : (S : Semigroup c ℓ) → let open Semigroup S in ∀ {e} → (∀ x → e ∙ x ≈ x) →
  ∀ {A : Set a} {g : A → Carrier} {h : List A → Carrier} → h [] ≈ e → (∀ x xs → h (x ∷ xs) ≈ g x ∙ h xs) → ∀ xs ys → h (xs ++ ys) ≈ h xs ∙ h ys
++-homoˡ S idˡ {h = h} at-[] at-∷ = go
  where
  open Semigroup S renaming (trans to _⟨≈⟩_)
  go : ∀ xs ys → h (xs ++ ys) ≈ h xs ∙ h ys
  go []       ys = sym (∙-congʳ at-[] ⟨≈⟩ idˡ _)
  go (x ∷ xs) ys = at-∷ x (xs ++ ys) ⟨≈⟩ (∙-congˡ (go xs ys) ⟨≈⟩ (sym (assoc _ _ _) ⟨≈⟩ sym (∙-congʳ (at-∷ x xs))))

module Laws (M : Monoid c ℓ) {A : Set a} {g : A → Monoid.Carrier M} {h} (f : IsFoldMap M g h) where
  open Monoid M renaming (trans to _⟨≈⟩_)
  open IsFoldMap f

  unique : ∀ {k} → IsFoldMap M g k → ∀ xs → h xs ≈ k xs
  unique f′ []       = at-[] ⟨≈⟩ sym (IsFoldMap.at-[] f′)
  unique f′ (x ∷ xs) = at-∷ x xs ⟨≈⟩ (∙-congˡ (unique f′ xs) ⟨≈⟩ sym (IsFoldMap.at-∷ f′ x xs))

  is-foldMap : ∀ xs → h xs ≈ foldMap rawMonoid g xs
  is-foldMap = unique (rules refl λ _ _ → refl)

  ++-homo : ∀ xs ys → h (xs ++ ys) ≈ h xs ∙ h ys
  ++-homo = ++-homoˡ semigroup identityˡ at-[] at-∷

  singleton : ∀ x → h (x ∷ []) ≈ g x
  singleton x = at-∷ x [] ⟨≈⟩ (∙-congˡ at-[] ⟨≈⟩ identityʳ _)

  -- h after `map u` and after `concat` are again of this form.
  map-fusion : ∀ {B : Set b} (u : B → A) → IsFoldMap M (g ∘ u) (h ∘ map u)
  map-fusion u = rules at-[] (λ x xs → at-∷ (u x) (map u xs))

  concat-fusion : IsFoldMap M h (h ∘ concat)
  concat-fusion = rules at-[] (λ xs xss → ++-homo xs (concat xss))

  closed : (P : Carrier → Set r) → (∀ {a a′} → a ≈ a′ → P a′ → P a) → P ε → (∀ {a a′} → P a → P a′ → P (a ∙ a′)) →
    ∀ {xs} → All (P ∘ g) xs → P (h xs)
  closed P resp Pε P∙ = related M M f f (λ a _ → P a) (λ e _ → resp e) Pε P∙

  cong : ∀ {k h′} → IsFoldMap M k h′ → ∀ {xs} → All (λ x → g x ≈ k x) xs → h xs ≈ h′ xs
  cong f′ = related M M f f′ _≈_ (λ e e′ q → e ⟨≈⟩ (q ⟨≈⟩ sym e′)) refl ∙-cong

module CommutativeLaws (M : CommutativeMonoid c ℓ) {A : Set a} {g : A → CommutativeMonoid.Carrier M} {h}
    (f : IsFoldMap (CommutativeMonoid.monoid M) g h) where
  open CommutativeMonoid M renaming (trans to _⟨≈⟩_)
  open CommutativeSemigroup commutativeSemigroup using (interchange; x∙yz≈y∙xz)
  open IsFoldMap f

  ↭-invariant : ∀ {xs ys} → xs ↭ ys → h xs ≈ h ys
  ↭-invariant Perm.refl = refl
  ↭-invariant (Perm.prep x p) = at-∷ x _ ⟨≈⟩ (∙-congˡ (↭-invariant p) ⟨≈⟩ sym (at-∷ x _))
  ↭-invariant (Perm.swap x y p) = two x y ⟨≈⟩ (∙-congˡ (∙-congˡ (↭-invariant p)) ⟨≈⟩ (x∙yz≈y∙xz _ _ _ ⟨≈⟩ sym (two y x)))
    where
    two : ∀ x y {zs} → h (x ∷ y ∷ zs) ≈ g x ∙ (g y ∙ h zs)
    two x y = at-∷ x _ ⟨≈⟩ ∙-congˡ (at-∷ y _)
  ↭-invariant (Perm.trans p q) = ↭-invariant p ⟨≈⟩ ↭-invariant q

  ∙-homo : ∀ {k h′} → IsFoldMap monoid k h′ → IsFoldMap monoid (λ x → g x ∙ k x) (λ xs → h xs ∙ h′ xs)
  ∙-homo f′ = rules (∙-cong at-[] (IsFoldMap.at-[] f′) ⟨≈⟩ identityˡ ε)
    (λ x xs → ∙-cong (at-∷ x xs) (IsFoldMap.at-∷ f′ x xs) ⟨≈⟩ interchange _ _ _ _)
