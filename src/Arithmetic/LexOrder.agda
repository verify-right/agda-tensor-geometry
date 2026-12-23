{-# OPTIONS --safe --without-K #-}
-- Lexicographic order on rational points, height first, and insertion sort
-- without repetitions.
--
-- a <ˡ b  iff  a₂ < b₂, or a₂ = b₂ and a₁ < b₁.
-- Hence a <ˡ b iff `Upper (b − a)` (Arithmetic.ProjectionChain): the edge from a
-- to a larger point has angle in [0, π).
--
-- Theorem `sort-sorted`. `sort L` lists the members of L, each once, in
-- strictly increasing order: AllPairs _<ˡ_ (sort L), and x ∈ sort L iff x ∈ L.
module Arithmetic.LexOrder where

open import Arithmetic.ConvexSplit using (Point)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List; []; _∷_; foldr)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All as All
open import Data.List.Relation.Unary.AllPairs using (AllPairs; []; _∷_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂; ∃)
open import Data.Rational.Base using (ℚ; _<_)
import Data.Rational.Properties as Q
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong₂; subst)

infix 4 _<ˡ_

_<ˡ_ : Point → Point → Set
(a₁ , a₂) <ˡ (b₁ , b₂) = a₂ < b₂ ⊎ (a₂ ≡ b₂ × a₁ < b₁)

<ˡ-trans : ∀ {a b c} → a <ˡ b → b <ˡ c → a <ˡ c
<ˡ-trans (inj₁ h) (inj₁ k) = inj₁ (Q.<-trans h k)
<ˡ-trans (inj₁ h) (inj₂ (refl , _)) = inj₁ h
<ˡ-trans (inj₂ (refl , _)) (inj₁ k) = inj₁ k
<ˡ-trans (inj₂ (refl , h)) (inj₂ (refl , k)) = inj₂ (refl , Q.<-trans h k)

<ˡ-irrefl : ∀ {a} → a <ˡ a → ⊥
<ˡ-irrefl (inj₁ h) = Q.<-irrefl refl h
<ˡ-irrefl (inj₂ (_ , h)) = Q.<-irrefl refl h

<ˡ-cmp : ∀ a b → a <ˡ b ⊎ (a ≡ b ⊎ b <ˡ a)
<ˡ-cmp (a₁ , a₂) (b₁ , b₂) with Q.<-cmp a₂ b₂
... | tri< h _ _ = inj₁ (inj₁ h)
... | tri> _ _ h = inj₂ (inj₂ (inj₁ h))
... | tri≈ _ refl _ with Q.<-cmp a₁ b₁
...   | tri< h _ _ = inj₁ (inj₂ (refl , h))
...   | tri≈ _ refl _ = inj₂ (inj₁ refl)
...   | tri> _ _ h = inj₂ (inj₂ (inj₂ (refl , h)))

------------------------------------------------------------------------
-- Insertion sort without repetitions

insert : Point → List Point → List Point
insert x [] = x ∷ []
insert x (y ∷ ys) with <ˡ-cmp x y
... | inj₁ _ = x ∷ y ∷ ys
... | inj₂ (inj₁ _) = y ∷ ys
... | inj₂ (inj₂ _) = y ∷ insert x ys

sort : List Point → List Point
sort = foldr insert []

insert-∈ : ∀ x ys {z} → z ∈ insert x ys → z ≡ x ⊎ z ∈ ys
insert-∈ x [] (here e) = inj₁ e
insert-∈ x (y ∷ ys) m with <ˡ-cmp x y
insert-∈ x (y ∷ ys) (here e) | inj₁ _ = inj₁ e
insert-∈ x (y ∷ ys) (there m) | inj₁ _ = inj₂ m
insert-∈ x (y ∷ ys) m | inj₂ (inj₁ _) = inj₂ m
insert-∈ x (y ∷ ys) (here e) | inj₂ (inj₂ _) = inj₂ (here e)
insert-∈ x (y ∷ ys) (there m) | inj₂ (inj₂ _) with insert-∈ x ys m
... | inj₁ e = inj₁ e
... | inj₂ m′ = inj₂ (there m′)

∈-insert : ∀ x ys {z} → z ≡ x ⊎ z ∈ ys → z ∈ insert x ys
∈-insert x [] (inj₁ e) = here e
∈-insert x [] (inj₂ ())
∈-insert x (y ∷ ys) h with <ˡ-cmp x y
∈-insert x (y ∷ ys) (inj₁ e) | inj₁ _ = here e
∈-insert x (y ∷ ys) (inj₂ m) | inj₁ _ = there m
∈-insert x (y ∷ ys) (inj₁ e) | inj₂ (inj₁ q) = here (trans e q)
∈-insert x (y ∷ ys) (inj₂ m) | inj₂ (inj₁ _) = m
∈-insert x (y ∷ ys) (inj₁ e) | inj₂ (inj₂ _) = there (∈-insert x ys (inj₁ e))
∈-insert x (y ∷ ys) (inj₂ (here e)) | inj₂ (inj₂ _) = here e
∈-insert x (y ∷ ys) (inj₂ (there m)) | inj₂ (inj₂ _) = there (∈-insert x ys (inj₂ m))

insert-all : ∀ {a} x ys → a <ˡ x → All (a <ˡ_) ys → All (a <ˡ_) (insert x ys)
insert-all x [] ax [] = ax ∷ []
insert-all x (y ∷ ys) ax (ay ∷ as) with <ˡ-cmp x y
... | inj₁ _ = ax ∷ ay ∷ as
... | inj₂ (inj₁ _) = ay ∷ as
... | inj₂ (inj₂ _) = ay ∷ insert-all x ys ax as

insert-sorted : ∀ x ys → AllPairs _<ˡ_ ys → AllPairs _<ˡ_ (insert x ys)
insert-sorted x [] [] = [] ∷ []
insert-sorted x (y ∷ ys) (h ∷ hs) with <ˡ-cmp x y
... | inj₁ xy = (xy ∷ All.map (<ˡ-trans xy) h) ∷ h ∷ hs
... | inj₂ (inj₁ _) = h ∷ hs
... | inj₂ (inj₂ yx) = insert-all x ys yx h ∷ insert-sorted x ys hs

sort-sorted : ∀ L → AllPairs _<ˡ_ (sort L)
sort-sorted [] = []
sort-sorted (x ∷ L) = insert-sorted x (sort L) (sort-sorted L)

sort-∈ : ∀ L {z} → z ∈ sort L → z ∈ L
sort-∈ [] ()
sort-∈ (x ∷ L) m with insert-∈ x (sort L) m
... | inj₁ e = here e
... | inj₂ m′ = there (sort-∈ L m′)

∈-sort : ∀ L {z} → z ∈ L → z ∈ sort L
∈-sort (x ∷ L) (here e) = ∈-insert x (sort L) (inj₁ e)
∈-sort (x ∷ L) (there m) = ∈-insert x (sort L) (inj₂ (∈-sort L m))

-- A nonempty list has a nonempty sort.
sort-nonempty : ∀ x L → ∃ λ y → ∃ λ ys → sort (x ∷ L) ≡ y ∷ ys
sort-nonempty x L with sort L in eq
... | [] = x , [] , refl
... | y ∷ ys with <ˡ-cmp x y
...   | inj₁ _ = x , y ∷ ys , refl
...   | inj₂ (inj₁ _) = y , ys , refl
...   | inj₂ (inj₂ _) = y , insert x ys , refl
