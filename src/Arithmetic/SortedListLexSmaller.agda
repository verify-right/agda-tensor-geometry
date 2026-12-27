{-# OPTIONS --safe --without-K #-}

-- Replacing an element of a multiset by a smaller one makes the descending sorted list
-- lexicographically smaller.
--
-- `sort` is insertion sort into descending order.  For a list C and y < x,
--   sort (y ∷ C) <L sort (x ∷ C)           (`replace-smaller`).
-- The proof is a recursion on the sorted list: `ins y S <L ins x S` whenever S is descending
-- (`ins-smaller`).  This is the column-level step of the Garnir argument: the bottom-up
-- reading of a column-standard column, with an entry replaced by a smaller one, decreases in
-- the reading order of Arithmetic.ColumnReadOrder.  Several replacements compose, since
-- `_<L_` is transitive (`<L-trans`).

module Arithmetic.SortedListLexSmaller where

open import Data.List.Base using (List; []; _∷_; foldr)
open import Data.Nat.Base using (ℕ; _≤_; _<_; _⊔_)
open import Data.Nat.Properties using (≤-trans; <-trans; ≤-refl; <⇒≤; m≤m⊔n; m≤n⊔m; ⊔-lub; _≤?_; ≰⇒>; m≤n⇒m<n∨m≡n)
open import Data.Product.Base using (_×_; _,_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Unit.Base using (⊤; tt)
open import Data.Empty using (⊥)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong)
open import Relation.Nullary.Decidable using (Dec; yes; no)
open import Relation.Nullary.Negation.Core using (¬_; contradiction)

------------------------------------------------------------------------
-- Lexicographic order on lists of numbers

data _<L_ : List ℕ → List ℕ → Set where
  here  : ∀ {x y xs ys} → x < y → (x ∷ xs) <L (y ∷ ys)
  there : ∀ {x xs ys} → xs <L ys → (x ∷ xs) <L (x ∷ ys)

<L-trans : ∀ {a b c} → a <L b → b <L c → a <L c
<L-trans (here p) (here q) = here (<-trans p q)
<L-trans (here p) (there _) = here p
<L-trans (there _) (here q) = here q
<L-trans (there p) (there q) = there (<L-trans p q)

------------------------------------------------------------------------
-- Insertion sort, descending

ins : ℕ → List ℕ → List ℕ
insAux : (v s : ℕ) → List ℕ → Dec (s ≤ v) → List ℕ

ins v [] = v ∷ []
ins v (s ∷ S) = insAux v s S (s ≤? v)

insAux v s S (yes _) = v ∷ s ∷ S
insAux v s S (no _)  = s ∷ ins v S

sort : List ℕ → List ℕ
sort = foldr ins []

-- S is descending and bounded above by b
DescFrom : ℕ → List ℕ → Set
DescFrom b [] = ⊤
DescFrom b (s ∷ S) = s ≤ b × DescFrom s S

mono : ∀ {b b' S} → b ≤ b' → DescFrom b S → DescFrom b' S
mono {S = []} _ _ = tt
mono {S = s ∷ S} b≤b' (s≤b , d) = ≤-trans s≤b b≤b' , d

bound : List ℕ → ℕ
bound [] = 0
bound (v ∷ C) = bound C ⊔ v

ins-desc : ∀ {b S} v → DescFrom b S → DescFrom (b ⊔ v) (ins v S)
insAux-desc : ∀ {b} v s S → s ≤ b → DescFrom s S → (d : Dec (s ≤ v)) → DescFrom (b ⊔ v) (insAux v s S d)

ins-desc {S = []} v _ = m≤n⊔m _ v , tt
ins-desc {S = s ∷ S} v (s≤b , d) = insAux-desc v s S s≤b d (s ≤? v)

insAux-desc v s S s≤b d (yes s≤v) = m≤n⊔m _ v , s≤v , d
insAux-desc {b} v s S s≤b d (no ¬s≤v) =
  ≤-trans s≤b (m≤m⊔n b v) , mono (⊔-lub ≤-refl v≤s) (ins-desc v d)
  where v≤s : v ≤ s
        v≤s = <⇒≤ (≰⇒> ¬s≤v)

sort-desc : ∀ C → DescFrom (bound C) (sort C)
sort-desc [] = tt
sort-desc (v ∷ C) = ins-desc v (sort-desc C)

-- inserting y < b in front of a descending list below b gives a list below b ∷ S
below-head : ∀ {b S} y → DescFrom b S → y < b → ins y S <L (b ∷ S)
below-head-aux : ∀ {b} y s S → s ≤ b → DescFrom s S → y < b → (d : Dec (s ≤ y)) → insAux y s S d <L (b ∷ s ∷ S)

below-head {S = []} y _ y<b = here y<b
below-head {S = s ∷ S} y (s≤b , d) y<b = below-head-aux y s S s≤b d y<b (s ≤? y)

below-head-aux y s S s≤b d y<b (yes _) = here y<b
below-head-aux {b} y s S s≤b d y<b (no ¬s≤y) with m≤n⇒m<n∨m≡n s≤b
... | inj₁ s<b = here s<b
... | inj₂ refl = there (below-head y d (≰⇒> ¬s≤y))

-- the main lemma
ins-smaller : ∀ {b S x} y → DescFrom b S → y < x → ins y S <L ins x S
ins-smaller-aux : ∀ {x} y s S → DescFrom s S → y < x → (dy : Dec (s ≤ y)) (dx : Dec (s ≤ x)) →
  insAux y s S dy <L insAux x s S dx

ins-smaller {S = []} y _ y<x = here y<x
ins-smaller {S = s ∷ S} y (_ , d) y<x = ins-smaller-aux y s S d y<x (s ≤? y) (s ≤? _)

ins-smaller-aux y s S d y<x (yes _) (yes _) = here y<x
ins-smaller-aux y s S d y<x (yes s≤y) (no ¬s≤x) = contradiction (≤-trans s≤y (<⇒≤ y<x)) ¬s≤x
ins-smaller-aux {x} y s S d y<x (no ¬s≤y) (yes s≤x) with m≤n⇒m<n∨m≡n s≤x
... | inj₁ s<x = here s<x
... | inj₂ refl = there (below-head y d (≰⇒> ¬s≤y))
ins-smaller-aux y s S d y<x (no _) (no _) = there (ins-smaller y d y<x)

-- Replacing x by a smaller y in a multiset makes its descending list lexicographically smaller.
replace-smaller : ∀ C {x y} → y < x → sort (y ∷ C) <L sort (x ∷ C)
replace-smaller C y<x = ins-smaller _ (sort-desc C) y<x

------------------------------------------------------------------------
-- Sorting depends only on the multiset: insertions into a descending list commute.

ins-yes : ∀ {s v S} → s ≤ v → ins v (s ∷ S) ≡ v ∷ s ∷ S
ins-yes {s} {v} {S} s≤v with s ≤? v
... | yes _ = refl
... | no ¬p = contradiction s≤v ¬p

ins-no : ∀ {s v S} → ¬ s ≤ v → ins v (s ∷ S) ≡ s ∷ ins v S
ins-no {s} {v} {S} ¬s≤v with s ≤? v
... | yes p = contradiction p ¬s≤v
... | no _ = refl

open import Data.Nat.Properties using (≤-total; ≤-antisym)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (sym; trans)

total-contra : ∀ {x y : ℕ} → ¬ x ≤ y → ¬ y ≤ x → ⊥
total-contra {x} {y} nxy nyx with ≤-total x y
... | inj₁ p = nxy p
... | inj₂ p = nyx p

-- the two orders of inserting a pair of elements into a sorted list agree
ins-comm : ∀ {b S} x y → DescFrom b S → ins x (ins y S) ≡ ins y (ins x S)
ins-comm {S = []} x y _ = both (y ≤? x) (x ≤? y)
  where
    both : Dec (y ≤ x) → Dec (x ≤ y) → ins x (ins y []) ≡ ins y (ins x [])
    both (yes y≤x) (yes x≤y) rewrite ins-yes {S = []} y≤x | ins-yes {S = []} x≤y | ≤-antisym y≤x x≤y = refl
    both (yes y≤x) (no ¬x≤y) rewrite ins-yes {S = []} y≤x | ins-no {S = []} ¬x≤y = refl
    both (no ¬y≤x) (yes x≤y) rewrite ins-no {S = []} ¬y≤x | ins-yes {S = []} x≤y = refl
    both (no ¬y≤x) (no ¬x≤y) = contradiction (total-contra ¬x≤y ¬y≤x) (λ x → x)
ins-comm {S = s ∷ S} x y (_ , d) = go (s ≤? x) (s ≤? y)
  where
    go : Dec (s ≤ x) → Dec (s ≤ y) → ins x (ins y (s ∷ S)) ≡ ins y (ins x (s ∷ S))
    go (yes s≤x) (yes s≤y) rewrite ins-yes {S = S} s≤x | ins-yes {S = S} s≤y = both (y ≤? x) (x ≤? y)
      where
        both : Dec (y ≤ x) → Dec (x ≤ y) → ins x (y ∷ s ∷ S) ≡ ins y (x ∷ s ∷ S)
        both (yes y≤x) (yes x≤y) rewrite ≤-antisym y≤x x≤y = refl
        both (yes y≤x) (no ¬x≤y) rewrite ins-yes {S = s ∷ S} y≤x | ins-no {S = s ∷ S} ¬x≤y
          | ins-yes {S = S} s≤y = refl
        both (no ¬y≤x) (yes x≤y) rewrite ins-no {S = s ∷ S} ¬y≤x | ins-yes {S = s ∷ S} x≤y
          | ins-yes {S = S} s≤x = refl
        both (no ¬y≤x) (no ¬x≤y) = contradiction (total-contra ¬x≤y ¬y≤x) (λ x → x)
    go (yes s≤x) (no ¬s≤y) rewrite ins-yes {S = S} s≤x | ins-no {S = S} ¬s≤y
      | ins-yes {S = ins y S} s≤x
      | ins-no {S = s ∷ S} (λ x≤y → ¬s≤y (≤-trans s≤x x≤y)) | ins-no {S = S} ¬s≤y = refl
    go (no ¬s≤x) (yes s≤y) rewrite ins-yes {S = S} s≤y | ins-no {S = S} ¬s≤x
      | ins-yes {S = ins x S} s≤y
      | ins-no {S = s ∷ S} (λ y≤x → ¬s≤x (≤-trans s≤y y≤x)) | ins-no {S = S} ¬s≤x = refl
    go (no ¬s≤x) (no ¬s≤y) rewrite ins-no {S = S} ¬s≤y | ins-no {S = S} ¬s≤x
      | ins-no {S = ins y S} ¬s≤x | ins-no {S = ins x S} ¬s≤y = cong (s ∷_) (ins-comm x y d)

open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_; prep; swap)
  renaming (refl to ↭-refl; trans to ↭-trans)

-- sort identifies permutations
sort-↭ : ∀ {xs ys : List ℕ} → xs ↭ ys → sort xs ≡ sort ys
sort-↭ ↭-refl = refl
sort-↭ (prep x p) = cong (ins x) (sort-↭ p)
sort-↭ {x ∷ y ∷ xs} {y ∷ x ∷ ys} (swap x y p) =
  trans (cong (λ z → ins x (ins y z)) (sort-↭ p)) (ins-comm x y (sort-desc ys))
sort-↭ (↭-trans p q) = trans (sort-↭ p) (sort-↭ q)

-- A multiset with one element x replaced by a smaller y has a lexicographically smaller sorted list.
replace-smaller-↭ : ∀ {xs ys C x y} → xs ↭ x ∷ C → ys ↭ y ∷ C → y < x → sort ys <L sort xs
replace-smaller-↭ {C = C} px py y<x
  rewrite sort-↭ px | sort-↭ py = replace-smaller C y<x
