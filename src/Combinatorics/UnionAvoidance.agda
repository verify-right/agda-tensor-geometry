{-# OPTIONS --safe --without-K #-}
-- Union bound for avoiding finitely many sparse sets.
--
-- Problem. A list `as` of candidates and k Boolean "bad" predicates, each satisfied by at most m elements of `as`.
-- If `as` has more than k·m elements, some element satisfies none of the predicates.
-- Proof: the number of elements satisfying `p ∨ q` is at most the sum of the two counts, and a list in which every
-- element is bad has count equal to its length. This is the counting step of a hitting-set argument; it needs no
-- algebra. Specializing the predicates to "lies in the j-th proper subspace" gives
-- `Arithmetic.MomentCurveHitting`.
module Combinatorics.UnionAvoidance where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _≤_; _<_; z≤n; s≤s)
import Data.Nat.Properties
open import Data.Nat.Properties using (≤-refl; ≤-trans; +-mono-≤; +-monoʳ-≤; m≤n⇒m≤1+n; ≤-reflexive; n≤1+n)
open import Data.Bool.Base using (Bool; true; false; _∨_; if_then_else_)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; sym; trans)

open import Level using (Level)

variable
  ℓa : Level
  A : Set ℓa

-- Number of elements satisfying `p`.
count : (A → Bool) → List A → ℕ
count p [] = 0
count p (a ∷ as) with p a
... | true  = suc (count p as)
... | false = count p as

count-≤-length : ∀ (p : A → Bool) as → count p as ≤ length as
count-≤-length p [] = z≤n
count-≤-length p (a ∷ as) with p a
... | true  = s≤s (count-≤-length p as)
... | false = m≤n⇒m≤1+n (count-≤-length p as)

-- Union bound: count (p ∨ q) ≤ count p + count q.
count-∨ : ∀ (p q : A → Bool) as → count (λ a → p a ∨ q a) as ≤ count p as + count q as
count-∨ p q [] = z≤n
count-∨ p q (a ∷ as) with p a | q a | count-∨ p q as
... | true  | true  | ih = s≤s (≤-trans ih (+-monoʳ-≤ (count p as) (n≤1+n _)))
... | true  | false | ih = s≤s ih
... | false | true  | ih = ≤-trans (s≤s ih) (≤-reflexive (sym (Data.Nat.Properties.+-suc (count p as) (count q as))))
... | false | false | ih = ih

-- A list with count < length has an element failing the predicate.
avoid-one : ∀ (p : A → Bool) as → count p as < length as → Σ A (λ a → a ∈ as × p a ≡ false)
avoid-one p [] ()
avoid-one p (a ∷ as) lt with p a in e
... | false = a , here refl , e
... | true with avoid-one p as (Data.Nat.Properties.≤-pred lt)
...   | x , x∈ , px = x , there x∈ , px

-- Bad set of k predicates.
bad : ∀ {k} → (Fin k → A → Bool) → A → Bool
bad {k = zero} ps a = false
bad {k = suc k} ps a = ps zero a ∨ bad (λ j → ps (suc j)) a

count-bad : ∀ {k} (ps : Fin k → A → Bool) m as → (∀ j → count (ps j) as ≤ m) → count (bad ps) as ≤ k * m
count-bad {k = zero} ps m as h = count-zero as
  where
  count-zero : ∀ as → count (λ _ → false) as ≤ 0
  count-zero [] = z≤n
  count-zero (a ∷ as) = count-zero as
count-bad {k = suc k} ps m as h = ≤-trans (count-∨ (ps zero) (bad (λ j → ps (suc j))) as)
  (+-mono-≤ (h zero) (count-bad (λ j → ps (suc j)) m as (λ j → h (suc j))))

-- More than k·m candidates, each predicate satisfied by at most m of them: some candidate satisfies none.
avoid : ∀ {k} (ps : Fin k → A → Bool) m as → (∀ j → count (ps j) as ≤ m) → k * m < length as →
        Σ A (λ a → a ∈ as × (∀ j → ps j a ≡ false))
avoid ps m as h big with avoid-one (bad ps) as (≤-trans (s≤s (count-bad ps m as h)) big)
... | a , a∈ , ok = a , a∈ , all-false ps ok
  where
  all-false : ∀ {k} (ps : Fin k → A → Bool) {a} → bad ps a ≡ false → ∀ j → ps j a ≡ false
  all-false {k = suc k} ps {a} e zero with ps zero a | e
  ... | false | _ = refl
  all-false {k = suc k} ps {a} e (suc j) with ps zero a | e
  ... | false | e′ = all-false (λ i → ps (suc i)) e′ j
