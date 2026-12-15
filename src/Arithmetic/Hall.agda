{-# OPTIONS --safe --without-K #-}
-- Sufficiency of cumulative domination: a sorted target profile dominated by a source profile
-- admits a divisibility matching (`Arithmetic.Matching`).
--
-- Greedy proof (Hall's condition for nested neighbourhoods {b | b ≤ aᵢ}): the smallest target a₀
-- has C_a(a₀+1) ≥ 1, so some source b < a₀+1 exists; match a₀ with it and remove both. The
-- domination inequality survives: for k > a₀ both counts drop by one; for k ≤ a₀ every
-- remaining target is ≥ a₀ ≥ k, so its count is 0.
module Arithmetic.Hall where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _≤_; _<_; z≤n; s≤s)
open import Data.Nat.Properties using (≤-refl; ≤-trans; ≤-reflexive; +-cancelˡ-≡; +-mono-≤; ≤-pred; <⇒≤; ≮⇒≥; <⇒≱; +-cancelˡ-≤; n≤1+n; <-≤-connex; ≤-<-connex)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.Product.Base using (Σ; _×_; _,_; ∃)
open import Data.Empty using (⊥-elim)
open import Data.Bool.Base using (if_then_else_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Nullary.Decidable using (Dec; yes; no; does)
open import Relation.Nullary.Negation using (¬_)
open import Data.Nat.Properties using (_<?_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Arithmetic.Profile using (ind; cum; cum-++)
open import Arithmetic.Matching using (_⇝_; done; use; rep; cum-rep)
open import Arithmetic.Domination using (_⊴[_]_)

ind-yes : ∀ a k → a < k → ind a k ≡ 1
ind-yes a k p = go (a <? k)
  where go : (d : Dec (a < k)) → (if does d then 1 else 0) ≡ 1
        go (yes _) = refl
        go (no ¬p) = ⊥-elim (¬p p)

ind-no : ∀ a k → ¬ (a < k) → ind a k ≡ 0
ind-no a k q = go (a <? k)
  where go : (d : Dec (a < k)) → (if does d then 1 else 0) ≡ 0
        go (yes p) = ⊥-elim (q p)
        go (no _) = refl

-- A source below k can be extracted.
find : ∀ S k → 1 ≤ cum S k → Σ (List ℕ) λ S₁ → Σ ℕ λ b → Σ (List ℕ) λ S₂ → S ≡ S₁ ++ b ∷ S₂ × b < k
find [] k ()
find (y ∷ S) k pos with y <? k
... | yes p = [] , y , S , refl , p
... | no ¬p with find S k (subst (1 ≤_) (cong (_+ cum S k) (ind-no y k ¬p)) pos)
...   | S₁ , b , S₂ , eq , lt = y ∷ S₁ , b , S₂ , cong (y ∷_) eq , lt

data All≤ (a : ℕ) : List ℕ → Set where
  []  : All≤ a []
  _∷_ : ∀ {x xs} → a ≤ x → All≤ a xs → All≤ a (x ∷ xs)

data Sorted : List ℕ → Set where
  []  : Sorted []
  _∷_ : ∀ {a as} → All≤ a as → Sorted as → Sorted (a ∷ as)

-- Targets that are all ≥ k contribute nothing below k.
all-zero : ∀ {k as} → All≤ k as → cum as k ≡ 0
all-zero [] = refl
all-zero {k} (_∷_ {x} le r) = trans (cong (_+ _) (ind-no x k (λ lt → <⇒≱ lt le))) (all-zero r)

weaken : ∀ {k a as} → k ≤ a → All≤ a as → All≤ k as
weaken le [] = []
weaken le (p ∷ r) = ≤-trans le p ∷ weaken le r

+-suc′ : ∀ x y → x + suc y ≡ suc (x + y)
+-suc′ zero y = refl
+-suc′ (suc x) y = cong suc (+-suc′ x y)

-- Removing a source b < k lowers the count by one.
removed : ∀ S₁ b S₂ k → b < k → cum (S₁ ++ b ∷ S₂) k ≡ suc (cum (S₁ ++ S₂) k)
removed S₁ b S₂ k bk = trans (cum-++ S₁ (b ∷ S₂) k)
  (trans (cong (λ t → cum S₁ k + (t + cum S₂ k)) (ind-yes b k bk))
    (trans (+-suc′ (cum S₁ k) (cum S₂ k)) (cong suc (sym (cum-++ S₁ S₂ k)))))

hall : ∀ {as} → Sorted as → ∀ S → (∀ k → cum as k ≤ cum S k) → as ⇝ S
hall [] S dom = done
hall {a₀ ∷ as} (low ∷ srt) S dom with find S (suc a₀) pos
  where pos : 1 ≤ cum S (suc a₀)
        pos = ≤-trans (≤-trans (s≤s z≤n) (≤-reflexive (cong (_+ cum as (suc a₀)) (sym (ind-yes a₀ (suc a₀) ≤-refl))))) (dom (suc a₀))
... | S₁ , b , S₂ , refl , lt = use (≤-pred lt) (hall srt (S₁ ++ S₂) dom′)
  where
  dom′ : ∀ k → cum as k ≤ cum (S₁ ++ S₂) k
  dom′ k with a₀ <? k
  ... | no ¬p = ≤-trans (≤-reflexive (all-zero (weaken (≮⇒≥ ¬p) low))) z≤n
  ... | yes p = ≤-pred (≤-trans (≤-reflexive (cong (_+ cum as k) (sym (ind-yes a₀ k p))))
                  (≤-trans (dom k) (≤-reflexive (removed S₁ b S₂ k (≤-trans (s≤s (≤-pred lt)) p)))))

-- r copies of b dominate a sorted target with C_a ≤ r·C_b.
⊴-⇝ : ∀ {a b r} → Sorted a → a ⊴[ r ] b → a ⇝ rep r b
⊴-⇝ {r = r} srt dom = hall srt (rep r _) (λ k → ≤-trans (dom k) (≤-reflexive (sym (cum-rep r _ k))))
