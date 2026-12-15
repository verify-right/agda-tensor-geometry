{-# OPTIONS --safe --without-K #-}
-- Hall's criterion for arbitrary (unsorted) target profiles.
--
-- A matching `as ⇝′ S` is a matching in which the matched target may sit anywhere in the target
-- list. For any list `as` with `C_as ≤ C_S` there is a matching: remove a minimal target and a
-- source below it (as in `Arithmetic.Hall`), without sorting. Together with `⇝′-cum` this makes
-- domination C_a ≤ r·C_b equivalent to the existence of a divisibility matching.
module Arithmetic.HallGeneral where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _≤_; _<_; z≤n; s≤s)
open import Data.Nat.Properties using (≤-refl; ≤-trans; ≤-reflexive; +-mono-≤; ≤-pred; ≮⇒≥; ≤-total; n≤1+n)
open import Data.List.Base using (List; []; _∷_; _++_; length)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Nullary.Decidable using (yes; no)
open import Data.Nat.Properties using (_<?_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)
open import Data.Nat.Base using (s≤s)
open import Arithmetic.Profile using (ind; cum; cum-++)
open import Arithmetic.Matching using (rep; cum-rep)
open import Arithmetic.Domination using (_⊴[_]_)
open import Arithmetic.Hall hiding (hall; ⊴-⇝)

data _⇝′_ : List ℕ → List ℕ → Set where
  done′ : ∀ {S} → [] ⇝′ S
  use′  : ∀ {as₁ as₂ a b S₁ S₂} → b ≤ a → (as₁ ++ as₂) ⇝′ (S₁ ++ S₂) → (as₁ ++ a ∷ as₂) ⇝′ (S₁ ++ b ∷ S₂)

-- A minimal target can be split off.
min-split : ∀ as → as ≡ [] ⊎ Σ (List ℕ) λ as₁ → Σ ℕ λ a₀ → Σ (List ℕ) λ as₂ → as ≡ as₁ ++ a₀ ∷ as₂ × All≤ a₀ (as₁ ++ as₂)
min-split [] = inj₁ refl
min-split (x ∷ xs) with min-split xs
... | inj₁ refl = inj₂ ([] , x , [] , refl , [])
... | inj₂ (bs₁ , m , bs₂ , refl , low) with ≤-total x m
...   | inj₁ x≤m = inj₂ ([] , x , bs₁ ++ m ∷ bs₂ , refl , (x≤m-all x≤m low))
  where
  x≤m-all : ∀ {x m bs₁ bs₂} → x ≤ m → All≤ m (bs₁ ++ bs₂) → All≤ x (bs₁ ++ m ∷ bs₂)
  x≤m-all {bs₁ = []} {bs₂} le low = le ∷ weaken le low
  x≤m-all {bs₁ = y ∷ bs₁} {bs₂} le (p ∷ low) = ≤-trans le p ∷ x≤m-all le low
...   | inj₂ m≤x = inj₂ (x ∷ bs₁ , m , bs₂ , refl , (m≤x ∷ low))

-- Counting is insensitive to where the matched target sits.
cum-split : ∀ as₁ a as₂ k → cum (as₁ ++ a ∷ as₂) k ≡ ind a k + cum (as₁ ++ as₂) k
cum-split as₁ a as₂ k = trans (cum-++ as₁ (a ∷ as₂) k)
  (trans (shuffle (cum as₁ k) (ind a k) (cum as₂ k)) (cong (ind a k +_) (sym (cum-++ as₁ as₂ k))))
  where
  open import Data.Nat.Solver using (module +-*-Solver)
  open +-*-Solver
  shuffle : ∀ x y z → x + (y + z) ≡ y + (x + z)
  shuffle = solve 3 (λ x y z → x :+ (y :+ z) := y :+ (x :+ z)) refl

-- Necessity.
⇝′-cum : ∀ {as S} → as ⇝′ S → ∀ k → cum as k ≤ cum S k
⇝′-cum done′ k = z≤n
⇝′-cum (use′ {as₁} {as₂} {a} {b} {S₁} {S₂} le m) k =
  ≤-trans (≤-reflexive (cum-split as₁ a as₂ k))
    (≤-trans (+-mono-≤ (ind-mono k le) (⇝′-cum m k)) (≤-reflexive (sym (cum-split S₁ b S₂ k))))
  where open import Arithmetic.Matching using (ind-mono)

len-split : ∀ (as₁ : List ℕ) (a : ℕ) (as₂ : List ℕ) → length (as₁ ++ a ∷ as₂) ≡ suc (length (as₁ ++ as₂))
len-split [] a as₂ = refl
len-split (x ∷ as₁) a as₂ = cong suc (len-split as₁ a as₂)

-- Sufficiency, by induction on the number of targets.
hall′ : ∀ n as S → length as ≤ n → (∀ k → cum as k ≤ cum S k) → as ⇝′ S
hall′ n as S len dom with min-split as
... | inj₁ refl = done′
hall′ (suc n) .(as₁ ++ a₀ ∷ as₂) S len dom | inj₂ (as₁ , a₀ , as₂ , refl , low)
  with find S (suc a₀) pos
  where pos : 1 ≤ cum S (suc a₀)
        pos = ≤-trans (≤-trans (s≤s z≤n) (≤-reflexive (cong (_+ cum (as₁ ++ as₂) (suc a₀)) (sym (ind-yes a₀ (suc a₀) ≤-refl)))))
                (≤-trans (≤-reflexive (sym (cum-split as₁ a₀ as₂ (suc a₀)))) (dom (suc a₀)))
... | S₁ , b , S₂ , refl , lt = use′ (≤-pred lt) (hall′ n (as₁ ++ as₂) (S₁ ++ S₂) len′ dom′)
  where
  len′ : length (as₁ ++ as₂) ≤ n
  len′ = ≤-pred (≤-trans (≤-reflexive (sym (len-split as₁ a₀ as₂))) len)
  dom′ : ∀ k → cum (as₁ ++ as₂) k ≤ cum (S₁ ++ S₂) k
  dom′ k with a₀ <? k
  ... | no ¬p = ≤-trans (≤-reflexive (all-zero (weaken (≮⇒≥ ¬p) low))) z≤n
  ... | yes p = ≤-pred (≤-trans (≤-reflexive (cong (_+ cum (as₁ ++ as₂) k) (sym (ind-yes a₀ k p))))
                  (≤-trans (≤-reflexive (sym (cum-split as₁ a₀ as₂ k)))
                    (≤-trans (dom k) (≤-reflexive (removed S₁ b S₂ k (≤-trans (s≤s (≤-pred lt)) p))))))
hall′ zero .(as₁ ++ a₀ ∷ as₂) S len dom | inj₂ (as₁ , a₀ , as₂ , refl , low) = ⊥-elim (no-fuel as₁ a₀ as₂ len)
  where
  no-fuel : ∀ as₁ a as₂ → length (as₁ ++ a ∷ as₂) ≤ 0 → ⊥
  no-fuel [] a as₂ ()
  no-fuel (x ∷ as₁) a as₂ ()

⊴-⇝′ : ∀ {a b r} → a ⊴[ r ] b → a ⇝′ rep r b
⊴-⇝′ {a} {b} {r} dom = hall′ (length a) a (rep r b) ≤-refl (λ k → ≤-trans (dom k) (≤-reflexive (sym (cum-rep r b k))))
