{-# OPTIONS --safe --without-K #-}
-- Divisibility matchings between diagonal profiles, and the necessity direction of domination.
--
-- `a ⇝ bs` assigns each exponent aᵢ of the target to a distinct source exponent b ≤ aᵢ
-- (π^b divides π^aᵢ); unused sources are discarded. This is the combinatorial content of
-- "diag(π^a) is obtained from diag(π^bs) by deleting rows and scaling one leg".
-- A matching forces cumulative domination: every aᵢ < k uses a distinct source b ≤ aᵢ < k
-- (`⇝-cum`), and r copies of b contribute r·C_b(k) (`cum-rep`).
module Arithmetic.Matching where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _≤_; z≤n; s≤s)
open import Data.Nat.Properties using (≤-refl; ≤-trans; ≤-reflexive; +-mono-≤; +-assoc; +-comm)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.Bool.Base using (if_then_else_)
open import Relation.Nullary.Decidable using (does)
open import Data.Nat.Properties using (_<?_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Arithmetic.Profile using (ind; cum; cum-++)
open import Data.Nat.Properties using (≤-reflexive)
open import Arithmetic.Domination using (_⊴[_]_)

data _⇝_ : List ℕ → List ℕ → Set where
  done : ∀ {bs} → [] ⇝ bs
  use  : ∀ {a as b bs₁ bs₂} → b ≤ a → as ⇝ (bs₁ ++ bs₂) → (a ∷ as) ⇝ (bs₁ ++ b ∷ bs₂)

ind≤1 : ∀ a k → ind a k ≤ 1
ind≤1 a zero = z≤n
ind≤1 zero (suc k) = ≤-refl
ind≤1 (suc a) (suc k) = ind≤1 a k

-- A smaller exponent is counted whenever a larger one is.
ind-mono : ∀ {b a} k → b ≤ a → ind a k ≤ ind b k
ind-mono zero z≤n = z≤n
ind-mono {a = a} (suc k) z≤n = ind≤1 a (suc k)
ind-mono zero (s≤s le) = z≤n
ind-mono (suc k) (s≤s le) = ind-mono k le

private
  shuffle : ∀ x y z → x + (y + z) ≡ y + (x + z)
  shuffle = solve 3 (λ x y z → x :+ (y :+ z) := y :+ (x :+ z)) refl
    where open import Data.Nat.Solver using (module +-*-Solver)
          open +-*-Solver

⇝-cum : ∀ {as bs} → as ⇝ bs → ∀ k → cum as k ≤ cum bs k
⇝-cum done k = z≤n
⇝-cum (use {a} {as} {b} {bs₁} {bs₂} le m) k =
  ≤-trans (+-mono-≤ (ind-mono k le) (⇝-cum m k))
    (≤-trans (≤-reflexive (cong (ind b k +_) (cum-++ bs₁ bs₂ k)))
      (≤-reflexive (trans (shuffle (ind b k) (cum bs₁ k) (cum bs₂ k)) (sym (cum-++ bs₁ (b ∷ bs₂) k)))))

-- r copies of a profile.
rep : ℕ → List ℕ → List ℕ
rep zero b = []
rep (suc r) b = b ++ rep r b

cum-rep : ∀ r b k → cum (rep r b) k ≡ r * cum b k
cum-rep zero b k = refl
cum-rep (suc r) b k = trans (cum-++ b (rep r b) k) (cong (cum b k +_) (cum-rep r b k))

-- Necessity: a matching into r copies of b forces cumulative domination.
⇝-⊴ : ∀ {a b r} → a ⇝ rep r b → a ⊴[ r ] b
⇝-⊴ {r = r} m k = ≤-trans (⇝-cum m k) (≤-reflexive (cum-rep r _ k))
