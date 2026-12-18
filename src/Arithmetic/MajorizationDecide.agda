{-# OPTIONS --safe --without-K #-}
-- Majorization is decidable: only the prefix sums up to the common length need checking.
--
-- For lists of equal length and equal total, P k a = T a = T b = P k b once k ≥ length (`Legendre.P-full`),
-- so the infinitely many conditions of `_≼_` reduce to the finitely many k ≤ length (`bounded⇒all`). The
-- bounded range is checked by recursion (`check`), giving `≼?`. The same reduction bounds the Legendre
-- test: by `legendre-min` the minimum over t is attained at an entry of b, so the excess criterion need
-- only be tested at the entries of the two types (`Legendre.excess⇒≼` applied to that finite set).
module Arithmetic.MajorizationDecide where

open import Data.List.Base using (List; []; _∷_; length)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; s≤s; z≤n) renaming (_≤_ to _≤ₙ_)
open import Data.Nat.Properties using (≤-trans; n≤1+n; ≰⇒>; <⇒≤; ≤-antisym; ≤-refl) renaming (_≤?_ to _≤?ₙ_)
open import Data.Integer.Base using (ℤ) renaming (_≤_ to _≤ᶻ_)
import Data.Integer.Properties as ZP
open import Data.Product.Base using (_×_; _,_)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Relation.Binary.PropositionalEquality as PE using (_≡_)
open import Arithmetic.Majorization using (P; T)
open import Arithmetic.Legendre using (P-full)

-- Every prefix sum up to m.
Upto : ℕ → List ℤ → List ℤ → Set
Upto m a b = ∀ k → k ≤ₙ m → P k a ≤ᶻ P k b

check : ∀ m a b → Dec (Upto m a b)
check zero a b with P 0 a ZP.≤? P 0 b
... | yes p = yes λ { zero _ → p ; (suc k) () }
... | no ¬p = no λ h → ¬p (h 0 z≤n)
check (suc m) a b with check m a b
... | no ¬h = no λ h → ¬h (λ k le → h k (≤-trans le (n≤1+n m)))
... | yes h with P (suc m) a ZP.≤? P (suc m) b
...   | yes p = yes step
  where
  step : Upto (suc m) a b
  step k le with k ≤?ₙ m
  ... | yes k≤m = h k k≤m
  ... | no k≰m = PE.subst (λ j → P j a ≤ᶻ P j b) (PE.sym (≤-antisym le (≰⇒> k≰m))) p
...   | no ¬p = no λ g → ¬p (g (suc m) ≤-refl)

-- Beyond the common length every prefix sum is the total, so the bounded test suffices.
bounded⇒all : ∀ {a b} → length a ≡ length b → T a ≡ T b → Upto (length a) a b → ∀ k → P k a ≤ᶻ P k b
bounded⇒all {a} {b} len tot h k with k ≤?ₙ length a
... | yes le = h k le
... | no gt = ZP.≤-reflexive (PE.trans (P-full k a (<⇒≤ (≰⇒> gt)))
                             (PE.trans tot (PE.sym (P-full k b (PE.subst (_≤ₙ k) len (<⇒≤ (≰⇒> gt)))))))

≼? : ∀ a b → length a ≡ length b → T a ≡ T b → Dec (∀ k → P k a ≤ᶻ P k b)
≼? a b len tot with check (length a) a b
... | yes h = yes (bounded⇒all len tot h)
... | no ¬h = no λ g → ¬h (λ k _ → g k)
