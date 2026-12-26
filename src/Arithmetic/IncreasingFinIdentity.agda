{-# OPTIONS --safe --without-K #-}
-- A map Fin d → Fin d that increases on every pair of consecutive elements is the identity.
--
-- Induction from below gives x ≤ f x (a successor of x is sent above f of its predecessor); induction from above
-- gives f x ≤ x.  This is the fact that the identity is the only order embedding of a finite chain into itself.
-- It ends the tableau path construction in `Arithmetic.StandardTableauPaths`: when no two consecutive labels
-- are in the wrong order, the two tableaux coincide.
module Arithmetic.IncreasingFinIdentity where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _∸_)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin; toℕ; fromℕ<; _<_)
open import Data.Fin.Properties using (toℕ<n; toℕ-fromℕ<; toℕ-injective)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)

module _ {d : ℕ} (f : Fin d → Fin d) (inc : ∀ x y → toℕ y ≡ suc (toℕ x) → f x < f y) where

  -- x ≤ f x
  lower : ∀ n (x : Fin d) → toℕ x ≡ n → n ℕ.≤ toℕ (f x)
  lower zero x e = ℕ.z≤n
  lower (suc n) x e = NP.≤-trans (ℕ.s≤s (lower n x′ (toℕ-fromℕ< lt))) (inc x′ x step)
    where
    lt : n ℕ.< d
    lt = NP.<-trans (NP.n<1+n n) (subst (ℕ._< d) e (toℕ<n x))
    x′ : Fin d
    x′ = fromℕ< lt
    step : toℕ x ≡ suc (toℕ x′)
    step = trans e (cong suc (sym (toℕ-fromℕ< lt)))

  -- f x ≤ x
  upper : ∀ j (x : Fin d) → d ≡ suc (toℕ x + j) → toℕ (f x) ℕ.≤ toℕ x
  upper zero x e = NP.≤-pred (subst (suc (toℕ (f x)) ℕ.≤_) (trans e (cong suc (NP.+-identityʳ (toℕ x)))) (toℕ<n (f x)))
  upper (suc j) x e = NP.≤-pred (NP.≤-trans (inc x x′ (toℕ-fromℕ< lt))
    (subst (toℕ (f x′) ℕ.≤_) (toℕ-fromℕ< lt) (upper j x′ e′)))
    where
    e₁ : d ≡ suc (suc (toℕ x + j))
    e₁ = trans e (cong suc (NP.+-suc (toℕ x) j))
    lt : suc (toℕ x) ℕ.< d
    lt = subst (suc (suc (toℕ x)) ℕ.≤_) (sym e₁) (ℕ.s≤s (ℕ.s≤s (NP.m≤m+n (toℕ x) j)))
    x′ : Fin d
    x′ = fromℕ< lt
    e′ : d ≡ suc (toℕ x′ + j)
    e′ = trans e₁ (cong (λ n → suc (n + j)) (sym (toℕ-fromℕ< lt)))

  increasing-identity : ∀ x → f x ≡ x
  increasing-identity x = toℕ-injective (NP.≤-antisym
    (upper (d ∸ suc (toℕ x)) x (sym (NP.m+[n∸m]≡n (toℕ<n x))))
    (lower (toℕ x) x refl))
