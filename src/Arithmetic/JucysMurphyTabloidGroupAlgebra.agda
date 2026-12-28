{-# OPTIONS --safe --without-K #-}

-- The Jucys-Murphy element of the group algebra acts on tabloids as Σ_{i < m} (i m).
--
-- A formal sum y = Σ c_k g_k of maps ℕ → ℕ (`Arithmetic.PermGroupAlgebra`) acts on functions of
-- tabloids by (y ▷ f)(r) = Σ c_k f (r ∘ cl g_k), where cl restricts a map to Fin n
-- (`Arithmetic.FinPermExtension`).  Results:
--   * `▷-≃`: equal elements of the group algebra act equally;
--   * `cl-transposition`: cl (i m) is the transposition (i m) of Fin n;
--   * `jucysMurphy-groupAlgebra`: jmE m ▷ f is the vector X_m f of `Arithmetic.JucysMurphyTabloid`.
-- `Arithmetic.PermWordAction` defines the same action on words.
--
-- Reference: A. Okounkov, A. Vershik, A new approach to representation theory of symmetric
-- groups, Selecta Math. 2 (1996), 581-605, §2.

open import Data.Nat.Base using (ℕ)

module Arithmetic.JucysMurphyTabloidGroupAlgebra (n ℓ : ℕ) where

import Algebra.Properties.CommutativeMonoid.Sum as Sum
open import Data.Fin.Base using (Fin; toℕ; fromℕ<)
import Data.Fin.Base as Fin
import Data.Fin.Permutation.Components as PC
import Data.Fin.Properties as FinP
open import Data.Integer.Base as ℤ using (ℤ; +_)
import Data.Integer.Properties as ZP
open import Data.Nat.Base using (_≤_; _<_)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Function.Base using (_∘_)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; cong₂)
open import Relation.Nullary using (Dec; yes; no)

open import Arithmetic.DecidableCount using (when; when-yes; when-no; sum-zero; sum-only-one)
open import Arithmetic.FinPermExtension using (cl; cl-cong; clAux; clAux-lt)
open import Arithmetic.JucysMurphyGroupAlgebra using (jmE; sumP; eval-mapOne)
open import Arithmetic.JucysMurphyRecursion using (tr; jm; jm₀)
open import Arithmetic.JucysMurphyTabloid using (jucysMurphy; jucysMurphy-coordinate)
open import Arithmetic.PermGroupAlgebra using (Perm; Elt; eval; _≃_)
open import Arithmetic.TabloidDominance using (Tabloid)
open import Arithmetic.TabloidDominanceGeneral using (module Swap)
import Arithmetic.TabloidModule as TM
open import Arithmetic.RangeSumReindex using (tr-spec)

private
  module Z = Sum ZP.+-0-commutativeMonoid

infixr 7 _▷_
_▷_ : Elt Perm → TM.Vector n ℓ → Tabloid ℓ n → ℤ
(y ▷ f) r = eval (λ g → proj₁ f (r ∘ cl g)) y

▷-≃ : ∀ {y y′} → y ≃ y′ → ∀ f r → (y ▷ f) r ≡ (y′ ▷ f) r
▷-≃ e f r = e (λ g → proj₁ f (r ∘ cl g)) (λ g≈g′ → proj₂ f (λ x → cong r (cl-cong g≈g′ x)))

------------------------------------------------------------------------
-- Restriction of a transposition

private
  -- a map with value toℕ y at toℕ x restricts to x ↦ y
  cl-value : ∀ (g : Perm) x y → g (toℕ x) ≡ toℕ y → cl {n} g x ≡ y
  cl-value g x y e = trans (cong (λ z → clAux z x) e)
    (trans (clAux-lt (FinP.toℕ<n y) x) (FinP.fromℕ<-toℕ y (FinP.toℕ<n y)))

cl-transposition : ∀ (i m x : Fin n) → cl (tr (toℕ i) (toℕ m)) x ≡ PC.transpose i m x
cl-transposition i m x = cl-value (tr (toℕ i) (toℕ m)) x (PC.transpose i m x)
  (go (tr-spec (toℕ i) (toℕ m) (toℕ x)))
  where
  go : _ → tr (toℕ i) (toℕ m) (toℕ x) ≡ toℕ (PC.transpose i m x)
  go (inj₁ (x≡i , e)) = trans e (cong toℕ (sym
    (trans (cong (PC.transpose i m) (FinP.toℕ-injective x≡i)) (PC.transpose[i,j,i]≡j i m))))
  go (inj₂ (inj₁ ((_ , x≡m) , e))) = trans e (cong toℕ (sym
    (trans (cong (PC.transpose i m) (FinP.toℕ-injective x≡m)) (PC.transpose[i,j,j]≡i i m))))
  go (inj₂ (inj₂ ((x≢i , x≢m) , e))) = trans e (cong toℕ (sym
    (Swap.T-other {n} {n} i m (x≢i ∘ cong toℕ) (x≢m ∘ cong toℕ))))

------------------------------------------------------------------------
-- The sum over i < m

private
  module _ (φ : Perm → ℤ) (m : ℕ) (F : Fin n → ℤ) (agree : ∀ i → φ (tr (toℕ i) m) ≡ F i) where

    below : ℕ → Fin n → ℤ
    below j i = when (toℕ i ℕP.<? j) (F i)

    sum-list : ∀ j → j ≤ n → sumP φ (jm₀ j m) ≡ Z.sum (below j)
    sum-list ℕ.zero    _   = sym (sum-zero (below 0) (λ i → when-no (toℕ i ℕP.<? 0) ℕP.n≮0 (F i)))
    sum-list (ℕ.suc j) j<n = trans (cong₂ ℤ._+_ top (sum-list j (ℕP.<⇒≤ j<n)))
      (trans (sym (Z.∑-distrib-+ single (below j)))
        (Z.sum-cong-≗ (λ i → sym (split i (toℕ i ℕP.<? ℕ.suc j) (i FinP.≟ k) (toℕ i ℕP.<? j)))))
      where
      k : Fin n
      k = fromℕ< j<n
      k-value : toℕ k ≡ j
      k-value = FinP.toℕ-fromℕ< j<n
      single : Fin n → ℤ
      single i = when (i FinP.≟ k) (F i)
      top : φ (tr j m) ≡ Z.sum single
      top = trans (trans (cong (λ z → φ (tr z m)) (sym k-value)) (agree k))
        (sym (trans (sum-only-one single k (λ i ne → when-no (i FinP.≟ k) ne (F i))) (when-yes (k FinP.≟ k) refl (F k))))
      split : ∀ i (a : Dec (toℕ i < ℕ.suc j)) (b : Dec (i ≡ k)) (c : Dec (toℕ i < j)) →
        when a (F i) ≡ when b (F i) ℤ.+ when c (F i)
      split i a (yes i≡k) c = trans (when-yes a (ℕP.≤-reflexive (cong ℕ.suc i≡j)) (F i))
        (sym (trans (cong (λ z → F i ℤ.+ z) (when-no c (ℕP.<-irrefl i≡j) (F i))) (ZP.+-identityʳ (F i))))
        where
        i≡j : toℕ i ≡ j
        i≡j = trans (cong toℕ i≡k) k-value
      split i a (no i≢k) (yes l) = trans (when-yes a (ℕP.m≤n⇒m≤1+n l) (F i)) (sym (ZP.+-identityˡ (F i)))
      split i a (no i≢k) (no ¬l) = when-no a (λ l → ¬l (ℕP.≤∧≢⇒< (ℕP.≤-pred l)
        (λ e → i≢k (FinP.toℕ-injective (trans e (sym k-value)))))) (F i)

-- X_m acts through the group algebra
jucysMurphy-groupAlgebra : ∀ (m : Fin n) f r →
  proj₁ (jucysMurphy (TM.tabloidModule n ℓ) m f) r ≡ (jmE (toℕ m) ▷ f) r
jucysMurphy-groupAlgebra m f r = trans (jucysMurphy-coordinate m f r) (sym
  (trans (eval-mapOne φ (jm (toℕ m)))
    (sum-list φ (toℕ m) (λ i → proj₁ f (r ∘ PC.transpose i m))
      (λ i → proj₂ f (λ x → cong r (cl-transposition i m x)))
      (toℕ m) (ℕP.<⇒≤ (FinP.toℕ<n m)))))
  where
  φ : Perm → ℤ
  φ g = proj₁ f (r ∘ cl g)
