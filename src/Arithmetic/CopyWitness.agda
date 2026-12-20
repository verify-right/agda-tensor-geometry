{-# OPTIONS --safe --without-K #-}
-- Finite restrictions in Eto, The Integers We Thought We Knew, Lemma A.3.
-- https://hexagonmath.org/pdf/2612.04265v1#page=43
open import Data.Nat.Base using (ℕ; suc; zero; s≤s; _*_)
module Arithmetic.CopyWitness (n l s : ℕ) where

open import Arithmetic.CopyWeights n
open import Arithmetic.CopyBounds n
open import Arithmetic.CopyStages n l
import Arithmetic.RationalLevel as Grid
open import Data.Nat.Properties using (m≤m+n)
open import Data.Fin.Base using (fromℕ<)
open import Data.Fin.Properties using (toℕ-fromℕ<)
open import Data.List.Base using (replicate)
open import Data.Integer.Base using (ℤ; +_)
import Data.Integer.Properties as Z
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ)
import Data.Rational.Properties as Q
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (⊤; tt)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (yes; no; Dec)
open import Relation.Nullary.Product using (_×-dec_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; subst)
open import Algebra.Bundles using (CommutativeRing)
private
  S = CommutativeRing.commutativeSemiring Q.+-*-commutativeRing
open import Tensor.Finite S using (Tensor; Index)
open import Tensor.Restriction S using (Restricts; restricts-congʳ)
open import Tensor.Legwise using (module Ops)
open Ops S using (power)
open import Arithmetic.CrossingRoute S using (slices)
open import Arithmetic.CopyRestriction S using (⟨_⟩⊗_)
open import Arithmetic.LevelRestriction Q.+-*-commutativeRing using (level)

-- The first s legs carry only h. They receive no interpolation label in step one.
ss = replicate s q

private
  outside : ∀ m → ℤ → Index (replicate m q) → Set
  outside zero z tt = ⊤
  outside (suc m) z (i , y) = (letter i ≡ z) × outside m z y

  check : ∀ m z y → Dec (outside m z y)
  check zero z tt = yes tt
  check (suc m) z (i , y) = (letter i Z.≟ z) ×-dec check m z y

  same? : ∀ m f z x → Dec (Same m f z x)
  same? zero f z tt = yes tt
  same? (suc m) f z (i , x) = (f i Z.≟ z) ×-dec same? m f z x

  bit : ∀ {A : Set} → Dec A → ℚ
  bit (yes _) = 1ℚ
  bit (no _) = 0ℚ

  true-bit : ∀ {A : Set} (d : Dec A) → bit d ≢ 0ℚ → A
  true-bit (yes a) _ = a
  true-bit (no _) ne = ⊥-elim (ne refl)

  test = λ y a x → check s (h a) y ×-dec same? l h (h a) x

X : Index ss → Tensor (active l)
X y (g , a , x) = bit (test y a x)

private
  module A (y : Index ss) = Steps (X y)
    (λ g a x ne → proj₂ (true-bit (test y a x) ne))

-- The two output labels are shared respectively on J ∪ {z} and I.
Y : Index ss → Tensor (active l)
Y y (g , a , x) = bit (test y a x ×-dec ((letter g Z.≟ h a) ×-dec same? l v (v a) x))

private
  certify : ∀ {P R : Set} (d : Dec P) (r : Dec R) (t : ℚ) →
    (t ≢ 0ℚ → P × R) → (P → R → t ≡ bit d) → t ≡ bit (d ×-dec r)
  certify (yes p) (yes r) t f b = b p r
  certify (no np) r t f b with t Q.≟ 0ℚ
  ... | yes e = e
  ... | no ne = ⊥-elim (np (proj₁ (f ne)))
  certify (yes p) (no nr) t f b with t Q.≟ 0ℚ
  ... | yes e = e
  ... | no ne = ⊥-elim (nr (proj₂ (f ne)))

exact : ∀ y i → A.T₃ y i ≡ Y y i
exact y (g , a , x) = certify (test y a x) ((letter g Z.≟ h a) ×-dec same? l v (v a) x)
  (A.T₃ y (g , a , x))
  (λ ne → true-bit (test y a x) (proj₁ (A.forces y g a x ne)) , proj₂ (A.forces y g a x ne))
  (λ p r → A.agrees y g a x (proj₂ p) (proj₁ r) (proj₂ r))

-- Intermediate slices for applying price laws at each restriction.
first-slice second-slice : Index ss → Tensor (active l)
first-slice = A.T₁
second-slice = A.T₂

stage-one : Restricts (slices ss (λ y → ⟨ suc (width l) ⟩⊗ X y)) (slices ss first-slice)
stage-one = subst (λ u → Restricts (slices ss (λ y → ⟨ suc (width l) ⟩⊗ X y))
  (slices ss (λ y → level (first l) (+ u) (X y)))) (toℕ-fromℕ< lt)
  (Grid.select ss (suc (width l)) (first l) X A.bound₁ (fromℕ< lt))
  where lt = s≤s (m≤m+n (centre l) (centre l))

stage-two : ∀ k → Restricts (⟨ suc (k * cap) ⟩⊗ power (slices ss first-slice) k)
  (power (slices ss second-slice) k)
stage-two = Grid.zero-slices ss cap (second l) first-slice A.bound₂

open import Data.List.Base using ([]; _∷_)
open import Arithmetic.RestrictionPower S using (power-cong)

private
  slice-eq : ∀ {ds} us (B C : Index us → Tensor ds) →
    (∀ y i → B y i ≡ C y i) → ∀ i → slices us B i ≡ slices us C i
  slice-eq [] B C eq = eq tt
  slice-eq (_ ∷ us) B C eq (a , i) =
    slice-eq us (λ y → B (a , y)) (λ y → C (a , y)) (λ y → eq (a , y)) i

stage-three : ∀ k → Restricts (⟨ suc (k * (l * cap)) ⟩⊗ power (slices ss second-slice) k)
  (power (slices ss Y) k)
stage-three k = restricts-congʳ (power-cong (slice-eq ss A.T₃ Y exact) k)
  (Grid.zero-slices ss (l * cap) (third l) second-slice A.bound₃ k)
