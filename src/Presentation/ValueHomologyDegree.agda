{-# OPTIONS --safe --without-K #-}
-- The class map and the representatives of `ValueHomology` preserve degree.
--
-- A value family is homogeneous of total size k if z(A, B) = 0 unless |A| + |B| = k. Its class is supported in degree −k for
-- the product grading δN₁ ⊗ δN₂ of the homology (`cls-degree`), and the representative of a vector supported in degree −k
-- is homogeneous of total size k (`rep-degree`).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Presentation.ValueHomologyDegree {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  {m m′ r s n p : ℕ} (Rs : Fin m → Fin r → Fin n → Fin q) (Ss : Fin m′ → Fin s → Fin p → Fin q) where

open import Data.Fin.Properties using (_≟_)
open import Data.Fin.Base using (quotient; remainder; combine)
import Data.Nat.Base as N
open import Data.Integer.Base using (ℤ; +_; -_; _+_)
import Data.Integer.Properties as ℤP
open import Data.Product.Base using (proj₁)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂)
open import Algebra.Bundles using (CommutativeRing)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Field)
open import Finite.SubsetBlocks using (locate; inject; locate-inject)
open import Presentation.FlatCoefficients isField inverse nontrivial Rs Ss
open import Presentation.FlatKunnethData isField inverse nontrivial Rs Ss
open import Presentation.GradedKunnethBridge isField inverse nontrivial Rs Ss using (vecOf)
open import Presentation.GradedKunnethDegrees isField inverse nontrivial Rs Ss using (δN₁; δN₂; product-graded)
open import Presentation.ValueHomology isField inverse nontrivial Rs Ss
open import Presentation.ProductSubsets Field using (size)
open import Presentation.DeletionMatrix Field using (Subset)
open import Presentation.ProductArrangementChains isField inverse nontrivial Rs Ss using (stackU)
import Presentation.TensorIntersection isField inverse nontrivial as TI
open import Presentation.ProductChainDifferential isField inverse nontrivial Rs Ss using (Coef)
open import Algebra.SpecialContraction using (_⟨$⟩_; module SpecialContraction)
open import Data.Fin.Properties using (remQuot-combine)
open import Data.Product.Base using (proj₂)
open import Algebra.Graded Field using (Supp; module GradedContraction)
open import Algebra.ProductGrading Field using (_⊗δ_)
open CommutativeRing Field using (0#)

δV : _
δV = δA ⊗δ δB

δH : _
δH = δN₁ ⊗δ δN₂

HomogF : ℕ → Fam → Set
HomogF k z = ∀ A B → size A N.+ size B ≢ k → ∀ i j → z A B i j ≡ 0#

-- −(|A| + |B|) = −|A| + −|B|.
neg-sum : ∀ u v → - (+ (u N.+ v)) ≡ (- (+ u)) + (- (+ v))
neg-sum u v = ℤP.neg-distrib-+ (+ u) (+ v)

coef : Fam → ∀ A B → Coef A B
coef z A B = TI.coefficients (stackU Rs A) (stackU Ss B) (z A B)

cls-degree : ∀ k (z : Fam) → HomogF k z → Supp δH (- (+ k)) (cls z)
cls-degree k z hz = GradedContraction.π-hom product-graded (- (+ k)) (vecOf (flatten (coef z))) supp
  where
  supp : Supp δV (- (+ k)) (vecOf (flatten (coef z)))
  supp y ne = coefficients-zero A B (z A B) (hz A B (λ e → ne (trans (sym (neg-sum (size A) (size B))) (cong (λ t → - (+ t)) e)))) _ _
    where
    A = proj₁ (locate νA (quotient b y))
    B = proj₁ (locate μB (remainder {a} b y))

deg-at : ∀ {A B} κ l → δV (combine (inject νA A κ) (inject μB B l)) ≡ (- (+ size A)) + (- (+ size B))
deg-at {A} {B} κ l = cong₂ _+_
  (trans (cong (λ w → δA (proj₁ w)) (remQuot-combine {a} {b} (inject νA A κ) (inject μB B l))) (cong (λ w → - (+ size (proj₁ w))) (locate-inject νA A κ)))
  (trans (cong (λ w → δB (proj₂ w)) (remQuot-combine {a} {b} (inject νA A κ) (inject μB B l))) (cong (λ w → - (+ size (proj₁ w))) (locate-inject μB B l)))

rep-degree : ∀ k v → Supp δH (- (+ k)) v → HomogF k (rep v)
rep-degree k v sv A B ne i j = embed-zero A B _ (λ κ l → trans (sym (vec-at (cfam (SC.ι ⟨$⟩ v)) A B κ l))
  (trans (vec-cfam (SC.ι ⟨$⟩ v) _) (GradedContraction.ι-hom product-graded (- (+ k)) v sv _ (deg-ne κ l)))) i j
  where
  deg-ne : ∀ κ l → δV (combine (inject νA A κ) (inject μB B l)) ≢ - (+ k)
  deg-ne κ l e = ne (ℤP.+-injective (ℤP.neg-injective (trans (neg-sum (size A) (size B)) (trans (sym (deg-at κ l)) e))))
