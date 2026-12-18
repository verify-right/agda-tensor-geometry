{-# OPTIONS --safe --without-K #-}
-- Homology of the product value complex, explicitly.
--
-- Value families C(A, B) satisfying the product constraints form a complex under the differential of
-- `ProductChainDifferential.dC`. Its coefficient description (`chain-values`, `embed-differential`) is the flat complex of
-- `GradedKunnethBridge`, which contracts onto (R^{m₁·m₂}, 0). Transporting the contraction gives, for the value complex,
--   * representatives `rep` : R^{m₁m₂} → admissible cycles, the embedding of ι y,
--   * class map `cls` : admissible families → R^{m₁m₂}, π of the coefficients,
-- with cls (rep y) = y (`cls-rep`), every admissible cycle z equal to rep (cls z) plus a boundary (`witness`), and rep y a
-- boundary only if y = 0 (`rep-faithful`).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Presentation.ValueHomology {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  {m m′ r s n p : ℕ} (Rs : Fin m → Fin r → Fin n → Fin q) (Ss : Fin m′ → Fin s → Fin p → Fin q) where

open import Data.Fin.Properties using (_≟_; combine-remQuot)
open import Data.Fin.Base using (combine; remQuot)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (refl; cong; cong₂; trans; sym)
import Data.Nat.Base as N
open import LinearAlgebra.Elimination isField _≟_ inverse using (Field)
open import Presentation.FlatCoefficients isField inverse nontrivial Rs Ss
open import Presentation.GradedKunnethBridge isField inverse nontrivial Rs Ss
open import Presentation.ProductChainDifferential isField inverse nontrivial Rs Ss using (Coef; coefficient-differential; embed-differential; embedC)

-- The coefficient family of a flat vector.
cfam : (Fin (a N.* b) → Fin q) → ∀ A B → Coef A B
cfam x = unflatten (λ i j → x (combine i j))

-- The vector of a flat coefficient family is recovered pointwise.
vec-cfam : ∀ x y → vecOf (flatten (cfam x)) y ≡ x y
vec-cfam x y = trans (cong (λ t → flatten (cfam x) (proj₁ t) (proj₂ t)) refl)
  (trans (flatten-unflatten (λ i j → x (combine i j)) (proj₁ (remQuot {a} b y)) (proj₂ (remQuot {a} b y)))
    (cong x (combine-remQuot {a} b y)))

open import Algebra.Bundles using (CommutativeRing)
open import Algebra.SpecialContraction using (SpecialContraction; _⟨$⟩_; AddMap)
import Algebra.SpecialContraction as SCM
import Presentation.TensorIntersection isField inverse nontrivial as TI
open import Presentation.ProductArrangementChains isField inverse nontrivial Rs Ss using (stackU; chain-values; values-admissible)
open import LinearAlgebra.TensorKernel isField inverse nontrivial using (_≈_)
open import Presentation.DeletionMatrix Field using (Subset)
open CommutativeRing Field using (0#)
module SC = SpecialContraction product-contraction

-- Representatives and class map on value families.
rep : (Fin _ → Fin q) → ∀ (A : Subset m) (B : Subset m′) → _
rep y A B = TI.embed (stackU Rs A) (stackU Ss B) (cfam (SC.ι ⟨$⟩ y) A B)

cls : (∀ (A : Subset m) (B : Subset m′) → _) → _
cls C = SC.π ⟨$⟩ vecOf (flatten (λ A B → TI.coefficients (stackU Rs A) (stackU Ss B) (C A B)))

open import Finite.SubsetBlocks using (locate)

vec-cong : ∀ {c c′ : ∀ A B → Coef A B} → (∀ A B k l → c A B k l ≡ c′ A B k l) → ∀ y → vecOf (flatten c) y ≡ vecOf (flatten c′) y
vec-cong e y = e _ _ _ _

-- The class of a representative is the original vector.
cls-rep : ∀ y i → cls (rep y) i ≡ y i
cls-rep y i = trans (AddMap.cong SC.π (λ y′ → trans (vec-cong (λ A B k l → TI.coefficients-embed (stackU Rs A) (stackU Ss B) (cfam (SC.ι ⟨$⟩ y) A B) k l) y′)
                                                      (vec-cfam (SC.ι ⟨$⟩ y) y′)) i)
                    (SC.πι y i)

open import Presentation.ProductChainDifferential isField inverse nontrivial Rs Ss using (dC)
open import Algebra.SpecialContraction using (module Homology)
open import LinearAlgebra.TensorKernel isField inverse nontrivial using (zero-left; zero-right)
import Data.Fin.Base
open import Algebra.MatrixContraction Field using (act)
open import LinearAlgebra.KernelBasis isField inverse nontrivial using (K)
open import LinearAlgebra.ImageCount isField inverse nontrivial using (_∙_)
open import LinearAlgebra.RankTranspose isField inverse nontrivial using (_ᵀ)

module H = Homology product-contraction product-vanish

-- The embedding of the zero coefficient matrix is zero.
embed-zero : ∀ (A : Subset m) (B : Subset m′) (c : Coef A B) → (∀ i j → c i j ≡ 0#) → ∀ i j → TI.embed (stackU Rs A) (stackU Ss B) c i j ≡ 0#
embed-zero A B c z i j = zero-left {A = K (stackU Rs A) ∙ c} (K ((stackU Ss B ᵀ) ᵀ) ᵀ) (zero-right (K (stackU Rs A)) {B = c} z) i j

-- Representatives are cycles of the value complex.
rep-cycle : ∀ y A B i j → dC (rep y) A B i j ≡ 0#
rep-cycle y A B i j = trans (sym (embed-differential (cfam (SC.ι ⟨$⟩ y)) A B i j)) (embed-zero A B _ (λ k l → trans (tensor-differential (cfam (SC.ι ⟨$⟩ y)) A B k l)
    (trans (AddMap.cong (act dT) (vec-cfam (SC.ι ⟨$⟩ y)) _) (H.rep-cycle y _))) i j)
