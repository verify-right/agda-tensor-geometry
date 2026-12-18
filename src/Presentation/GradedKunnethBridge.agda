{-# OPTIONS --safe --without-K #-}
-- The product coefficient complex satisfies the hypotheses of `Algebra.FieldKunneth`.
--
-- Flat coefficient vectors x : Fin (a·b) → F correspond to coefficient families by x(combine i j) = c(i, j). The tensor
-- differential d₁ ⊗ 1 + σ ⊗ d₂ of `Algebra.FieldKunneth` with d₁ = dA, d₂ = dB (`Presentation.FlatKunnethData`) and
-- σ = diag((−1)^{|A|}) acts as the coefficient differential of `Presentation.ProductChainDifferential` (`tensor-differential`).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Presentation.GradedKunnethBridge {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  {m m′ r s n p : ℕ} (Rs : Fin m → Fin r → Fin n → Fin q) (Ss : Fin m′ → Fin s → Fin p → Fin q) where

open import Data.Fin.Properties using (_≟_)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Field)
open import Presentation.FlatCoefficients isField inverse nontrivial Rs Ss
open import Presentation.FlatDifferential isField inverse nontrivial Rs Ss using (dA)
open import Presentation.FlatKunnethData isField inverse nontrivial Rs Ss
open import Algebra.MatrixContraction Field using (act)
import Algebra.FieldKunneth Field (λ x → x ≟ 𝟘) inverse a b as FK

dT = FK.dT (act dA) δA linA hA ddA (act dB) δB linB hB ddB

open import Data.Fin.Base using (combine; remQuot)
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.GradingSign Field using (Σ; sgn)
open import Algebra.LinearMap Field using (matrixOf)
open import Matrix.Base (CommutativeRing.semiring Field) using (Matrix; _·_; I; sum; sum-cong-≋; ·-identityʳ)
open import Matrix.Kronecker (CommutativeRing.commutativeSemiring Field) using (entry; sum-combine)
open import Relation.Binary.PropositionalEquality using (refl; cong; cong₂; trans; sym)
open CommutativeRing Field using (_+_; _*_; 0#)

-- The matrix of the additive map of a matrix is that matrix.
matrixOf-act : ∀ {k l} (M : Matrix k l) i j → matrixOf (act M) i j ≡ M i j
matrixOf-act M i j = ·-identityʳ M i j

dT-entry : ∀ i j l k → dT (combine i j) (combine l k) ≡ (dA i l * I j k) + (Σ δA i l * dB j k)
dT-entry i j l k = cong₂ _+_
  (trans (entry (matrixOf (act dA)) I i l j k) (cong (_* I j k) (matrixOf-act dA i l)))
  (trans (entry (Σ δA) (matrixOf (act dB)) i l j k) (cong (Σ δA i l *_) (matrixOf-act dB j k)))

import Data.Nat.Base as N
import Algebra.Properties.CommutativeMonoid.Sum (CommutativeRing.+-commutativeMonoid Field) as ΣM
open import Matrix.Base (CommutativeRing.semiring Field) using (delta-left; *-distribˡ-sum)
open CommutativeRing Field using (*-assoc; distribʳ; +-cong; zeroˡ)

-- Σ_k ((x·Id(j,k)) + (y·z k)) · c k = x · c j + y · Σ_k z k · c k.
inner : ∀ {k} (x y : Fin q) (z c : Fin k → Fin q) (j : Fin k) →
  sum {k} (λ t → ((x * I j t) + (y * z t)) * c t) ≡ (x * c j) + (y * sum {k} (λ t → z t * c t))
inner {k} x y z c j = trans (sum-cong-≋ {k} (λ t → distribʳ (c t) (x * I j t) (y * z t)))
  (trans (ΣM.∑-distrib-+ {k} (λ t → (x * I j t) * c t) (λ t → (y * z t) * c t))
    (+-cong
      (trans (sum-cong-≋ {k} (λ t → *-assoc x (I j t) (c t)))
        (trans (sym (*-distribˡ-sum {k} x (λ t → I j t * c t))) (cong (x *_) (delta-left j c))))
      (trans (sum-cong-≋ {k} (λ t → *-assoc y (z t) (c t))) (sym (*-distribˡ-sum {k} y (λ t → z t * c t))))))

open import Data.Product.Base using (proj₁; proj₂)
open import Data.Fin.Properties using (remQuot-combine)
open import Algebra.SpecialContraction using (_⟨$⟩_)

-- A flat coefficient matrix as a vector on Fin (a·b).
vecOf : Matrix a b → Fin (a N.* b) → Fin q
vecOf C x = C (proj₁ (remQuot {a} b x)) (proj₂ (remQuot {a} b x))

vec-combine : ∀ C i j → vecOf C (combine i j) ≡ C i j
vec-combine C i j = cong (λ w → C (proj₁ w) (proj₂ w)) (remQuot-combine {a} {b} i j)

-- The tensor differential on flat vectors: d₁ on the first index plus the sign (−1)^{|A|} times d₂ on the second.
tensor-act : ∀ (C : Matrix a b) i j →
  (act dT ⟨$⟩ vecOf C) (combine i j) ≡ sum {a} (λ l → dA i l * C l j) + (sgn (δA i) * sum {b} (λ k → dB j k * C i k))
tensor-act C i j = trans (sum-combine a {b} (λ y → dT (combine i j) y * vecOf C y))
  (trans (sum-cong-≋ {a} (λ l → trans (sum-cong-≋ {b} (λ k → cong₂ _*_ (dT-entry i j l k) (vec-combine C l k)))
                                  (inner (dA i l) (Σ δA i l) (λ k → dB j k) (C l) j)))
    (trans (ΣM.∑-distrib-+ {a} (λ l → dA i l * C l j) (λ l → Σ δA i l * sum {b} (λ k → dB j k * C l k)))
      (cong (sum {a} (λ l → dA i l * C l j) +_)
        (trans (sum-cong-≋ {a} (λ l → *-assoc (I i l) (sgn (δA l)) (sum {b} (λ k → dB j k * C l k))))
          (delta-left i (λ l → sgn (δA l) * sum {b} (λ k → dB j k * C l k)))))))

open import Finite.SubsetBlocks using (Subset; inject; locate; locate-inject)
open import Presentation.ProductChainDifferential isField inverse nontrivial Rs Ss using (Coef; coefficient-differential)
open import Presentation.FlatDifferential isField inverse nontrivial Rs Ss using (flat-differential; dBT)
open import Presentation.ProductSubsets Field using (σ; σ-diag; size)
import Presentation.ProductSubsets Field as PS
open import Data.Integer.Base using (+_; -_)
open import Algebra.GradingSign Field using (sgnℕ)
open CommutativeRing Field using (*-comm)

-- (−1)^{|A|} in the three forms used here agree.
sgn-size : ∀ s → PS.sgn s ≡ sgnℕ s
sgn-size N.zero = refl
sgn-size (N.suc s) = cong (CommutativeRing.-_ Field) (sgn-size s)

sgn-neg : ∀ s → sgn (- (+ s)) ≡ sgnℕ s
sgn-neg N.zero = refl
sgn-neg (N.suc s) = refl

sign-at : ∀ (A : Subset m) k → sgn (δA (inject νA A k)) ≡ σ A A
sign-at A k = trans (cong (λ B → sgn (- (+ size (proj₁ B)))) (locate-inject νA A k))
  (trans (sgn-neg (size A)) (sym (trans (σ-diag A) (sgn-size (size A)))))

-- The coefficient differential is the tensor differential of FieldKunneth on flat coefficient vectors.
tensor-differential : ∀ (c : ∀ A B → Coef A B) (A : Subset m) (B : Subset m′) k l →
  coefficient-differential c A B k l ≡ (act dT ⟨$⟩ vecOf (flatten c)) (combine (inject νA A k) (inject μB B l))
tensor-differential c A B k l = trans (flat-differential c A B k l)
  (sym (trans (tensor-act (flatten c) (inject νA A k) (inject μB B l))
    (cong₂ _+_ refl (cong₂ _*_ (sign-at A k)
      (sum-cong-≋ {b} (λ x → *-comm (dB (inject μB B l) x) (flatten c (inject νA A k) x)))))))

-- Künneth for the product coefficient complex: the flat complex (Fin (a·b), act dT) contracts onto (R^{m₁·m₂}, 0), where
-- m₁, m₂ are the dimensions of the homology of the A-side and B-side coefficient complexes (`FieldKunneth`).
product-contraction = FK.contraction (act dA) δA linA hA ddA (act dB) δB linB hB ddB
product-vanish = FK.vanish (act dA) δA linA hA ddA (act dB) δB linB hB ddB
