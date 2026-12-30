{-# OPTIONS --safe --without-K #-}
-- A determinant of linear combinations of oriented edge vectors costs
-- at most the product of the coefficient ℓ¹ norms. The selected vertex
-- set may omit either endpoint, so grounded edges are allowed.
module Arithmetic.IncidenceMixture where

open import Data.Nat.Base using (ℕ; _*_; _≤_; z≤n)
import Data.Nat.Properties as N
open import Data.Fin.Base using (Fin)
open import Data.Vec.Base using (Vec; []; _∷_; map; lookup; tabulate)
open import Data.Vec.Properties using (tabulate-∘; tabulate∘lookup)
open import Data.Integer.Base as Z using (ℤ; ∣_∣)
import Data.Integer.Properties as IP
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring IP.+-*-commutativeRing) using (Matrix; _·_)
open import Matrix.Determinant IP.+-*-commutativeRing using
  (Row; det; D; box; term; rows-times; product-expansion)
open import Matrix.Determinant.Transpose IP.+-*-commutativeRing using (det-transpose)
open import Matrix.IncidenceMinors using (Injection; incidence; incidence-minors; Small; neg; pos; nil)
open import Arithmetic.MinorProductBound using
  (sumN; sumN-scale; sumN-cong; boxN; box-abs; boxN-mono; boxN-cong; boxN-scale)

private
  variable n m r : ℕ

volume : Vec (Row m) n → ℕ
volume [] = 1
volume (a ∷ as) = sumN (λ i → ∣ a i ∣) * volume as

private
  factor : (as : Vec (Row m) n) → boxN (λ τ → ∣ term as τ ∣) ≡ volume as
  factor [] = refl
  factor (a ∷ as) = trans (sumN-cong each) (sumN-scale (λ i → ∣ a i ∣) (volume as))
    where
    each : ∀ i → boxN (λ τ → ∣ a i Z.* term as τ ∣) ≡ ∣ a i ∣ * volume as
    each i = trans (boxN-cong (λ τ → trans (IP.abs-* (a i) (term as τ)) (N.*-comm ∣ a i ∣ ∣ term as τ ∣)))
      (trans (boxN-scale (λ τ → ∣ term as τ ∣) ∣ a i ∣)
        (trans (N.*-comm (boxN (λ τ → ∣ term as τ ∣)) ∣ a i ∣) (cong (∣ a i ∣ *_) (factor as))))

  small : ∀ {a} → Small a → ∣ a ∣ ≤ 1
  small neg = N.≤-refl
  small nil = z≤n
  small pos = N.≤-refl

  estimate : ∀ a b → Small b → ∣ a Z.* b ∣ ≤ ∣ a ∣
  estimate a b h = N.≤-trans (N.≤-reflexive (IP.abs-* a b))
    (N.≤-trans (N.*-monoʳ-≤ ∣ a ∣ (small h)) (N.≤-reflexive (N.*-identityʳ ∣ a ∣)))

  expand : (A : Matrix n m) (B : Matrix m n) →
    det (A · B) ≡ box (λ τ → term (tabulate A) τ Z.* D (map B τ))
  expand A B = trans (cong D (tabulate-∘ (λ a → rows-times-row a) A))
    (product-expansion (tabulate A) B)
    where
    open import Matrix.Base (CommutativeRing.semiring IP.+-*-commutativeRing) using (sum)
    rows-times-row = λ a j → sum (λ i → a i Z.* B i j)

  image : (B : Matrix m n) (τ : Vec (Fin m) n) →
    det (λ i j → B (lookup τ i) j) ≡ D (map B τ)
  image B τ = cong D (trans (tabulate-∘ B (lookup τ)) (cong (map B) (tabulate∘lookup τ)))

-- A reusable bound for a matrix whose ordered maximal minors are small.
mixture : (A : Matrix n m) (B : Matrix m n) →
  (∀ (e : Fin n → Fin m) → Small (det (λ i j → B (e i) j))) →
  ∣ det (A · B) ∣ ≤ volume (tabulate A)
mixture {n} A B h = N.≤-trans (N.≤-reflexive (cong ∣_∣ (expand A B)))
  (N.≤-trans (box-abs (λ τ → term (tabulate A) τ Z.* D (map B τ)))
    (N.≤-trans (boxN-mono (λ τ → estimate (term (tabulate A) τ) (D (map B τ))
      (subst Small (image B τ) (h (lookup τ))))) (N.≤-reflexive (factor (tabulate A)))))

-- Fix vertices, then choose the edges with repetition in the expansion.
edges : (src dst : Fin m → Fin r) (v : Fin n → Fin r) → Matrix m n
edges src dst v i j = incidence src dst (v j) i

incidence-mixture : (A : Matrix n m) (src dst : Fin m → Fin r) (v : Fin n → Fin r) →
  Injection v → ∣ det (A · edges src dst v) ∣ ≤ volume (tabulate A)
incidence-mixture A src dst v iv = mixture A (edges src dst v) λ e →
  subst Small (det-transpose (λ i j → edges src dst v (e i) j))
    (incidence-minors src dst v iv e)
