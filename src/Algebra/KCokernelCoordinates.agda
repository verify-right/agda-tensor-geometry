{-# OPTIONS --safe --without-K #-}
-- Coordinates on the cokernel of a matrix over a field K.
--
-- For M : K^n → K^m the cokernel relation is  v ~ w  iff  v = w + M x  for some x.
-- If M is equivalent (U·M·V = N, U and V invertible) to a partial permutation matrix N of rank r, then the
-- cokernel has coordinates of length m − r: the entries of v in the rows not hit by N.
-- Together with `Algebra.KCoordinateDimension.dimension-unique`, every coordinate system of the cokernel of M has length m − r.
-- Reference: S. Lang, Linear Algebra, 3rd ed., Springer, 1987, Ch. V §3 (rank–nullity);
--            F. R. Gantmacher, The Theory of Matrices, Vol. 1, Ch. VI §2 (equivalence of matrices).
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base as ℕ using (ℕ; suc)
open import Data.Product.Base using (∃; _,_; proj₁; proj₂)
open import Relation.Nullary using (¬_; Dec; yes; no)
module Algebra.KCokernelCoordinates {c ℓ} (K : CommutativeRing c ℓ)
  (zero? : ∀ a → Dec (CommutativeRing._≈_ K a (CommutativeRing.0# K)))
  (inv : ∀ a → ¬ (CommutativeRing._≈_ K a (CommutativeRing.0# K)) →
         ∃ λ b → CommutativeRing._≈_ K (CommutativeRing._*_ K a b) (CommutativeRing.1# K))
  (nz1 : ¬ (CommutativeRing._≈_ K (CommutativeRing.1# K) (CommutativeRing.0# K))) where

open import Level using (_⊔_)
open import Data.Fin.Base using (Fin)
import Data.Fin.Base as Fin
import Relation.Binary.PropositionalEquality as P
import Matrix.Base (CommutativeRing.semiring K) as KB
open import Algebra.KCoordinateDimension K zero? inv nz1
open CommutativeRing K using (Carrier; 0#; 1#; _+_; _*_; _≈_; refl; trans; sym; +-cong; *-cong; +-identityˡ; +-identityʳ; *-identityˡ; *-identityʳ; zeroˡ; zeroʳ; distribˡ; *-comm; *-assoc)
open import Ring.IntegerSolver K using (solve; _:=_; _:+_; :-_)

------------------------------------------------------------------------
-- Finite sums

sumᴷ-add : ∀ s (f g : Fin s → Carrier) → sumᴷ s (λ i → f i + g i) ≈ sumᴷ s f + sumᴷ s g
sumᴷ-add ℕ.zero f g = sym (+-identityˡ 0#)
sumᴷ-add (suc s) f g =
  trans (+-cong refl (sumᴷ-add s (λ i → f (Fin.suc i)) (λ i → g (Fin.suc i))))
        (solve 4 (λ a b p q → ((a :+ b) :+ (p :+ q)) := ((a :+ p) :+ (b :+ q))) refl
           (f Fin.zero) (g Fin.zero) (sumᴷ s (λ i → f (Fin.suc i))) (sumᴷ s (λ i → g (Fin.suc i))))

sumᴷ-scale : ∀ s a (f : Fin s → Carrier) → sumᴷ s (λ i → a * f i) ≈ a * sumᴷ s f
sumᴷ-scale ℕ.zero a f = sym (zeroʳ a)
sumᴷ-scale (suc s) a f = trans (+-cong refl (sumᴷ-scale s a (λ i → f (Fin.suc i)))) (sym (distribˡ a _ _))

sumᴷ-scaleʳ : ∀ s a (f : Fin s → Carrier) → sumᴷ s (λ i → f i * a) ≈ sumᴷ s f * a
sumᴷ-scaleʳ s a f = trans (sumᴷ-cong s (λ i → *-comm (f i) a)) (trans (sumᴷ-scale s a f) (*-comm a _))

sumᴷ-comm : ∀ a b (f : Fin a → Fin b → Carrier) →
  sumᴷ a (λ i → sumᴷ b (λ j → f i j)) ≈ sumᴷ b (λ j → sumᴷ a (λ i → f i j))
sumᴷ-comm ℕ.zero b f = sym (sumᴷ-zero b _ (λ _ → refl))
sumᴷ-comm (suc a) b f =
  trans (+-cong refl (sumᴷ-comm a b (λ i j → f (Fin.suc i) j)))
        (sym (sumᴷ-add b (λ j → f Fin.zero j) (λ j → sumᴷ a (λ i → f (Fin.suc i) j))))

------------------------------------------------------------------------
-- Action of a matrix on columns

act : ∀ {m n} → KB.Matrix m n → Col n → Col m
act M x i = sumᴷ _ (λ j → M i j * x j)

act-cong : ∀ {m n} (M : KB.Matrix m n) {x y : Col n} → x ≋ y → act M x ≋ act M y
act-cong M e i = sumᴷ-cong _ (λ j → *-cong refl (e j))

act-⊞ : ∀ {m n} (M : KB.Matrix m n) (x y : Col n) → act M (x ⊞ y) ≋ act M x ⊞ act M y
act-⊞ {n = n} M x y i = trans (sumᴷ-cong n (λ j → distribˡ (M i j) (x j) (y j))) (sumᴷ-add n (λ j → M i j * x j) (λ j → M i j * y j))

act-· : ∀ {m n} (M : KB.Matrix m n) a (x : Col n) → act M (a · x) ≋ a · act M x
act-· {n = n} M a x i =
  trans (sumᴷ-cong n (λ j → trans (sym (*-assoc (M i j) a (x j)))
                              (trans (*-cong (*-comm (M i j) a) refl) (*-assoc a (M i j) (x j)))))
        (sumᴷ-scale n a (λ j → M i j * x j))

act-O : ∀ {m n} (M : KB.Matrix m n) → act M (λ _ → 0#) ≋ (λ _ → 0#)
act-O M i = sumᴷ-zero _ _ (λ j → zeroʳ (M i j))

act-assoc : ∀ {m k n} (P : KB.Matrix m k) (Q : KB.Matrix k n) (x : Col n) →
  act (P KB.· Q) x ≋ act P (act Q x)
act-assoc {k = k} {n} P Q x i =
  trans (sumᴷ-cong n (λ j → trans (*-cong (sym (sumᴷ≈sum k _)) refl) (sym (sumᴷ-scaleʳ k (x j) _))))
  (trans (sumᴷ-comm n k _)
         (sumᴷ-cong k (λ l → trans (sumᴷ-cong n (λ j → *-assoc (P i l) (Q l j) (x j))) (sumᴷ-scale n (P i l) _))))
