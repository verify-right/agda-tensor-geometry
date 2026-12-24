{-# OPTIONS --safe --without-K #-}
-- Invariance of dimension for K-coordinate systems on plain K-columns.
--
-- `Sys rel ℓ` is a K-linear isomorphism from the quotient of `Fin m → K` by a relation `rel` onto K^ℓ:
-- coordinates `coord` with coord v = coord w ⇔ rel v w, additive, homogeneous and onto.
-- Two systems for the same `rel` have the same length (`dimension-unique`): the matrix of the identity from one system
-- to the other is exact in the middle for K^ℓ₁ → K^ℓ₂ → 0, so `Matrix.ExactBound.exact-bound` gives ℓ₂ ≤ ℓ₁,
-- and symmetrically ℓ₁ ≤ ℓ₂.
-- This is `Algebra.CoordinateDimension` (agda-linear-algebra) specialised to the base field instead of K[t]/tⁿ;
-- there the relation lives on columns over the truncated series ring, so it cannot describe a cokernel of a K-matrix.
-- Reference: S. Lang, Linear Algebra, 3rd ed., Springer, 1987, Ch. V §3, Theorem 3.1 and Corollary.
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Product.Base using (∃; _,_; proj₁; proj₂)
open import Relation.Nullary using (¬_)
open import Relation.Nullary.Decidable using (Dec)
module Algebra.KCoordinateDimension {c ℓ} (K : CommutativeRing c ℓ)
  (zero? : ∀ a → Dec (CommutativeRing._≈_ K a (CommutativeRing.0# K)))
  (inv : ∀ a → ¬ (CommutativeRing._≈_ K a (CommutativeRing.0# K)) →
         ∃ λ b → CommutativeRing._≈_ K (CommutativeRing._*_ K a b) (CommutativeRing.1# K))
  (nz1 : ¬ (CommutativeRing._≈_ K (CommutativeRing.1# K) (CommutativeRing.0# K))) where

open import Level using (_⊔_)
open import Data.Fin.Base using (Fin)
import Data.Fin.Base as Fin
import Data.Nat.Properties as NP
import Relation.Binary.PropositionalEquality as P
import Matrix.Base (CommutativeRing.semiring K) as KB
import Matrix.ExactBound K zero? inv nz1 as EB
open CommutativeRing K using (Carrier; 0#; 1#; _+_; _*_; _≈_; refl; trans; sym; +-cong; *-cong; +-identityˡ; +-identityʳ; *-identityʳ; zeroʳ)
open import Ring.IntegerSolver K using (solve; _:=_; _:+_; :-_)

-- columns, their sum and scalar multiples
Col : ℕ → Set c
Col m = Fin m → Carrier

infix 4 _≋_
_≋_ : ∀ {m} → Col m → Col m → Set ℓ
v ≋ w = ∀ i → v i ≈ w i

_⊞_ : ∀ {m} → Col m → Col m → Col m
(v ⊞ w) i = v i + w i

_·_ : ∀ {m} → Carrier → Col m → Col m
(a · v) i = a * v i

O : ∀ {m} → Col m
O _ = 0#

sumᴷ : ∀ s → (Fin s → Carrier) → Carrier
sumᴷ ℕ.zero g = 0#
sumᴷ (ℕ.suc s) g = g Fin.zero + sumᴷ s (λ t → g (Fin.suc t))

colsum : ∀ {m} t → (Fin t → Col m) → Col m
colsum t f i = sumᴷ t (λ r → f r i)

δ : ∀ {n} → Fin n → Fin n → Carrier
δ Fin.zero Fin.zero = 1#
δ Fin.zero (Fin.suc t) = 0#
δ (Fin.suc s) Fin.zero = 0#
δ (Fin.suc s) (Fin.suc t) = δ s t

sumᴷ-cong : ∀ s {f g : Fin s → Carrier} → (∀ i → f i ≈ g i) → sumᴷ s f ≈ sumᴷ s g
sumᴷ-cong ℕ.zero e = refl
sumᴷ-cong (ℕ.suc s) e = +-cong (e Fin.zero) (sumᴷ-cong s (λ i → e (Fin.suc i)))

sumᴷ-zero : ∀ s (f : Fin s → Carrier) → (∀ i → f i ≈ 0#) → sumᴷ s f ≈ 0#
sumᴷ-zero ℕ.zero f z = refl
sumᴷ-zero (ℕ.suc s) f z = trans (+-cong (z Fin.zero) (sumᴷ-zero s (λ i → f (Fin.suc i)) (λ i → z (Fin.suc i)))) (+-identityˡ 0#)

-- Σₛ cₛ·δₛₜ = cₜ
sumᴷ-δ : ∀ {n} (c : Fin n → Carrier) (t : Fin n) → sumᴷ n (λ s → c s * δ s t) ≈ c t
sumᴷ-δ {ℕ.suc n} c Fin.zero = trans (+-cong (*-identityʳ (c Fin.zero)) (sumᴷ-zero n _ (λ i → zeroʳ (c (Fin.suc i))))) (+-identityʳ (c Fin.zero))
sumᴷ-δ {ℕ.suc n} c (Fin.suc t) = trans (+-cong (zeroʳ (c Fin.zero)) (sumᴷ-δ (λ s → c (Fin.suc s)) t)) (+-identityˡ (c (Fin.suc t)))

-- the library sum over Fin agrees with the recursion `sumᴷ`
sumᴷ≈sum : ∀ s (f : Fin s → Carrier) → sumᴷ s f ≈ KB.sum {s} f
sumᴷ≈sum ℕ.zero f = refl
sumᴷ≈sum (ℕ.suc s) f = +-cong refl (sumᴷ≈sum s (λ i → f (Fin.suc i)))

record Sys {m} (rel : Col m → Col m → Set (c ⊔ ℓ)) (len : ℕ) : Set (c ⊔ ℓ) where
  field
    coord : Col m → Fin len → Carrier
    rel-≋ : ∀ {v w} → v ≋ w → rel v w
    iff⇒ : ∀ {v w} → rel v w → ∀ s → coord v s ≈ coord w s
    iff⇐ : ∀ {v w} → (∀ s → coord v s ≈ coord w s) → rel v w
    add : ∀ v w s → coord (v ⊞ w) s ≈ (coord v s + coord w s)
    hom : ∀ v a s → coord (a · v) s ≈ (a * coord v s)
    onto : ∀ (y : Fin len → Carrier) → ∃ λ v → ∀ s → coord v s ≈ y s

module Derived {m} {rel : Col m → Col m → Set (c ⊔ ℓ)} {len} (S : Sys rel len) where
  open Sys S

  coord-O : ∀ s → coord O s ≈ 0#
  coord-O s = trans (solve 1 (λ x → x := (x :+ x) :+ (:- x)) refl c₀)
    (trans (+-cong cc refl) (CommutativeRing.-‿inverseʳ K c₀))
    where
    c₀ = coord O s
    cc : (c₀ + c₀) ≈ c₀
    cc = trans (sym (add O O s)) (iff⇒ {O ⊞ O} {O} (rel-≋ (λ i → +-identityˡ 0#)) s)

  coord-colsum : ∀ {t} (f : Fin t → Col m) s → coord (colsum t f) s ≈ sumᴷ t (λ r → coord (f r) s)
  coord-colsum {ℕ.zero} f s = trans (iff⇒ {colsum 0 f} {O} (rel-≋ (λ i → refl)) s) (coord-O s)
  coord-colsum {ℕ.suc t} f s = trans (iff⇒ {colsum (ℕ.suc t) f} {f Fin.zero ⊞ colsum t (λ r → f (Fin.suc r))} (rel-≋ (λ i → refl)) s)
    (trans (add (f Fin.zero) (colsum t (λ r → f (Fin.suc r))) s) (+-cong refl (coord-colsum (λ r → f (Fin.suc r)) s)))

  basis : Fin len → Col m
  basis s = proj₁ (onto (δ s))

  basis-coord : ∀ s t → coord (basis s) t ≈ δ s t
  basis-coord s = proj₂ (onto (δ s))

  -- v ~ Σₛ cₛ(v)·bₛ
  expand : ∀ v → rel v (colsum len (λ s → coord v s · basis s))
  expand v = iff⇐ λ t → sym (trans (coord-colsum (λ s → coord v s · basis s) t)
    (trans (sumᴷ-cong _ (λ s → trans (hom (basis s) (coord v s) t) (*-cong refl (basis-coord s t))))
      (sumᴷ-δ (coord v) t)))

-- ℓ₂ ≤ ℓ₁: the matrix of the identity from the first system to the second.
dimension-≤ : ∀ {m} {rel : Col m → Col m → Set (c ⊔ ℓ)} {ℓ₁ ℓ₂} → Sys rel ℓ₁ → Sys rel ℓ₂ → ℓ₂ ℕ.≤ ℓ₁
dimension-≤ {rel = rel} {ℓ₁} {ℓ₂} S₁ S₂ = NP.≤-trans (EB.exact-bound F G exactFG) (NP.≤-reflexive (NP.+-identityʳ ℓ₁))
  where
  module C₁ = Sys S₁
  module C₂ = Sys S₂
  module D₁ = Derived S₁
  module D₂ = Derived S₂
  F : Fin ℓ₁ → Fin ℓ₂ → Carrier
  F s t = C₂.coord (D₁.basis s) t
  G : Fin ℓ₂ → Fin 0 → Carrier
  G _ ()
  expand₂ : ∀ v t → C₂.coord v t ≈ sumᴷ ℓ₁ (λ s → C₁.coord v s * F s t)
  expand₂ v t = trans (C₂.iff⇒ (D₁.expand v) t)
    (trans (D₂.coord-colsum (λ s → C₁.coord v s · D₁.basis s) t)
      (sumᴷ-cong _ (λ s → C₂.hom (D₁.basis s) (C₁.coord v s) t)))
  exactFG : EB.Exact F G
  exactFG x _ with C₂.onto x
  ... | v , hv = C₁.coord v , λ t → trans (sym (hv t)) (trans (expand₂ v t) (sumᴷ≈sum ℓ₁ (λ s → C₁.coord v s * F s t)))

dimension-unique : ∀ {m} {rel : Col m → Col m → Set (c ⊔ ℓ)} {ℓ₁ ℓ₂} → Sys rel ℓ₁ → Sys rel ℓ₂ → ℓ₁ P.≡ ℓ₂
dimension-unique S₁ S₂ = NP.≤-antisym (dimension-≤ S₂ S₁) (dimension-≤ S₁ S₂)
