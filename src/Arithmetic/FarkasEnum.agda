{-# OPTIONS --safe --without-K #-}
-- Farkas gap over a finite enumeration of rational systems.
--
-- Let S x be a rational system for each x in a finite list L (the supports and winning targets
-- of the finite pin table, R12-GLN-CAMPAIGN §3, "Finally enumerate the finitely many supports").
-- If for every ε > 0 it is not refutable that some S x (x in L) has an ε-relaxed solution,
-- then some S x has an exact solution.
--
-- Proof.  `Arithmetic.FarkasRobust.farkas-robust` is decidable for each S x: a solution, or an
-- ε_x with no ε_x-relaxed solution.  Recursion on L takes the minimum of the ε_x; a relaxed
-- solution at the minimum is one at each ε_x.  The dichotomy is consumed by a helper, never
-- matched on a computed term.  Only negation introduction is used.
module Arithmetic.FarkasEnum where

open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.All using (All)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product.Base using (∃; Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _≤_; _<_; _⊓_)
open import Data.Vec.Base using (Vec)
open import Data.Rational.Properties using (≤-trans; +-mono-≤; ≤-refl; ⊓-glb; p⊓q≤p; p⊓q≤q; ⊓-sel; positive⁻¹)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst) renaming (sym to ≡-sym)
open import Relation.Nullary.Negation using (¬_)

open import Arithmetic.FarkasComplete
open import Arithmetic.FarkasRobust

Relaxed : ∀ {n} → ℚ → List (Row n) → Set
Relaxed {n} ε S = ∃ λ x → ∀ {r} → r ∈ S → SatRelax ε x r

-- Relaxation is monotone in ε.
relax-mono : ∀ {n} {ε ε' : ℚ} {x : Vec ℚ n} {r : Row n} → ε ≤ ε' → SatRelax ε x r → SatRelax ε' x r
relax-mono {r = row a b} le s = ≤-trans s (+-mono-≤ (≤-refl {b}) le)

pos-min : ∀ {a b} → 0ℚ < a → 0ℚ < b → 0ℚ < a ⊓ b
pos-min {a} {b} pa pb with ⊓-sel a b
... | inj₁ e = subst (0ℚ <_) (≡-sym e) pa
... | inj₂ e = subst (0ℚ <_) (≡-sym e) pb

-- Solution of some system of L, or one ε refuting all of them.
Enum : ∀ {n} {X : Set} → (X → List (Row n)) → List X → Set
Enum {n} S L = (∃ λ x → x ∈ L × ∃ λ v → All (Sat v) (S x))
             ⊎ (∃ λ ε → 0ℚ < ε × ∀ {x} → x ∈ L → ∀ v → ¬ (∀ {r} → r ∈ S x → SatRelax ε v r))

private
  cons : ∀ {n} {X : Set} (S : X → List (Row n)) {x : X} {L} → Robust (S x) → Enum S L → Enum S (x ∷ L)
  cons S (inj₁ (v , sat)) _ = inj₁ (_ , here refl , v , sat)
  cons S (inj₂ _) (inj₁ (y , m , sol)) = inj₁ (y , there m , sol)
  cons S (inj₂ (ε₁ , 0<ε₁ , bad₁)) (inj₂ (ε₂ , 0<ε₂ , bad₂)) =
    inj₂ (ε₁ ⊓ ε₂ , pos-min 0<ε₁ 0<ε₂ , λ { (here refl) v sat → bad₁ v (λ {r} m → relax-mono {_} {ε₁ ⊓ ε₂} {ε₁} {v} {r} (p⊓q≤p ε₁ ε₂) (sat {r} m))
                                           ; (there m) v sat → bad₂ m v (λ {r} m' → relax-mono {_} {ε₁ ⊓ ε₂} {ε₂} {v} {r} (p⊓q≤q ε₁ ε₂) (sat {r} m')) })

enum-robust : ∀ {n} {X : Set} (S : X → List (Row n)) (L : List X) → Enum S L
enum-robust S [] = inj₂ (1ℚ , positive⁻¹ 1ℚ , λ ())
enum-robust {n} S (x ∷ L) = cons S (farkas-robust n (S x)) (enum-robust S L)

-- ¬¬-approximate solvability of some system of a finite list gives an exact solution.
exact-of-¬¬enum : ∀ {n} {X : Set} (S : X → List (Row n)) (L : List X)
  → (∀ ε → 0ℚ < ε → ¬ ¬ (∃ λ x → x ∈ L × Relaxed ε (S x)))
  → ∃ λ x → x ∈ L × ∃ λ v → All (Sat v) (S x)
exact-of-¬¬enum S L ap = decide (enum-robust S L)
  where
    decide : Enum S L → _
    decide (inj₁ sol) = sol
    decide (inj₂ (ε , 0<ε , bad)) = ⊥-elim (ap ε 0<ε (λ { (x , m , v , sat) → bad m v sat }))
