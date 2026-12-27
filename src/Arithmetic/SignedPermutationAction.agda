{-# OPTIONS --safe --without-K #-}

-- Sign-carrying permutations of a set X acting on X-indexed vectors.
--
-- A signed permutation is a bijection π : X ↔ X with a sign (Bool, true = odd).  It acts on
-- the abelian group X → M of X-indexed vectors (tabloid positions, coefficients in M) by
-- (π · f) x = f (π⁻¹ x), which is additive.  This gives a signed endomorphism
-- (Arithmetic.SignedEndomorphismSum.SEnd) of X → M, and the action is a homomorphism:
-- act (p ∘ q) = act p ∘ act q on functions and on signs.  A transposition (i j) of Fin n
-- (i ≢ j) is odd.  Signs are not derived from the bijection: a client that needs
-- sgn π = parity of π supplies it (here only transpositions are certified odd).
-- References: James, LNM 682, §3–4 (permutation modules); Fulton, Young Tableaux, §7.

module Arithmetic.SignedPermutationAction where

open import Algebra.Bundles using (AbelianGroup)
open import Data.Bool.Base using (Bool; true; false; _xor_)
open import Data.Fin.Base using (Fin)
import Data.Fin.Permutation as FP
open import Function.Bundles using (_↔_; Inverse)
open import Function.Construct.Composition using (_↔-∘_)
open import Function.Construct.Identity using (↔-id)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl)
import Algebra.Construct.Pointwise as PW
open import Arithmetic.SignedEndomorphismSum using (module Signed)

record SPerm (X : Set) : Set where
  field
    π    : X ↔ X
    sign : Bool

open SPerm

infixr 9 _∘ₚ_
_∘ₚ_ : ∀ {X} → SPerm X → SPerm X → SPerm X
π    (p ∘ₚ q) = π p ↔-∘ π q
sign (p ∘ₚ q) = sign p xor sign q

idₚ : ∀ {X} → SPerm X
π    idₚ = ↔-id _
sign idₚ = false

-- transposition (i j), i ≢ j, is odd
transposition : ∀ {n} (i j : Fin n) → i ≢ j → SPerm (Fin n)
π    (transposition i j _) = FP.transpose i j
sign (transposition i j _) = true

module _ {c ℓ} (X : Set) (V : AbelianGroup c ℓ) where
  private module W = AbelianGroup (PW.abelianGroup X V)
  open Signed (PW.abelianGroup X V)
  open SEnd

  -- (π · f) x = f (π⁻¹ x), as a signed endomorphism of X → M
  actS : SPerm X → SEnd
  fun      (actS p) f x = f (Inverse.from (π p) x)
  fun-cong (actS p) e x = e (Inverse.from (π p) x)
  fun-∙    (actS p) f g x = AbelianGroup.refl V
  fun-ε    (actS p) x = AbelianGroup.refl V
  sgn      (actS p) = sign p

  -- homomorphism: act (p ∘ q) = act p ∘ act q (pointwise, with equal signs)
  actS-∘ : ∀ p q f → fun (actS (p ∘ₚ q)) f W.≈ fun (actS p ∘ actS q) f
  actS-∘ p q f x = AbelianGroup.refl V

  actS-∘-sgn : ∀ p q → sgn (actS (p ∘ₚ q)) ≡ sgn (actS p ∘ actS q)
  actS-∘-sgn p q = refl

  actS-id : ∀ f → fun (actS idₚ) f W.≈ f
  actS-id f x = AbelianGroup.refl V

module _ {c ℓ} {n} (V : AbelianGroup c ℓ) where
  open Signed (PW.abelianGroup (Fin n) V)
  open SEnd

  -- a transposition acts as an odd endomorphism
  actS-transposition-odd : ∀ i j (i≢j : i ≢ j) →
                           sgn (actS (Fin n) V (transposition i j i≢j)) ≡ true
  actS-transposition-odd i j i≢j = refl
