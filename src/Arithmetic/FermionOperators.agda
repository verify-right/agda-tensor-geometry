{-# OPTIONS --safe --without-K #-}
open import Algebra.Bundles using (CommutativeRing)
module Arithmetic.FermionOperators {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R hiding (zero)
open import Algebra.Properties.Ring ring using (-0#≈0#; -‿involutive)
open import Arithmetic.FermionBasis
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Bool.Base using (Bool; true; false)
open import Data.Vec.Base using (_∷_)
open import Matrix.Base semiring using (I)

private variable n : ℕ

-- Act on a basis input, then evaluate the output with f.
-- true inserts a mode, false deletes it.
act : Bool → Fin n → (State n → Carrier) → State n → Carrier
act b (suc i) f (false ∷ x) = act b i (λ y → f (false ∷ y)) x
act b (suc i) f (true ∷ x) = - act b i (λ y → f (true ∷ y)) x
act true zero f (false ∷ x) = f (true ∷ x)
act false zero f (true ∷ x) = f (false ∷ x)
act true zero f (true ∷ x) = 0#
act false zero f (false ∷ x) = 0#

vanish : ∀ b (i : Fin n) x → act b i (λ _ → 0#) x ≈ 0#
vanish true zero (false ∷ x) = refl
vanish true zero (true ∷ x) = refl
vanish false zero (false ∷ x) = refl
vanish false zero (true ∷ x) = refl
vanish b (suc i) (false ∷ x) = vanish b i x
vanish b (suc i) (true ∷ x) = trans (-‿cong (vanish b i x)) -0#≈0#

negative : ∀ b (i : Fin n) f x → act b i (λ y → - f y) x ≈ - act b i f x
negative true zero f (false ∷ x) = refl
negative true zero f (true ∷ x) = sym -0#≈0#
negative false zero f (false ∷ x) = sym -0#≈0#
negative false zero f (true ∷ x) = refl
negative b (suc i) f (false ∷ x) = negative b i (λ y → f (false ∷ y)) x
negative b (suc i) f (true ∷ x) = -‿cong (negative b i (λ y → f (true ∷ y)) x)

pair : Bool → Bool → Fin n → Fin n → (State n → Carrier) → State n → Carrier
pair a b i j f x = act a i (act b j f) x + act b j (act a i f) x

head-tail : ∀ a b (j : Fin n) f x → pair a b zero (suc j) f x ≈ 0#
head-tail true b j f (false ∷ x) = -‿inverseˡ _
head-tail true b j f (true ∷ x) = trans (+-identityˡ _) (trans (-‿cong (vanish b j x)) -0#≈0#)
head-tail false b j f (false ∷ x) = trans (+-identityˡ _) (vanish b j x)
head-tail false b j f (true ∷ x) = -‿inverseʳ _

tail-tail : ∀ a b (i j : Fin n) f t x →
  pair a b (suc i) (suc j) f (t ∷ x) ≈ pair a b i j (λ y → f (t ∷ y)) x
tail-tail a b i j f false x = refl
tail-tail a b i j f true x = +-cong
  (trans (-‿cong (negative a i (act b j (λ y → f (true ∷ y))) x)) (-‿involutive _))
  (trans (-‿cong (negative b j (act a i (λ y → f (true ∷ y))) x)) (-‿involutive _))

mixed : ∀ (i j : Fin n) (f : State n → Carrier) x →
        pair true false i j f x ≈ I i j * f x
mixed zero zero f (false ∷ x) = trans (+-identityʳ _) (sym (*-identityˡ _))
mixed zero zero f (true ∷ x) = trans (+-identityˡ _) (sym (*-identityˡ _))
mixed zero (suc j) f x = trans (head-tail true false j f x) (sym (zeroˡ _))
mixed (suc i) zero f x = trans (+-comm _ _)
  (trans (head-tail false true i f x) (sym (zeroˡ _)))
mixed (suc i) (suc j) f (t ∷ x) = trans (tail-tail true false i j f t x)
  (mixed i j (λ y → f (t ∷ y)) x)

same : ∀ b (i j : Fin n) f x → pair b b i j f x ≈ 0#
same true zero zero f (false ∷ x) = +-identityˡ _
same true zero zero f (true ∷ x) = +-identityˡ _
same false zero zero f (false ∷ x) = +-identityˡ _
same false zero zero f (true ∷ x) = +-identityˡ _
same b zero (suc j) f x = head-tail b b j f x
same b (suc i) zero f x = trans (+-comm _ _) (head-tail b b i f x)
same b (suc i) (suc j) f (t ∷ x) = trans (tail-tail b b i j f t x)
  (same b i j (λ y → f (t ∷ y)) x)

square-zero : ∀ b (i : Fin n) f x → act b i (act b i f) x ≈ 0#
square-zero true zero f (false ∷ x) = refl
square-zero true zero f (true ∷ x) = refl
square-zero false zero f (false ∷ x) = refl
square-zero false zero f (true ∷ x) = refl
square-zero b (suc i) f (false ∷ x) = square-zero b i (λ y → f (false ∷ y)) x
square-zero b (suc i) f (true ∷ x) = trans
  (trans (-‿cong (negative b i (act b i (λ y → f (true ∷ y))) x)) (-‿involutive _))
  (square-zero b i (λ y → f (true ∷ y)) x)
