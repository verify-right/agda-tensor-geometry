{-# OPTIONS --safe --without-K #-}
-- Eto, Theorem 3.5(a), polynomially many copies on powers.
-- https://hexagonmath.org/pdf/2612.04265v1#page=10
-- In particular RationalBini.rational-bini gives the linear case.
open import Algebra.Bundles using (CommutativeSemiring)
module Arithmetic.NormalizedRestriction {c e p r o} (K : CommutativeSemiring c e)
  (V : CommutativeSemiring p r)
  (let open CommutativeSemiring V hiding (zero))
  (_≤_ : Carrier → Carrier → Set o)
  (ref : ∀ {x y} → x ≈ y → x ≤ y)
  (chain : ∀ {x y z} → x ≤ y → y ≤ z → x ≤ z)
  (anti : ∀ {x y} → x ≤ y → y ≤ x → x ≈ y)
  (mono : ∀ {x y u v} → x ≤ y → u ≤ v → (x + u) ≤ (y + v)) where

open import Data.Nat.Base as N using (ℕ; suc)
import Data.Nat.Properties as NP
open import Data.List.Base using (length; _∷_)
open import Data.List.Properties using (length-map)
import Relation.Binary.PropositionalEquality as E
open import Algebra.Properties.Semiring.Exp semiring using (_^_)
open import Algebra.Properties.Semiring.Mult semiring using (_×_; ×-congʳ)
open import Tensor.Finite K using (Tensor)
open import Tensor.Restriction K using (Restricts)
open import Tensor.Legwise using (module Ops)
open Ops K using (power)
open import Arithmetic.CopyRestriction K using (⟨_⟩⊗_)
open import Arithmetic.NormalizedPrice K V _≤_ using (Normalized; module Laws)
open import Arithmetic.LinearOverhead +-commutativeMonoid _≤_ ref chain mono using (Archimedean)
open import Arithmetic.PowerComparison V _≤_ ref chain mono using (remove)

module Compare {arity} (P : Normalized arity) (arch : Archimedean)
  (reflect : ∀ a b n → 1 N.≤ n → (a ^ n) ≤ (b ^ n) → a ≤ b)
  {d e ds es} (T : Tensor (d ∷ ds)) (U : Tensor (e ∷ es))
  (ht : length (d ∷ ds) E.≡ arity) (hu : length (e ∷ es) E.≡ arity) where
  open Normalized P
  open Laws P anti

  private
    legs = λ n → E.trans (length-map (N._^ n) (d ∷ ds)) ht
    positive : ∀ n → 0# ≤ (price T ^ n)
    positive n = chain (nonnegative ref chain (power T n) (legs n)) (ref (price-power T ht n))

    finite : ∀ n m → Restricts (⟨ m ⟩⊗ power T n) (power U n) →
      (price U ^ n) ≤ (m × (price T ^ n))
    finite n m h = chain (ref (sym (price-power U hu n)))
      (chain (restriction (E.trans (length-map (m N.*_) (Data.List.Base.map (N._^ n) (d ∷ ds))) (legs n)) h)
        (ref (trans (price-copies (power T n) (legs n) m) (×-congʳ m (price-power T ht n)))))

  polynomial : ∀ degree height →
    (∀ n → Restricts (⟨ suc (n N.* height) N.^ degree ⟩⊗ power T n) (power U n)) →
    price U ≤ price T
  polynomial degree height h = remove arch reflect degree height (price U) (price T)
    positive (λ n → finite n _ (h n))

  linear : ∀ D → (∀ n → Restricts (⟨ suc (n N.* D) ⟩⊗ power T n) (power U n)) →
    price U ≤ price T
  linear D h = polynomial 1 D λ n →
    E.subst (λ m → Restricts (⟨ m ⟩⊗ power T n) (power U n))
      (E.sym (NP.^-identityʳ (suc (n N.* D)))) (h n)
