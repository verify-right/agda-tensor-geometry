{-# OPTIONS --safe --without-K #-}
-- Eto, The Integers We Thought We Knew, Theorem 3.5(a), finite lower bound.
-- https://hexagonmath.org/pdf/2612.04265v1#page=10
-- Each degree group is a restriction of the same direct-sum power.
-- Summing the resulting bounds costs n+1, with no sum law for prices.
open import Algebra.Bundles using (CommutativeSemiring)
module Arithmetic.WordPriceLower {c e p r o} (K : CommutativeSemiring c e)
  (V : CommutativeSemiring p r)
  (let open CommutativeSemiring V hiding (zero))
  (_≤_ : Carrier → Carrier → Set o)
  (ref : ∀ {x y} → x ≈ y → x ≤ y)
  (chain : ∀ {x y z} → x ≤ y → y ≤ z → x ≤ z)
  (anti : ∀ {x y} → x ≤ y → y ≤ x → x ≈ y)
  (mono : ∀ {x y u v} → x ≤ y → u ≤ v → (x + u) ≤ (y + v)) where

open import Data.Nat.Base as N using (ℕ; suc; _∸_)
open import Data.Fin.Base using (Fin; toℕ)
open import Data.List.Base using (length; _∷_)
open import Data.List.Properties using (length-map)
import Relation.Binary.PropositionalEquality as E
open import Algebra.Properties.Semiring.Exp semiring using (_^_)
open import Algebra.Properties.Semiring.Mult semiring using (_×_; ×-cong)
open import Algebra.Properties.CommutativeSemiring.Binomial V using (binomialTerm)
open import Tensor.Finite K using (Tensor)
open import Tensor.Legwise using (Zip; end; leg; module Ops)
open Ops K using (direct; power)
open import Arithmetic.CopyRestriction K using (⟨_⟩⊗_)
open import Arithmetic.FermionBasis using (choose; choose≡C)
open import Arithmetic.GroupedWordProjection K using (block; blockZip; grouped-word-projection)
open import Arithmetic.NormalizedPrice K V _≤_ using (Normalized; module Laws)
open import Arithmetic.LinearOverhead +-commutativeMonoid _≤_ ref chain mono using (Archimedean)
open import Arithmetic.PowerComparison V _≤_ ref chain mono using (remove)
import Data.Nat.Properties as NP
open import Arithmetic.LargestGroup V _≤_ (ref refl) chain ref mono using (binomial-bound)

private
  left-length : ∀ {op ds es fs} → Zip op ds es fs → length fs E.≡ length ds
  left-length end = E.refl
  left-length (leg z) = E.cong suc (left-length z)

  right-length : ∀ {op ds es fs} → Zip op ds es fs → length es E.≡ length ds
  right-length end = E.refl
  right-length (leg z) = E.cong suc (right-length z)

module Bound {arity} (P : Normalized arity)
  {d e ds es fs} (z : Zip N._+_ ds es fs) (S : Tensor (d ∷ ds)) (T : Tensor (e ∷ es))
  (legs : length (d ∷ ds) E.≡ arity) where
  open Normalized P
  open Laws P anti

  private
    Z = leg {d = d} {e = e} z
    other = E.trans (right-length Z) legs
    combined = E.trans (left-length Z) legs
    pow = λ k → E.trans (length-map (N._^ k) (d ∷ ds)) legs

  block-price : ∀ a b → price (block Z S T a b) ≈ price S ^ a * price T ^ b
  block-price a b = trans (product (blockZip Z a b) (power S a) (power T b) (pow a))
    (*-cong (price-power S legs a) (price-power T other b))

  group-price : ∀ n (i : Fin (suc n)) → let k = toℕ i in
    price (⟨ choose n k ⟩⊗ block Z S T k (n ∸ k)) ≈ binomialTerm (price S) (price T) n i
  group-price n i = trans (price-copies (block Z S T k (n ∸ k))
    (E.trans (left-length (blockZip Z k (n ∸ k))) (pow k)) (choose n k))
    (×-cong (choose≡C n k) (block-price k (n ∸ k)))
    where k = toℕ i

  group-bound : ∀ n (i : Fin (suc n)) →
    binomialTerm (price S) (price T) n i ≤ (price (direct Z S T) ^ n)
  group-bound n i = chain (ref (sym (group-price n i)))
    (chain (restriction (E.trans (length-map (N._^ n) (d N.+ e ∷ fs)) combined)
      (grouped-word-projection z S T n (toℕ i)))
      (ref (price-power (direct Z S T) combined n)))

  lower : ∀ n → ((price S + price T) ^ n) ≤ (suc n × (price (direct Z S T) ^ n))
  lower n = binomial-bound n (price S) (price T) _ (group-bound n)

  -- Includes zero summands. In particular no positive lower bound on
  -- the price of either summand is required.
  superadditive : Archimedean →
    (∀ a b n → 1 N.≤ n → (a ^ n) ≤ (b ^ n) → a ≤ b) →
    (price S + price T) ≤ price (direct Z S T)
  superadditive arch reflect = remove arch reflect 1 1 (price S + price T)
    (price (direct Z S T)) pos estimate
    where
    pos : ∀ n → 0# ≤ (price (direct Z S T) ^ n)
    pos n = chain (nonnegative ref chain (power (direct Z S T) n)
      (E.trans (length-map (N._^ n) (d N.+ e ∷ fs)) combined))
      (ref (price-power (direct Z S T) combined n))

    estimate : ∀ n → ((price S + price T) ^ n) ≤
      ((suc (n N.* 1) N.^ 1) × (price (direct Z S T) ^ n))
    estimate n = E.subst (λ t → ((price S + price T) ^ n) ≤ (t × (price (direct Z S T) ^ n)))
      (E.sym (E.trans (NP.^-identityʳ (suc (n N.* 1))) (E.cong suc (NP.*-identityʳ n)))) (lower n)
