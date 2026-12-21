{-# OPTIONS --safe --without-K #-}
-- Eto, The Integers We Thought We Knew, Theorem 3.5(a).
-- https://hexagonmath.org/pdf/2612.04265v1#page=10
-- Padding must be a restriction FROM the group. Projecting the group
-- from the power, as in the lower bound, would reverse the inequality.
open import Algebra.Bundles using (CommutativeSemiring)
module Arithmetic.WordPriceUpper {c e p r o} (K : CommutativeSemiring c e)
  (V : CommutativeSemiring p r)
  (let open CommutativeSemiring V hiding (zero))
  (_≤_ : Carrier → Carrier → Set o)
  (ref : ∀ {x y} → x ≈ y → x ≤ y)
  (chain : ∀ {x y z} → x ≤ y → y ≤ z → x ≤ z)
  (anti : ∀ {x y} → x ≤ y → y ≤ x → x ≈ y)
  (mono : ∀ {x y u v} → x ≤ y → u ≤ v → (x + u) ≤ (y + v)) where

open import Data.Nat.Base as N using (ℕ; suc; _∸_)
open import Data.Fin.Base using (Fin; toℕ)
open import Data.List.Base using (map; length; _∷_)
open import Data.List.Properties using (length-map)
import Relation.Binary.PropositionalEquality as E
open import Algebra.Properties.Semiring.Exp semiring using (_^_)
open import Algebra.Properties.Semiring.Mult semiring using (_×_; ×-cong)
open import Algebra.Properties.CommutativeSemiring.Binomial V using (binomialTerm; theorem)
open import Tensor.Finite K using (Tensor)
open import Tensor.Legwise using (Zip; end; leg; module Ops)
open Ops K using (direct; power)
open import Arithmetic.CopyRestriction K using (⟨_⟩⊗_)
open import Arithmetic.FermionBasis using (choose; choose≡C)
open import Arithmetic.GroupedWordProjection K using (blockShape; block; blockZip; grouped-word-projection)
open import Arithmetic.NormalizedPrice K V _≤_ using (Normalized; module Laws)
open import Arithmetic.LinearOverhead +-commutativeMonoid _≤_ ref chain mono using (Archimedean)
open import Arithmetic.PowerComparison V _≤_ ref chain mono using (remove)
open import Data.Nat.Base using (zero)
open import Data.Fin.Base as F using ()
import Data.Nat.Properties as D
open import Tensor.Restriction K using (Restricts)
open import Arithmetic.NormalizedSum K V _≤_ ref chain anti mono using (module Binary)
open import Arithmetic.BalancedTensorSum K V _≤_ ref chain anti mono using (module Bounds)
open import Arithmetic.WordPriceLower K V _≤_ ref chain anti mono using (left-length; module Bound)
import Algebra.Properties.Semiring.Sum as Sum
private module Coef = CommutativeSemiring K
private module Scalars = Sum semiring

private
  positive : ∀ {m} (f : Fin m → Carrier) → (∀ i → 0# ≤ f i) → 0# ≤ Scalars.sum f
  positive {zero} f pos = ref refl
  positive {suc m} f pos = chain (ref (sym (+-identityˡ 0#)))
    (mono (pos F.zero) (positive (λ i → f (F.suc i)) (λ i → pos (F.suc i))))

  term : ∀ {m} (f : Fin m → Carrier) → (∀ i → 0# ≤ f i) → ∀ i → f i ≤ Scalars.sum f
  term f pos F.zero = chain (ref (sym (+-identityʳ _)))
    (mono (ref refl) (positive (λ i → f (F.suc i)) (λ i → pos (F.suc i))))
  term f pos (F.suc i) = chain (ref (sym (+-identityˡ _)))
    (mono (pos F.zero) (term (λ j → f (F.suc j)) (λ j → pos (F.suc j)) i))

module Upper {arity} (P : Normalized arity) (step : Binary.Step P)
  {d e ds es fs} (z : Zip N._+_ ds es fs) (S : Tensor (d ∷ ds)) (T : Tensor (e ∷ es))
  (legs : length (d ∷ ds) E.≡ arity) where
  open Normalized P
  open Laws P anti
  private
    module L = Bound P z S T legs
    Z = leg {d = d} {e = e} z
    combined = E.trans (left-length Z) legs
    shape = d N.+ e ∷ fs
    U = direct Z S T
    b = price S + price T
    terms = binomialTerm (price S) (price T)
    group = λ n k → ⟨ choose n k ⟩⊗ block Z S T k (n ∸ k)
    count = λ n k → E.trans (length-map (choose n k N.*_) (blockShape Z k (n ∸ k)))
      (E.trans (left-length (blockZip Z k (n ∸ k))) (E.trans (length-map (N._^ k) (d ∷ ds)) legs))
    pos : ∀ n i → 0# ≤ terms n i
    pos n i = chain (nonnegative ref chain (group n (toℕ i)) (count n (toℕ i))) (ref (L.group-price n i))
    power-pos : ∀ n → 0# ≤ (b ^ n)
    power-pos n = chain (positive (terms n) (pos n)) (ref (sym (theorem n _ _)))

  module Assembly
    (A : ∀ n → Fin (suc n) → Tensor (map (N._^ n) shape))
    (pad : ∀ n i → Restricts (group n (toℕ i)) (A n i))
    (assemble : ∀ n → Restricts (λ x → Sum.sum Coef.semiring (λ i → A n i x)) (power U n)) where

    upper : ∀ n → (price U ^ n) ≤ (suc (n N.* 2) × (b ^ n))
    upper n = chain (ref (sym (price-power U combined n)))
      (chain (restriction h (assemble n))
        (Bounds.balanced P step h _ (power-pos n) n (A n) each))
      where
      h = E.trans (length-map (N._^ n) shape) combined
      each : ∀ i → price (A n i) ≤ (b ^ n)
      each i = chain (restriction (count n (toℕ i)) (pad n i))
        (chain (ref (L.group-price n i))
          (chain (term (terms n) (pos n) i) (ref (sym (theorem n _ _)))))

    additive : Archimedean →
      (∀ a b n → 1 N.≤ n → (a ^ n) ≤ (b ^ n) → a ≤ b) →
      price U ≈ b
    additive arch reflect = anti (remove arch reflect 1 2 (price U) b power-pos
      (λ n → E.subst (λ t → (price U ^ n) ≤ (t × (b ^ n)))
        (E.sym (D.^-identityʳ (suc (n N.* 2)))) (upper n))) (L.superadditive arch reflect)
