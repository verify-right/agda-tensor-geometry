{-# OPTIONS --safe --without-K #-}
-- Eto, The Integers We Thought We Knew, Theorem 3.5(a).
-- https://hexagonmath.org/pdf/2612.04265v1#page=10
-- A fixed placement of positive width gives a normalized value R.
-- Its three laws below concern only shapes with the given leg count.
-- They include products with zero and the empty alphabet. No law for
-- direct sums, exponentials or division is needed in this interface.
open import Algebra.Bundles using (CommutativeSemiring)
module Arithmetic.NormalizedPrice {c e p r o} (K : CommutativeSemiring c e)
  (V : CommutativeSemiring p r)
  (let open CommutativeSemiring V hiding (zero))
  (_≤_ : Carrier → Carrier → Set o) where

open import Level using (_⊔_)
open import Data.Nat.Base as N using (ℕ; zero; suc)
open import Data.List.Base using ([]; _∷_; length; map)
open import Data.List.Properties using (length-map)
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
import Data.Fin.Base as F
import Relation.Binary.PropositionalEquality as E
open import Algebra.Properties.Semiring.Exp semiring using (_^_)
open import Algebra.Properties.Semiring.Mult semiring using (_×_; ×-homo-1; ×-assoc-*; ×-congʳ)
open import Tensor.Finite K using (Tensor; Shape; Index; Maps; []; _∷_; _≈ᵗ_)
open import Tensor.Zero K using (IsZero)
open import Tensor.Restriction K using (Restricts; restricts; restricts-refl; restricts-congʳ)
open import Tensor.Legwise using (Zip; power-step; module Ops)
open Ops K using (power; kron)
open import Tensor.Decomposition K using (value)
open import Arithmetic.CopyRestriction K using (unit; labels; copies; diagonal; unit-entry; ⟨_⟩⊗_)
private
  module S = CommutativeSemiring K

record Normalized (arity : ℕ) : Set (c ⊔ e ⊔ p ⊔ r ⊔ o) where
  field
    price : ∀ {ds} → Tensor ds → Carrier
    restriction : ∀ {ds es} {T : Tensor ds} {U : Tensor es} →
      length ds E.≡ arity → Restricts T U → price U ≤ price T
    product : ∀ {ds es fs} (z : Zip N._*_ ds es fs) (T : Tensor ds) (U : Tensor es) →
      length ds E.≡ arity → price (kron z T U) ≈ price T * price U
    shared : ∀ m ds → length ds E.≡ arity → price (unit m ds) ≈ m × 1#

private
  ones : ∀ ds (is : Index (labels 1 ds)) → value (diagonal ds F.zero) is S.≈ S.1#
  ones [] tt = S.refl
  ones (_ ∷ ds) (F.zero , is) = S.trans (S.*-identityˡ _) (ones ds is)

  origin : ∀ {ds} (T : Tensor ds) → unit 1 ds ≈ᵗ power T 0
  origin {[]} T tt = S.+-identityʳ _
  origin {d ∷ ds} T (F.zero , is) = S.trans (unit-entry {1} {d} {ds} F.zero is) (ones ds is)

  to-empty : ∀ ds → Maps (labels 0 ds) ds
  to-empty [] = []
  to-empty (_ ∷ ds) = (λ ()) ∷ to-empty ds

  from-empty : ∀ ds → Maps ds (labels 0 ds)
  from-empty [] = []
  from-empty (_ ∷ ds) = (λ _ ()) ∷ from-empty ds

module Laws {arity} (P : Normalized arity)
  (anti : ∀ {a b} → a ≤ b → b ≤ a → a ≈ b) where
  open Normalized P

  congruent : ∀ {ds} {T U : Tensor ds} → length ds E.≡ arity →
    T ≈ᵗ U → price T ≈ price U
  congruent {T = T} {U} h eq = anti
    (restriction h (restricts-congʳ (λ i → S.sym (eq i)) (restricts-refl U)))
    (restriction h (restricts-congʳ eq (restricts-refl T)))

  price-zero : ∀ {d ds} (T : Tensor (d ∷ ds)) → length (d ∷ ds) E.≡ arity →
    IsZero T → price T ≈ 0#
  price-zero {d} {ds} T h isZero = trans (anti
    (restriction (E.trans (length-map (λ _ → 0) shape) h)
      (restricts (from-empty shape) (λ { (i , is) → S.sym (isZero (i , is)) })))
    (restriction h (restricts (to-empty shape) (λ { (() , is) }))))
    (shared 0 shape h)
    where shape = d ∷ ds

  price-power : ∀ {ds} (T : Tensor ds) → length ds E.≡ arity →
    ∀ k → price (power T k) ≈ price T ^ k
  price-power {ds} T h zero = trans
    (sym (congruent (E.trans (length-map (λ _ → 1) ds) h) (origin T)))
    (trans (shared 1 ds h) (×-homo-1 1#))
  price-power {ds} T h (suc k) = trans (product (power-step ds k) T (power T k) h)
    (*-cong refl (price-power T h k))

  price-copies : ∀ {ds} (T : Tensor ds) → length ds E.≡ arity →
    ∀ m → price (⟨ m ⟩⊗ T) ≈ m × price T
  price-copies {ds} T h m = trans (product (copies m ds) (unit m ds) T
    (E.trans (length-map (λ _ → m) ds) h))
    (trans (*-cong (shared m ds h) refl)
      (trans (×-assoc-* m 1# (price T)) (×-congʳ m (*-identityˡ (price T)))))

  -- Projection onto the empty alphabet gives the zero lower bound.
  nonnegative : (∀ {x y} → x ≈ y → x ≤ y) →
    (∀ {x y z} → x ≤ y → y ≤ z → x ≤ z) →
    ∀ {d ds} (T : Tensor (d ∷ ds)) → length (d ∷ ds) E.≡ arity → 0# ≤ price T
  nonnegative ref chain {d} {ds} T h =
    chain (ref (sym (shared 0 (d ∷ ds) h)))
      (restriction h (restricts (to-empty (d ∷ ds)) (λ { (() , is) })))
