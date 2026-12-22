{-# OPTIONS --safe --without-K #-}
-- One packed centre index, selected by four node deltas.
--
-- A centre index o : Fin (L · L) decodes by remQuot {L} L, outer component
-- first: ℓ-part and m-part, as in Arithmetic.SquareSupplyTensor.At. combine
-- is the inverse. For F : Fin (L · L) → Carrier and node labels ℓ, ℓ′, m, m′,
--   selected F ℓ ℓ′ m m′ =
--     Σ_o F(o) · ((δ(ℓ, ℓ-part o) · δ(ℓ′, ℓ-part o)) · (δ(m, m-part o) · δ(m′, m-part o))),
-- where δ is Matrix.Base.I.
--
-- `agreed`: ℓ ≡ ℓ′ and m ≡ m′ give selected F ℓ ℓ′ m m′ ≈ F (combine ℓ m).
-- `differ`: ℓ ≢ ℓ′ or m ≢ m′ gives selected F ℓ ℓ′ m m′ ≈ 0#.
-- A mismatched pair is zero at every centre index by
-- SquareSupplyNodeOff.node-pair-off, and a sum of zeros is zero.
-- The matched sum splits by Matrix.Kronecker.sum-combine. Each squared
-- diagonal collapses by Matrix.Base.delta-left. The semiring is commutative,
-- so F(o) commutes past the deltas.
--
-- This is the centre-leg selection in T. Eto, *The Integers We Thought We Knew*,
-- v1, Theorem 7.8 ("The values of T_C"),
-- https://hexagonmath.org/pdf/2612.04265v1#page=33 .
-- SquareWireSupply.select remains the unpacked four-wire contraction.
open import Algebra.Bundles using (CommutativeSemiring)
module Arithmetic.SquareCentreSelect {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R
open import Data.Nat.Base using () renaming (_*_ to _×ₙ_)
open import Data.Fin.Base using (Fin; combine; remQuot)
open import Data.Fin.Properties using (remQuot-combine)
open import Data.Product.Base using (_×_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
import Relation.Binary.PropositionalEquality as Eq
open Eq using (_≡_; _≢_) renaming (refl to ≡-refl)
open import Matrix.Kronecker R using (sum-combine)
open import Matrix.Base semiring
  using (I; sum; sum-cong-≋; sum-zero; delta-left; *-distribˡ-sum)
open import Arithmetic.SquareStar semiring using (I-diag)
open import Arithmetic.SquareSupplyNodeOff semiring using (node-pair-off)

-- Outer and inner components of a packed centre index.
ℓ-part : ∀ {L} → Fin (L ×ₙ L) → Fin L
ℓ-part {L} o = proj₁ (remQuot {L} L o)

m-part : ∀ {L} → Fin (L ×ₙ L) → Fin L
m-part {L} o = proj₂ (remQuot {L} L o)

selected : ∀ {L} (F : Fin (L ×ₙ L) → Carrier) (ℓ ℓ′ m m′ : Fin L) → Carrier
selected F ℓ ℓ′ m m′ =
  sum (λ o → F o * ((I ℓ (ℓ-part o) * I ℓ′ (ℓ-part o)) * (I m (m-part o) * I m′ (m-part o))))

-- Σ_j (δ(a,j) · δ(a,j)) · g j ≈ δ(a,a) · g a, by one delta-left.
private
  square-left : ∀ {n} (a : Fin n) (g : Fin n → Carrier) →
    sum (λ j → (I a j * I a j) * g j) ≈ I a a * g a
  square-left {n} a g =
    trans (sum-cong-≋ {n} (λ j → *-assoc (I a j) (I a j) (g j)))
          (delta-left a (λ j → I a j * g j))

-- Both node pairs agree, so the sum is the entry at combine ℓ m.
agreed : ∀ {L} (F : Fin (L ×ₙ L) → Carrier) {ℓ ℓ′ m m′ : Fin L} →
  ℓ ≡ ℓ′ → m ≡ m′ → selected F ℓ ℓ′ m m′ ≈ F (combine ℓ m)
agreed {L} F {ℓ} {m = m} ≡-refl ≡-refl =
  trans (sum-combine L {L} term)
  (trans (sum-cong-≋ {L} (λ i →
           trans (sum-cong-≋ {L} (λ j → decoded i j))
                 (inner i)))
        outer)
  where
  term : Fin (L ×ₙ L) → Carrier
  term o = F o * ((I ℓ (ℓ-part o) * I ℓ (ℓ-part o)) * (I m (m-part o) * I m (m-part o)))

  decoded : ∀ i j → term (combine i j) ≈
    (I ℓ i * I ℓ i) * ((I m j * I m j) * F (combine i j))
  decoded i j =
    trans (reflexive (Eq.cong
      (λ (p : Fin L × Fin L) →
         F (combine i j) *
         ((I ℓ (proj₁ p) * I ℓ (proj₁ p)) * (I m (proj₂ p) * I m (proj₂ p))))
      (remQuot-combine {n = L} {k = L} i j)))
    (trans (*-comm (F (combine i j)) ((I ℓ i * I ℓ i) * (I m j * I m j)))
           (*-assoc (I ℓ i * I ℓ i) (I m j * I m j) (F (combine i j))))

  inner : ∀ i →
    sum (λ j → (I ℓ i * I ℓ i) * ((I m j * I m j) * F (combine i j))) ≈
    (I ℓ i * I ℓ i) * (I m m * F (combine i m))
  inner i =
    trans (sym (*-distribˡ-sum {L} (I ℓ i * I ℓ i)
            (λ j → (I m j * I m j) * F (combine i j))))
          (*-congˡ (square-left m (λ j → F (combine i j))))

  outer :
    sum (λ i → (I ℓ i * I ℓ i) * (I m m * F (combine i m))) ≈ F (combine ℓ m)
  outer =
    trans (square-left ℓ (λ i → I m m * F (combine i m)))
          (trans (*-cong (I-diag ℓ) (trans (*-cong (I-diag m) refl) (*-identityˡ _)))
                 (*-identityˡ _))

-- Either node pair differs: every summand has a zero factor.
differ : ∀ {L} (F : Fin (L ×ₙ L) → Carrier) {ℓ ℓ′ m m′ : Fin L} →
  ℓ ≢ ℓ′ ⊎ m ≢ m′ → selected F ℓ ℓ′ m m′ ≈ 0#
differ {L} F {ℓ} {ℓ′} (inj₁ ℓ≢) =
  trans (sum-cong-≋ {L ×ₙ L} (λ o →
    trans (*-cong refl (trans (*-cong (node-pair-off ℓ≢ (ℓ-part o)) refl) (zeroˡ _)))
          (zeroʳ _)))
        (sum-zero (L ×ₙ L))
differ {L} F (inj₂ m≢) =
  trans (sum-cong-≋ {L ×ₙ L} (λ o →
    trans (*-cong refl (trans (*-cong refl (node-pair-off m≢ (m-part o))) (zeroʳ _)))
          (zeroʳ _)))
        (sum-zero (L ×ₙ L))
