{-# OPTIONS --safe --without-K #-}
-- Eto, Theorem 7.8, pp. 33–34. The five-leg leading relation transfers
-- from the weight matrix to the supplied rational matrix.
--
-- q = suc n. C is a matrix of nonzero rationals. The nodes and the
-- weight w are those of SquareRationalInputs. The weight matrix is
-- Mw h k = entry w (toℕ h, toℕ k), and entry-agrees says Mw h k ≡ C h k.
-- SquareSupplyTensor.S reads a matrix only through SquareStar.centre, at
-- the one entry indexed by the two outer labels, so S C and S Mw agree.
-- ListRing.const is the coefficient embedding of the action. Constant
-- polynomials and the five polynomial maps of w preserve the agreement.
-- Tensor.Coefficients.Leading.change transports SquareActionLead.At.leading.
--
-- T. Eto, *The Integers We Thought We Knew*, v1, Theorem 7.8,
-- pp. 33–34, https://hexagonmath.org/pdf/2612.04265v1#page=33 .
module Arithmetic.SquareRationalLead where

open import Algebra.Bundles using (CommutativeRing; Semiring)
open import Data.Fin.Base using (Fin)
open import Data.List.Base using (length)
open import Data.Nat.Base using (ℕ; suc)
open import Data.Product.Base using (_,_)
open import Data.Rational.Base using (ℚ; 0ℚ)
open import Data.Rational.Properties using (+-*-commutativeRing)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym)
open import Polynomial.ListRing +-*-commutativeRing
  using (polyRing; const; _≈ₚ_; cons-cong; ≈-refl)
open import Arithmetic.ListMapDegeneration +-*-commutativeRing using (laws)
open import Arithmetic.SquarePowerRestriction +-*-commutativeRing using (cutoff)
open import Arithmetic.SquareRationalInputs using (module Inputs)
import Tensor.Coefficients as Coefficients

private
  module K = CommutativeRing +-*-commutativeRing
  P = CommutativeRing.commutativeSemiring polyRing

open Semiring K.semiring using (*-congˡ; *-congʳ; _*_)
open import Matrix.Base K.semiring using (I)
open import Arithmetic.SquareStar K.semiring using () renaming (centre to star)
open import Arithmetic.SquarePairedTarget K.semiring using (U; output)
open import Arithmetic.SquareWireSupply K.semiring using (supply-entry)
open import Tensor.Index using (Index)
import Arithmetic.SquareSupplyTensor K.commutativeSemiring as Supply
import Arithmetic.SquareActionCollapse +-*-commutativeRing as Collapse
import Arithmetic.SquareActionLead +-*-commutativeRing as Proved
import Tensor.Finite P as F
open Coefficients.Leading K.commutativeSemiring P laws using (Lead; change)

module At (n : ℕ) (C : Fin (suc n) → Fin (suc n) → ℚ)
          (nz : ∀ i j → C i j ≢ 0ℚ) where
  open Inputs n C nz
    using (q; as; sep; centre; centre≡; enough; w; entry-agrees)
  open Collapse.At as sep n centre centre≡ enough w
    using (maps; S) renaming (C to Mw; action to weight-action)
  open Supply.At q (length as) using (primary; node; ℓ-part; m-part)
  module Y = Proved.At as sep n centre centre≡ enough w

  private
    -- star C h h′ k k′ uses the matrix only at C h k.
    centre-eq : (h h′ k k′ : Fin q) → star C h h′ k k′ ≡ star Mw h h′ k k′
    centre-eq h h′ k k′ =
      *-congˡ {x = I h h′} (*-congˡ {x = I k k′} (sym (entry-agrees h k)))

    same-entry : (h h′ k k′ : Fin q) (ℓ₁ ℓ′ m m′ ℓ₀ m₀ : Fin (length as)) →
      supply-entry C h h′ k k′ ℓ₁ ℓ′ m m′ ℓ₀ m₀ ≡
      supply-entry Mw h h′ k k′ ℓ₁ ℓ′ m m′ ℓ₀ m₀
    same-entry h h′ k k′ ℓ₁ ℓ′ m m′ ℓ₀ m₀ =
      *-congʳ {x = (I ℓ₁ ℓ₀ * I ℓ′ ℓ₀) * (I m m₀ * I m′ m₀)}
              (centre-eq h h′ k k′)

    supplies : ∀ x → S C x ≡ S Mw x
    supplies (a , a′ , b , b′ , o , tt) =
      same-entry (primary a) (primary a′) (primary b) (primary b′)
                 (node a) (node a′) (node b) (node b′)
                 (ℓ-part o) (m-part o)

    constants : ∀ x → const (S C x) ≈ₚ const (S Mw x)
    constants x = cons-cong (supplies x) ≈-refl

    actions : (ix : Index (output q)) →
      F.act maps (λ x → const (S C x)) ix ≈ₚ weight-action ix
    actions = F.act-cong (F.≋ᵐ-refl {As = maps}) constants

  action = F.act maps (λ x → const (S C x))

  leading : ∀ (ix : Index (output q)) →
            Lead (cutoff n) (action ix) (U {q} ix)
  leading ix = change (actions ix) refl (Y.leading ix)
