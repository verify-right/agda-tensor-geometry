{-# OPTIONS --safe --without-K #-}
-- From a root certificate to a catalyst.  Suppose the premises are comparisons  bⱼ ≲ aⱼ  (elements of a
-- Strassen preordered commutative semiring, evaluations of the cleared premise sides), with natural
-- multipliers hⱼ (evaluations of coefficientwise natural polynomials).  If the polynomial identity
--     H·U + Σ hⱼ·bⱼ = H·V + d + Σ hⱼ·aⱼ        (an equation of evaluations, no subtraction)
-- holds, then  H·V + Z + d ≲ H·U + Z  with Z = Σ hⱼ·bⱼ, and `Algebra.PolyCertBuffer` yields
-- the catalyst K = n·H + z with 1 ≲ K and V·K ≲ U·K.
-- Source: HANDOFF-CODEX-HARD-PROBLEMS.md, "P3 extension" (turn the root certificate into a restriction).
module Algebra.PolyCertRoot where

open import Algebra.Bundles using (CommutativeSemiring)
open import Algebra.StrassenPreorder using (natCast; IsStrassenPreorder)
open import Algebra.PolyCertBuffer using (catalyst; catalyst-works; catalyst-lower)
open import Level using (_⊔_)
open import Relation.Binary.Core using (Rel)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.List.Base using (List; []; _∷_; foldr)

module _ {c ℓ ℓ′} (R : CommutativeSemiring c ℓ) {_≲_ : Rel (CommutativeSemiring.Carrier R) ℓ′}
         (S : IsStrassenPreorder R _≲_)
         (zero-least : ∀ a → CommutativeSemiring.0# R ≲ a) where
  open CommutativeSemiring R
  open IsStrassenPreorder S
  private nat = natCast R

  -- a premise  b ≲ a  with multiplier h
  record Premise : Set (c ⊔ ℓ′) where
    constructor prem
    field
      mult : Carrier
      lhs rhs : Carrier   -- the premise  rhs ≲ lhs  (A ≳ B)
      holds : rhs ≲ lhs

  sumLhs sumRhs : List Premise → Carrier
  sumLhs = foldr (λ p s → Premise.mult p * Premise.lhs p + s) 0#
  sumRhs = foldr (λ p s → Premise.mult p * Premise.rhs p + s) 0#

  sum-mono : ∀ ps → sumRhs ps ≲ sumLhs ps
  sum-mono [] = ≲-refl
  sum-mono (p ∷ ps) = add-mono (mul-mono ≲-refl (Premise.holds p)) (sum-mono ps)

  -- the certificate of the buffer lemma from a polynomial identity of evaluations
  cert-from-identity : ∀ (H U V : Carrier) (d : ℕ) (ps : List Premise) →
    (H * U + sumRhs ps) ≈ ((H * V + nat d) + sumLhs ps) →
    ((H * V + sumRhs ps) + nat d) ≲ (H * U + sumRhs ps)
  cert-from-identity H U V d ps eq =
    ≲-trans (≲-reflexive (trans (+-assoc (H * V) (sumRhs ps) (nat d))
                           (trans (+-cong refl (+-comm (sumRhs ps) (nat d)))
                                  (sym (+-assoc (H * V) (nat d) (sumRhs ps))))))
      (≲-trans (add-mono (≲-refl {H * V + nat d}) (sum-mono ps))
               (≲-reflexive (sym eq)))

  -- The catalyst K = n·H + z of the root certificate satisfies 1 ≲ K and V·K ≲ U·K.
  module _ (H U V : Carrier) (d′ z v : ℕ) (ps : List Premise)
           (U≥1 : 1# ≲ U) (Z≤z : sumRhs ps ≲ nat z) (V≤v : V ≲ nat v)
           (eq : (H * U + sumRhs ps) ≈ ((H * V + nat (suc d′)) + sumLhs ps)) where

    root-catalyst : Carrier
    root-catalyst = catalyst R S zero-least H U V (sumRhs ps) z v d′ U≥1 Z≤z V≤v
                      (cert-from-identity H U V (suc d′) ps eq)

    root-catalyst-works : (V * root-catalyst) ≲ (U * root-catalyst)
    root-catalyst-works = catalyst-works R S zero-least H U V (sumRhs ps) z v d′ U≥1 Z≤z V≤v
                      (cert-from-identity H U V (suc d′) ps eq)

    root-catalyst-lower : 1 ℕ.≤ z → 1# ≲ root-catalyst
    root-catalyst-lower = catalyst-lower R S zero-least H U V (sumRhs ps) z v d′ U≥1 Z≤z V≤v
                      (cert-from-identity H U V (suc d′) ps eq)
