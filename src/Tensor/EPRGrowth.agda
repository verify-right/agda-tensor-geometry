{-# OPTIONS --safe --without-K #-}
-- Growth law for a family of EPR tensors without grouping.
--
-- Let E n be the EPR tensor of size n on a fixed pair of legs (i, j) (Chen–Yuan, §3).  The growth law
-- needed by `Tensor.CutGrowth.Growth.cut-growth` is  θ^b ≤ F (E n)  whenever 2^b ≤ n.  It follows from
-- three properties of the family alone, with no grouping lemma (3.7, 3.8):
--   E m ⊠ E n ≈ E (m·n),   m ≤ n ⇒ E m ≲ E n,   E 1 ≈ ⟨1⟩.
-- These are exactly the laws of a `RestrictionAlgebra` with E in place of the diagonal ⟨_⟩.  So the
-- family re-bases the algebra, a spectrum of the original algebra is a spectrum of the re-based one,
-- and `Spectrum.growth` applies:  E 2 ^⊠ b ≈ E (2^b) ≲ E n.
-- The laws are hypotheses of this module; for a concrete tensor algebra they are the Kronecker and
-- injection computations on the two legs (i, j), which are not yet in the library.
module Tensor.EPRGrowth where

open import Data.Nat.Base using (ℕ; _*_; _^_; _≤_)
open import Relation.Binary.PropositionalEquality using (trans)
open import Tensor.RestrictionSpectrum

record EPRFamily (A : RestrictionAlgebra) : Set where
  open RestrictionAlgebra A
  field
    E        : ℕ → Tensor
    E-mono   : ∀ {m n} → m ≤ n → E m ≲ E n
    E-mul    : ∀ m n → (E m ⊠ E n) ≲ E (m * n)
    E-mul⁻   : ∀ m n → E (m * n) ≲ (E m ⊠ E n)
    E-one    : E 1 ≲ ⟨ 1 ⟩
    E-one⁻   : ⟨ 1 ⟩ ≲ E 1

  -- The algebra with E as its diagonal.
  rebase : RestrictionAlgebra
  rebase = record
    { Tensor = Tensor ; _≲_ = _≲_ ; ≲-refl = ≲-refl ; ≲-trans = ≲-trans
    ; ⟨_⟩ = E ; _⊠_ = _⊠_ ; unit-mono = E-mono ; unit-mul = E-mul ; unit-mul⁻ = E-mul⁻
    ; ⊠-mono = ⊠-mono }

module _ {A : RestrictionAlgebra} {M : OrderedMonoid} (S : Spectrum A M) (P : EPRFamily A) where
  open RestrictionAlgebra A
  open OrderedMonoid M
  open Spectrum S
  open EPRFamily P

  -- A spectrum of A is a spectrum of the re-based algebra: only F (E 1) = 𝟏 is new.
  rebase-spectrum : Spectrum rebase M
  rebase-spectrum = record
    { F = F ; F-mono = F-mono ; F-mul = F-mul
    ; F-one = trans (F-cong E-one E-one⁻) F-one }

  -- Growth law for EPR tensors: θ ≤ F (E 2) gives θ^b ≤ F (E n) whenever 2^b ≤ n.
  epr-growth : ∀ {θ} → θ ≤ᵥ F (E 2) → ∀ {b n} → 2 ^ b ≤ n → θ ^ᵥ b ≤ᵥ F (E n)
  epr-growth = Spectrum.growth rebase-spectrum
