{-# OPTIONS --safe --without-K #-}
-- Implied bounds with roots, and the strict duality statement.
--
-- `Tensor.BoundCertificate` certifies a bound (a, x) from given bounds by unit, product and weakening. The
-- asymptotic implication `(a, x) ≼ U` of `New/Seed/Tensor/Duality.lean` also allows a root: if aⁿ has the
-- bound xⁿ then a has the bound x. Without this rule the converse of soundness fails already for U = {(b, x²)}
-- and a ⊠ a ≲ b: every spectrum gives F a ≤ x, and the rules without `root` cannot certify it.
--
-- Parameter `root-reflect`: the order of V reflects n-th powers, xⁿ ≤ yⁿ ⇒ x ≤ y, true for the additive
-- reals and for ℕ under multiplication, false for a monoid with torsion. It is used in `sound`.
--
-- Results:
--   sound            every spectrum that obeys U satisfies F a ≤ x for each certified (a, x).
--   StrictDuality    the statement of `rel_of_forall_lt` for this calculus, as a record of hypotheses:
--                    (finite) every tensor has some certified bound, and (strict) if F a < x for every
--                    spectrum that obeys U, then (a, x) is certified. The slack of the asymptotic `≼`
--                    (exp o(k) many terms, sums of bounds up to k x + o(k)) is why a strict inequality
--                    gives the bound x itself.
-- The proof of `rel_of_forall_lt` uses compactness and is not constructive; here it is not proved.
-- Source: New/Seed/Tensor/Duality.lean (`rel_of_forall_lt`, `isAsympRestriction_mono`); Fritz,
-- arXiv:2003.13835, Thms 7.15 and 7.17. The spectra of `Tensor.RestrictionSpectrum` are monotone for plain
-- restriction only. The functionals of the source must also be monotone for the asymptotic relation, which
-- excludes some of them (for example products of flattening ranks across crossing cuts, see
-- examples/python/product_of_cut_ranks_not_sum_bounded.py). So StrictDuality here is a different statement.
open import Tensor.RestrictionSpectrum using (RestrictionAlgebra; OrderedMonoid)
open import Data.Nat.Base using (ℕ; suc)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
module Tensor.RootBoundCertificate (A : RestrictionAlgebra) (M : OrderedMonoid)
  (open RestrictionAlgebra A) (open OrderedMonoid M)
  (root-reflect : ∀ n {x y} → x ^ᵥ suc n ≤ᵥ y ^ᵥ suc n → x ≤ᵥ y) where

open import Data.Product.Base using (_×_; _,_; Σ)
import Relation.Binary.PropositionalEquality as P
import Tensor.RestrictionSpectrum as RS

Bound : Set
Bound = Tensor × V

module _ (U : Bound → Set) where

  Obeys : (F : Tensor → V) → Set
  Obeys F = ∀ {a x} → U (a , x) → F a ≤ᵥ x

  data Certificate : Tensor → V → Set where
    given  : ∀ {a x} → U (a , x) → Certificate a x
    unit   : Certificate ⟨ 1 ⟩ 𝟏
    mul    : ∀ {a b x y} → Certificate a x → Certificate b y → Certificate (a ⊠ b) (x · y)
    weaken : ∀ {a b x y} → a ≲ b → y ≤ᵥ x → Certificate b y → Certificate a x
    root   : ∀ {a x} n → Certificate (a ⊗^ suc n) (x ^ᵥ suc n) → Certificate a x

  sound : (S : RS.Spectrum A M) → Obeys (RS.Spectrum.F S) → ∀ {a x} → Certificate a x → RS.Spectrum.F S a ≤ᵥ x
  sound S obeys (given u) = obeys u
  sound S obeys unit = ≡⇒≤ (RS.Spectrum.F-one S)
    where ≡⇒≤ : ∀ {x y} → x ≡ y → x ≤ᵥ y
          ≡⇒≤ refl = ≤-refl
  sound S obeys (mul c d) = P.subst (_≤ᵥ _) (P.sym (RS.Spectrum.F-mul S _ _)) (·-mono (sound S obeys c) (sound S obeys d))
  sound S obeys (weaken a≲b y≤x c) = ≤-trans (RS.Spectrum.F-mono S a≲b) (≤-trans (sound S obeys c) y≤x)
  sound S obeys (root n c) = root-reflect n (P.subst (_≤ᵥ _) (RS.Spectrum.F-⊗^ S _ (suc n)) (sound S obeys c))

  -- Strict duality, with the order `_<_` of the values as a parameter.
  record StrictDuality (_<_ : V → V → Set) : Set where
    field
      finite : ∀ a → Σ V (Certificate a)
      strict : ∀ a x → (∀ (S : RS.Spectrum A M) → Obeys (RS.Spectrum.F S) → RS.Spectrum.F S a < x) → Certificate a x

  -- Consequence: under StrictDuality a strict bound for all spectra obeying U is a certified bound, which is
  -- a bound for every spectrum obeying U (`sound`).
  strict-sound : ∀ {_<_} → StrictDuality _<_ → ∀ a x →
    (∀ S → Obeys (RS.Spectrum.F S) → RS.Spectrum.F S a < x) →
    ∀ S → Obeys (RS.Spectrum.F S) → RS.Spectrum.F S a ≤ᵥ x
  strict-sound d a x h S o = sound S o (StrictDuality.strict d a x h)
