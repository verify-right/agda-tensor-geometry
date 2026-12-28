{-# OPTIONS --safe --without-K #-}
-- Implied bounds for spectra: a finite certificate calculus, its soundness, and duality as a hypothesis.
--
-- Setting (`Tensor.RestrictionSpectrum`): tensors with restriction ≲ and product ⊠, and a spectrum F with
-- values in an ordered monoid V. A *given bound* is a pair (a, x) with F a ≤ x; a set U of them is the
-- *given bounds*, and F *obeys* U if F a ≤ x on U. A *certificate* for (a, x) from U is built by
--
--   given    (a, x) ∈ U                      ⇒ (a, x)
--   unit                                     ⇒ (⟨1⟩, 𝟏)
--   mul      (a, x), (b, y)                  ⇒ (a ⊠ b, x · y)
--   weaken   a ≲ b, y ≤ x, (b, y)            ⇒ (a, x)
--
-- Results:
--   sound            every spectrum that obeys U satisfies F a ≤ x for each certified (a, x).
--   triangle         bounds x, y for wires p→q, q→r give x · y for the wire p→r, given wire p r ≲ wire p q ⊠ wire q r.
--   duality-iff      with `Duality U` (the converse, a hypothesis here), (a, x) is certified iff F a ≤ x for all
--                    spectra F obeying U.
--
-- `Duality` below omits the root rule, the finiteness hypothesis and the strict inequality of the source theorem;
-- the faithful form is `Tensor.RootBoundCertificate.StrictDuality`.
-- Counterpart of the easy direction of the implication relation `(a, x) ≼ U` in `New/Seed/Tensor/Duality.lean`
-- (`Tensor.isAsympRestriction_mono`, `isAsympRestriction_of_mem`, and the `add` constructor for ⊠). There `≼` is
-- asymptotic and the bounds are real numbers x with exp x; here the bounds lie in an ordered monoid, and
-- the asymptotic comparison (powers a ⊗^n, roots of x) is not included. The converse of `sound` is the duality theorem
-- `rel_of_forall_lt` (Fritz, arXiv:2003.13835, Thms 7.15 and 7.17; Strassen 1988). Its proof uses compactness
-- (Hahn–Banach by minimal sublinear functionals) and is not constructive; it is not proved here.
open import Tensor.RestrictionSpectrum using (RestrictionAlgebra; OrderedMonoid)
module Tensor.BoundCertificate (A : RestrictionAlgebra) (M : OrderedMonoid) where

open import Data.Nat.Base using (ℕ; suc)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst)
open import Function.Base using (_∘_)
import Tensor.RestrictionSpectrum as RS
open RS.RestrictionAlgebra A
open RS.OrderedMonoid M

Bound : Set
Bound = Tensor × V

-- Given bounds: any predicate on bounds.
module _ (U : Bound → Set) where

  -- The spectrum F obeys U.
  Obeys : (F : Tensor → V) → Set
  Obeys F = ∀ {a x} → U (a , x) → F a ≤ᵥ x

  data Certificate : Tensor → V → Set where
    given  : ∀ {a x} → U (a , x) → Certificate a x
    unit   : Certificate ⟨ 1 ⟩ 𝟏
    mul    : ∀ {a b x y} → Certificate a x → Certificate b y → Certificate (a ⊠ b) (x · y)
    weaken : ∀ {a b x y} → a ≲ b → y ≤ᵥ x → Certificate b y → Certificate a x

  -- Soundness: every spectrum that obeys the given bounds obeys every certified bound.
  sound : (S : RS.Spectrum A M) → Obeys (RS.Spectrum.F S) → ∀ {a x} → Certificate a x → RS.Spectrum.F S a ≤ᵥ x
  sound S obeys (given u) = obeys u
  sound S obeys unit = ≤ᵥ-of-≡ (RS.Spectrum.F-one S)
    where ≤ᵥ-of-≡ : ∀ {x y} → x ≡ y → x ≤ᵥ y
          ≤ᵥ-of-≡ refl = ≤-refl
  sound S obeys (mul c d) = subst (_≤ᵥ _) (P.sym (RS.Spectrum.F-mul S _ _)) (·-mono (sound S obeys c) (sound S obeys d))
    where import Relation.Binary.PropositionalEquality as P
  sound S obeys (weaken a≲b y≤x c) = ≤-trans (RS.Spectrum.F-mono S a≲b) (≤-trans (sound S obeys c) y≤x)

  -- Duality as a hypothesis: every bound that holds for all spectra obeying U is certified.
  Duality : Set
  Duality = ∀ a x → (∀ (S : RS.Spectrum A M) → Obeys (RS.Spectrum.F S) → RS.Spectrum.F S a ≤ᵥ x) → Certificate a x

  duality-iff : Duality → ∀ a x →
    (Certificate a x → ∀ S → Obeys (RS.Spectrum.F S) → RS.Spectrum.F S a ≤ᵥ x) ×
    ((∀ S → Obeys (RS.Spectrum.F S) → RS.Spectrum.F S a ≤ᵥ x) → Certificate a x)
  duality-iff d a x = (λ c S o → sound S o c) , d a x

  -- Wires: bounds for p→q and q→r give a bound for p→r (the triangle).
  triangle : {P : Set} (wire : P → P → Tensor) → ∀ {p q r : P} {x y} →
    wire p r ≲ (wire p q ⊠ wire q r) → Certificate (wire p q) x → Certificate (wire q r) y →
    Certificate (wire p r) (x · y)
  triangle wire tri c d = weaken tri ≤-refl (mul c d)
