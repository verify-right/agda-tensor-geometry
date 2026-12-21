{-# OPTIONS --safe --without-K #-}
-- The centre polynomial of one square, as a sum of monomials in ε.
--
-- For a weight on Q × Q with a supplied entrywise inverse, and for ring
-- elements ℓ and m,
--   O = Σ_{g,g′}  c⁻¹(g,g′) · ℓ^g · m^{g′} · ε^{g² + g′²}.
-- The polynomial is the sum of these monomials in the list representation of
-- R[ε], lowest degree first. The coefficient of ε^d is the same sum restricted
-- to the pairs whose degree is d. Every degree above 2(q ∸ 1)² vanishes,
-- since each Fin q label is at most q ∸ 1.
--
-- Multiplying a coefficient back by the weight entry clears the reciprocal.
-- The hypothesis is the entrywise equation entry · inverse ≈ 1. No matrix
-- inverse is used, and the nodes are not required to come from a Vandermonde
-- matrix.
--
-- Eto, Theorem 7.8, the centre map O.
-- https://hexagonmath.org/pdf/2612.04265v1#page=33
-- The polynomial is the standard one of Lang, Algebra, GTM 211, Chapter IV, §1.
open import Algebra.Bundles using (CommutativeRing)
module Arithmetic.SquareCentrePolynomial {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R hiding (zero)
open import Algebra.Properties.Semiring.Exp semiring using (_^_)
open import Data.List.Base using ([] ; _∷_)
open import Data.Nat.Base using (ℕ; zero; suc)
import Data.Nat.Base as N
open import Data.Nat.Properties using (_≟_)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin; toℕ) renaming (zero to fzero; suc to fsuc)
open import Data.Fin.Properties using (toℕ≤pred[n])
open import Data.Product.Base using (_×_; _,_)
open import Data.Empty using (⊥-elim)
open import Function.Base using (_∘_)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no)
import Relation.Binary.PropositionalEquality as PE
open import Matrix.Base semiring using (sum; sum-cong-≋; sum-zero)
open import Polynomial.ListRing R using (Poly; coeff; _+ₚ_; coeff-+)
open import Polynomial.UnitNodeVanishing R using (Lt)
open import Arithmetic.SquareWeights R using (Weight; entry; inverse; *-inverse)

maxDegree : ℕ → ℕ
maxDegree q = 2 N.* ((q N.∸ 1) N.^ 2)

private
  square : ∀ x → x N.^ 2 PE.≡ x N.* x
  square x = PE.cong (x N.*_) (NP.*-identityʳ x)

  two : ∀ x → x N.+ x PE.≡ 2 N.* x
  two x = PE.cong (x N.+_) (PE.sym (NP.+-identityʳ x))

  leg : ∀ {q} (g : Fin q) → toℕ g N.^ 2 N.≤ (q N.∸ 1) N.^ 2
  leg {q} g = NP.≤-trans (NP.≤-reflexive (square (toℕ g)))
    (NP.≤-trans (NP.*-mono-≤ (toℕ≤pred[n] g) (toℕ≤pred[n] g))
      (NP.≤-reflexive (PE.sym (square (q N.∸ 1)))))

-- g² + g′² ≤ 2(q ∸ 1)².
support : ∀ {q} (g g′ : Fin q) → toℕ g N.^ 2 N.+ toℕ g′ N.^ 2 N.≤ maxDegree q
support {q} g g′ = NP.≤-trans (NP.+-mono-≤ (leg g) (leg g′))
  (NP.≤-reflexive (two ((q N.∸ 1) N.^ 2)))

-- The monomial a · ε^k.
monomial : Carrier → ℕ → Poly
monomial a zero    = a ∷ []
monomial a (suc k) = 0# ∷ monomial a k

monomial-hit : ∀ a k → coeff (monomial a k) k ≈ a
monomial-hit a zero    = refl
monomial-hit a (suc k) = monomial-hit a k

monomial-miss : ∀ a k n → n PE.≢ k → coeff (monomial a k) n ≈ 0#
monomial-miss a zero    zero    ne = ⊥-elim (ne PE.refl)
monomial-miss a zero    (suc n) ne = refl
monomial-miss a (suc k) zero    ne = refl
monomial-miss a (suc k) (suc n) ne = monomial-miss a k n (λ eq → ne (PE.cong suc eq))

private
  monomial-at : ∀ a k n → n PE.≡ k → coeff (monomial a k) n ≈ a
  monomial-at a k n eq =
    trans (reflexive (PE.cong (λ i → coeff (monomial a k) i) eq)) (monomial-hit a k)

  psum : ∀ {n} → (Fin n → Poly) → Poly
  psum {zero}  f = []
  psum {suc n} f = f fzero +ₚ psum (f ∘ fsuc)

  coeff-psum : ∀ {n} (f : Fin n → Poly) i → coeff (psum f) i ≈ sum (λ j → coeff (f j) i)
  coeff-psum {zero}  f i = refl
  coeff-psum {suc n} f i =
    trans (coeff-+ (f fzero) (psum (f ∘ fsuc)) i)
          (+-cong refl (coeff-psum (f ∘ fsuc) i))

module Centre {q : ℕ} (w : Weight (Fin q × Fin q)) (ℓ m : Carrier) where

  deg : Fin q → Fin q → ℕ
  deg g g′ = toℕ g N.^ 2 N.+ toℕ g′ N.^ 2

  -- c⁻¹(g,g′) · ℓ^g · m^{g′}.
  amplitude : Fin q → Fin q → Carrier
  amplitude g g′ = inverse w (g , g′) * (ℓ ^ toℕ g) * (m ^ toℕ g′)

  -- The same product with the reciprocal cancelled.
  cleared : ∀ g g′ → entry w (g , g′) * amplitude g g′ ≈ (ℓ ^ toℕ g) * (m ^ toℕ g′)
  cleared g g′ =
    trans (sym (*-assoc e (inv * lg) mg))
    (trans (*-cong (sym (*-assoc e inv lg)) refl)
    (trans (*-cong (*-cong (*-inverse w (g , g′)) refl) refl)
    (trans (*-cong (*-identityˡ lg) refl)
           refl)))
    where
    e   = entry w (g , g′)
    inv = inverse w (g , g′)
    lg  = ℓ ^ toℕ g
    mg  = m ^ toℕ g′

  private
    termPoly : Fin q → Fin q → Poly
    termPoly g g′ = monomial (amplitude g g′) (deg g g′)

    inner : Fin q → Poly
    inner g = psum (termPoly g)

  centrePoly : Poly
  centrePoly = psum inner

  -- Coefficient of ε^d coming from one pair: the amplitude, or zero.
  private
    choose : ∀ g g′ d → Dec (deg g g′ PE.≡ d) → Carrier
    choose g g′ d (yes _) = amplitude g g′
    choose g g′ d (no _)  = 0#

  term : Fin q → Fin q → ℕ → Carrier
  term g g′ d = choose g g′ d (deg g g′ ≟ d)

  private
    one : ∀ g g′ d → coeff (termPoly g g′) d ≈ term g g′ d
    one g g′ d = match (deg g g′ ≟ d)
      where
      match : (δ : Dec (deg g g′ PE.≡ d)) → coeff (termPoly g g′) d ≈ choose g g′ d δ
      match (yes eq) = monomial-at (amplitude g g′) (deg g g′) d (PE.sym eq)
      match (no ne)  = monomial-miss (amplitude g g′) (deg g g′) d (λ d≡ → ne (PE.sym d≡))

    coeff-inner : ∀ g d → coeff (inner g) d ≈ sum (λ g′ → coeff (termPoly g g′) d)
    coeff-inner g d = coeff-psum (termPoly g) d

  -- Coefficient of ε^d in the centre polynomial.
  coefficient : ∀ d → coeff centrePoly d ≈ sum (λ g → sum (λ g′ → term g g′ d))
  coefficient d =
    trans (coeff-psum inner d)
      (sum-cong-≋ (λ g → trans (coeff-inner g d) (sum-cong-≋ (λ g′ → one g g′ d))))

  private
    term-zero : ∀ {d} → maxDegree q N.< d → ∀ g g′ → term g g′ d ≈ 0#
    term-zero {d} lt g g′ = gone (deg g g′ ≟ d)
      where
      gone : (δ : Dec (deg g g′ PE.≡ d)) → choose g g′ d δ ≈ 0#
      gone (no _)   = refl
      gone (yes eq) = ⊥-elim (NP.<⇒≢ (NP.≤-<-trans (support g g′) lt) eq)

  -- Every coefficient strictly above 2(q ∸ 1)² is zero.
  vanishes : ∀ d → maxDegree q N.< d → coeff centrePoly d ≈ 0#
  vanishes d lt =
    trans (coefficient d)
    (trans (sum-cong-≋ (λ g →
            trans (sum-cong-≋ (λ g′ → term-zero lt g g′)) (sum-zero q)))
          (sum-zero q))

  degree-bound : Lt (suc (maxDegree q)) centrePoly
  degree-bound i le = vanishes i le
