{-# OPTIONS --safe --without-K #-}
-- Polynomial block comparison from monomial rules, in an abstract commutative semiring.
--
-- Data: a commutative semiring R with a monotone preorder ≳ and a nonzero predicate NZ (closed under 1, *, + on
-- the left), elements X₁,…,X_n of NZ, finitely many rules a·X^p ≳ b·X^q with a nonzero (`Rule`), a polynomial
-- P = t₁ + ⋯ + t_s, and a target y.  For every count vector c of the multinomial expansion of Pⁿ, a
-- `TermChoice` records a monomial form  multinomial(c)·t^c ≈ a·X^u,  y ≈ b·X^v,  a multiplier certificate
-- for (u,v) (`Arithmetic.CatalyticMonomialComplete.catalytic-dichotomy` supplies it unless a separating point
-- exists), and the coefficient inequality  B·a^(m+1) ≳ A·b^(m+1)  for the product premise A·X^P ≳ B·X^Q of
-- that certificate.  Then
--   Pⁿ is catalytically above L·y,   L = |comps s n| ≤ (n+1)^s       (`polynomial-block`),
-- and `block-length` chooses n ≥ 1 for which L·R·(k+1)^n ≤ (k+2)^n whenever R ≤ (n+1)^t counts the
-- monomials of a second block (`Arithmetic.BlockTolerance.block-tolerance`).
-- The semiring of tensor classes with the restriction preorder is not yet instantiated; see ATG-BLOCKERS.md.
open import Algebra.Bundles using (CommutativeSemiring)
open import Relation.Binary.Core using (Rel)
open import Level using (_⊔_)
module Arithmetic.PolynomialBlockTheorem {c ℓ p} (R : CommutativeSemiring c ℓ)
  (_≳_ : Rel (CommutativeSemiring.Carrier R) p) where

open CommutativeSemiring R
open import Algebra.CatalyticOrder R _≳_
import Algebra.CatalyticSum
open import Algebra.MultinomialTheorem R using (comps; term; lsum; comps-length)
open import Algebra.Properties.Semiring.Exp semiring using (_^_)
import Algebra.CatalyticSumList
import Arithmetic.MonomialCatalyst R _≳_ as MC
open import Arithmetic.CatalyticMonomial using (Mono; MultiplierCert; Psum; Qsum) renaming (Rel to MRel)
open import Arithmetic.BlockTolerance using (block-tolerance)
import Arithmetic.PolynomialBlock R _≳_ as PB
open import Data.List.Base using (List; length; map)
open import Data.List.Relation.Unary.All as All using (All)
open import Data.Nat.Base as ℕ using (ℕ; suc; _≤_)
open import Data.Product.Base using (∃; _×_; _,_; proj₁; proj₂)
open import Data.Vec.Base using (Vec)
import Data.Vec.Relation.Unary.All as VAll
open import Relation.Binary.Reasoning.Setoid setoid

module _ (M : Monotone) (NZ : Carrier → Set (c ⊔ ℓ ⊔ p))
  (one : NZ 1#) (mul : ∀ {a b} → NZ a → NZ b → NZ (a * b))
  (add : ∀ {a b} → NZ a → NZ (a + b)) where

  open Monotone M
  open Nonzero M NZ one mul add
  open MC.Rule using ()

  cat-≈ : ∀ {x x′ y y′} → x′ ≈ x → y ≈ y′ → Cat x y → Cat x′ y′
  cat-≈ ex ey h = cat-trans (cat-of-≳ (incl ex)) (cat-trans h (cat-of-≳ (incl ey)))

  module _ {n} (X : Vec Carrier n) (nzX : VAll.All NZ X) (rules : List (MC.Rule M NZ one mul add X)) where



    -- The coefficient condition B·a^(m+1) ≳ A·b^(m+1) for the product premise (A,B) of a certificate.
    CoefOK : ∀ {u v} (C : MultiplierCert (map MC.Rule.rel rules) u v) → Carrier → Carrier → Set p
    CoefOK C a b = (proj₁ (proj₂ pp) * pow a m′) ≳ (proj₁ pp * pow b m′)
      where
      pp = MC.premise-product M NZ one mul add X nzX rules (MultiplierCert.terms C) (MultiplierCert.members C)
      m′ = suc (MultiplierCert.power-pred C)

    -- The monomial data for one term against the target y.
    record TermChoice (x y : Carrier) : Set (c ⊔ ℓ ⊔ p) where
      field
        u v : Mono n
        cert : MultiplierCert (map MC.Rule.rel rules) u v
        a b : Carrier
        nza : NZ a
        term-eq : x ≈ a * MC.monv X u
        target-eq : y ≈ b * MC.monv X v
        coef : CoefOK cert a b

    -- Per term: x is catalytically above y.
    cat-choice : ∀ {x y} → TermChoice x y → Cat x y
    cat-choice {x} {y} T = cat-≈ term-eq (sym target-eq)
      (Algebra.CatalyticSum.root R _≳_ M NZ one mul add (a * MC.monv X u) (b * MC.monv X v) (MultiplierCert.power-pred cert)
        (mul nza (MC.monv-nz M NZ one mul add X nzX u))
        (MC.power-comparison M NZ one mul add X nzX rules cert a b
          (proj₁ pp) (proj₁ (proj₂ pp)) (proj₁ (proj₂ (proj₂ pp))) (proj₂ (proj₂ (proj₂ pp))) coef))
      where
      open TermChoice T
      pp = MC.premise-product M NZ one mul add X nzX rules (MultiplierCert.terms cert) (MultiplierCert.members cert)

    -- Pⁿ is catalytically above L·y when every term of its multinomial expansion has a choice.
    polynomial-block : ∀ ts n {y} →
      All (λ c → TermChoice (term ts c) y) (comps (length ts) n) →
      Cat (lsum ts ^ n) (Algebra.CatalyticSumList.nat-mul R _≳_ M NZ one mul add (length (comps (length ts) n)) y)
    polynomial-block ts n hs = PB.poly-block M NZ one mul add ts n (map-All hs)
      where
      map-All : ∀ {y xs} → All (λ c → TermChoice (term ts c) y) xs → All (λ c → Cat (term ts c) y) xs
      map-All All.[] = All.[]
      map-All (h All.∷ hs′) = cat-choice h All.∷ map-All hs′

  -- Block length: some n ≥ 1 absorbs the monomial counts of both blocks.
  block-length : ∀ s t k → ∃ λ n → 1 ≤ n × ∀ {L R′} →
    L ≤ suc n ℕ.^ s → R′ ≤ suc n ℕ.^ t → L ℕ.* R′ ℕ.* suc k ℕ.^ n ≤ suc (suc k) ℕ.^ n
  block-length = block-tolerance

  -- The monomial count of Pⁿ is below (n+1)^s.
  count-bound : ∀ (ts : List Carrier) n → length (comps (length ts) n) ≤ suc n ℕ.^ length ts
  count-bound ts n = comps-length (length ts) n
