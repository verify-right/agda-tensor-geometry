{-# OPTIONS --safe --without-K #-}
-- Polynomial block theorem for a concrete rule list with natural coefficients.
--
-- In a Strassen semiring (`Algebra.StrassenPreorder.IsStrassenPreorder`, flipped to ≳, nonzero predicate
-- NZ k = 1 ≲ k) let X₁,…,X_n be nonzero, `rules` a list of rules a·X^p ≳ b·X^q with natural coefficients,
-- P = Σ_i α_i X^{u_i} (α_i ≥ 1, listed in `ps`) and y = β X^v (β ≥ 1).
-- A count vector c of the multinomial expansion of Pⁿ gives the term
--   multinomial(c) ∏ (α_i X^{u_i})^{c_i} = ⟨ncoef c⟩ X^{expo c},
--   ncoef c = multinomial(c) ∏ α_i^{c_i},  expo c = Σ c_i u_i      (`term-form`).
-- `certs` turns a rational point-free exponent (no point of the cone of the rules separates expo c from v)
-- into a multiplier certificate by `Arithmetic.CatalyticMonomialComplete.catalytic-dichotomy`.
-- `Data c` adds the certificate-dependent numeric inequality  A′ β^(m+1) ≤ B′ (ncoef c)^(m+1)
-- of `Arithmetic.TermCoefficient.termChoice`.  If every count vector has this data, then
--   Cat (Pⁿ) (L·y),  L = |comps s n| ≤ (n+1)^s                     (`polynomial-block-rules`).
-- Nothing is assumed about the tensor classes: the instance is any Strassen semiring.
module Arithmetic.PolynomialBlockAssembly where

open import Algebra.Bundles using (CommutativeSemiring)
open import Algebra.StrassenPreorder using (IsStrassenPreorder; natCast)
open import Algebra.AsymptoticCatalytic using (monotone)
open import Algebra.AsymptoticComparison using (natCast-*)
open import Relation.Binary.Core using (Rel)
open import Level using (_⊔_; lift)
open import Function.Base using (flip)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
import Data.Nat.Properties as ℕP
import Data.List.Properties as LP
open import Data.Empty using (⊥-elim)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Product.Base using (∃; _×_; _,_; proj₁; proj₂)
open import Data.List.Base using (List; []; _∷_; map; length)
open import Data.List.Relation.Unary.All as All using (All; []; _∷_)
open import Data.Vec.Base using (Vec)
import Data.Vec.Relation.Unary.All as VAll
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_)
open import Arithmetic.CatalyticMonomial using (Mono; _+ⱽ_; 0ⱽ; scaleⱽ; MultiplierCert)
open import Arithmetic.CatalyticMonomialComplete using (catalytic-dichotomy; Point)
open import Data.Sum.Base using ([_,_]′)
open import Data.Nat.Base using (_!)
import Arithmetic.Multinomial as Mult
import Arithmetic.MonomialCatalyst
import Arithmetic.PolynomialBlockTheorem as PBT
import Algebra.CatalyticSumList
open import Arithmetic.TermCoefficient using (NZ; nz-one; nz-mul; nz-add; NatRules; premise; termChoice; nat-pow; pow-cong)
open import Data.List.Membership.Propositional using (_∈_)

module _ {c ℓ ℓ′} (R : CommutativeSemiring c ℓ) {_≲_ : Rel (CommutativeSemiring.Carrier R) ℓ′}
         (S : IsStrassenPreorder R _≲_) (0-least : ∀ b → CommutativeSemiring.0# R ≲ b) where
  open CommutativeSemiring R
  open IsStrassenPreorder S
  private
    nat = natCast R
    _≳_ = flip _≲_
    M = monotone R S
  module MC = Arithmetic.MonomialCatalyst R _≳_
  open import Algebra.CatalyticOrder R _≳_ using (pow)
  import Algebra.CatalyticOrder
  module CO = Algebra.CatalyticOrder R _≳_
  module NZM = CO.Nonzero M (NZ R S 0-least) (nz-one R S 0-least) (nz-mul R S 0-least) (nz-add R S 0-least)
  open import Algebra.MultinomialTheorem R using (comps; term; lsum; ι; mon)
  open import Algebra.Properties.Semiring.Exp semiring using (_^_)
  open import Relation.Binary.Reasoning.Setoid setoid
  open import Algebra.Solver.CommutativeMonoid *-commutativeMonoid using (solve; _⊕_; _⊜_)

  ι≈nat : ∀ k → ι k ≈ nat k
  ι≈nat zero = refl
  ι≈nat (suc k) = +-cong refl (ι≈nat k)

  ^≈pow : ∀ x k → x ^ k ≈ pow x k
  ^≈pow x zero = refl
  ^≈pow x (suc k) = *-cong refl (^≈pow x k)

  ------------------------------------------------------------------------
  -- Natural coefficient and exponent of the term of a count vector

  prodα : ∀ {n} → List (ℕ × Mono n) → List ℕ → ℕ
  prodα ((α , u) ∷ ps) (i ∷ c) = (α ℕ.^ i) ℕ.* prodα ps c
  prodα _ _ = 1

  expo : ∀ {n} → List (ℕ × Mono n) → List ℕ → Mono n
  expo ((α , u) ∷ ps) (i ∷ c) = scaleⱽ i u +ⱽ expo ps c
  expo _ _ = 0ⱽ

  ncoef : ∀ {n} → List (ℕ × Mono n) → List ℕ → ℕ
  ncoef ps c = Mult.multinomial c ℕ.* prodα ps c

  mult-pos : ∀ c → 1 ℕ.≤ Mult.multinomial c
  mult-pos c = go (Mult.multinomial c) (Mult.product-factorials c) (Mult.sum c !) (Mult.multinomial-factorial c) (ℕP.1≤n! (Mult.sum c))
    where
    go : ∀ m p s → m ℕ.* p ≡ s → 1 ℕ.≤ s → 1 ℕ.≤ m
    go zero p _ ≡.refl ()
    go (suc m) p s e h = ℕ.s≤s ℕ.z≤n

  pow-pos : ∀ {α} → 1 ℕ.≤ α → ∀ i → 1 ℕ.≤ α ℕ.^ i
  pow-pos h zero = ℕ.s≤s ℕ.z≤n
  pow-pos h (suc i) = ℕP.*-mono-≤ h (pow-pos h i)

  prodα-pos : ∀ {n} (ps : List (ℕ × Mono n)) → All (λ p → 1 ℕ.≤ proj₁ p) ps → ∀ c → 1 ℕ.≤ prodα ps c
  prodα-pos [] [] c = ℕ.s≤s ℕ.z≤n
  prodα-pos ((α , u) ∷ ps) (h ∷ hs) [] = ℕ.s≤s ℕ.z≤n
  prodα-pos ((α , u) ∷ ps) (h ∷ hs) (i ∷ c) = ℕP.*-mono-≤ (pow-pos h i) (prodα-pos ps hs c)

  ncoef-pos : ∀ {n} (ps : List (ℕ × Mono n)) → All (λ p → 1 ℕ.≤ proj₁ p) ps → ∀ c → 1 ℕ.≤ ncoef ps c
  ncoef-pos ps hs c = ℕP.*-mono-≤ (mult-pos c) (prodα-pos ps hs c)

  module _ {n} (X : Vec Carrier n) where
    -- The polynomial P = Σ α_i X^{u_i}.
    ts : List (ℕ × Mono n) → List Carrier
    ts = map (λ p → nat (proj₁ p) * MC.monv X (proj₂ p))

    mon-form : ∀ ps c → mon (ts ps) c ≈ nat (prodα ps c) * MC.monv X (expo ps c)
    mon-form [] c = sym (trans (*-cong (+-identityʳ 1#) (MC.monv-0 X)) (*-identityʳ 1#))
    mon-form ((α , u) ∷ ps) [] = sym (trans (*-cong (+-identityʳ 1#) (MC.monv-0 X)) (*-identityʳ 1#))
    mon-form ((α , u) ∷ ps) (i ∷ c) = trans (*-cong (trans (^≈pow _ i) (trans (MC.pow-* (nat α) (MC.monv X u) i)
        (*-cong (nat-pow R S 0-least α i) (sym (MC.monv-scale X i u)))))
        (mon-form ps c))
      (trans (solve 4 (λ a b p q → (a ⊕ b) ⊕ (p ⊕ q) ⊜ (a ⊕ p) ⊕ (b ⊕ q)) refl (nat (α ℕ.^ i)) (MC.monv X (scaleⱽ i u))
                (nat (prodα ps c)) (MC.monv X (expo ps c)))
        (*-cong (sym (natCast-* R (α ℕ.^ i) (prodα ps c))) (sym (MC.monv-+ X (scaleⱽ i u) (expo ps c)))))

    term-form : ∀ ps c → term (ts ps) c ≈ nat (ncoef ps c) * MC.monv X (expo ps c)
    term-form ps c = trans (*-cong (ι≈nat (Mult.multinomial c)) (mon-form ps c))
      (trans (sym (*-assoc _ _ _)) (*-cong (sym (natCast-* R (Mult.multinomial c) (prodα ps c))) refl))

    nz-nat : ∀ {k} → 1 ℕ.≤ k → NZ R S 0-least (nat k)
    nz-nat h = lift (≲-trans (≲-reflexive (sym (+-identityʳ 1#))) (natCast-monotone h))

    module _ (nzX : VAll.All (NZ R S 0-least) X)
             (rules : List (MC.Rule M (NZ R S 0-least) (nz-one R S 0-least) (nz-mul R S 0-least) (nz-add R S 0-least) X)) where

      -- A multiplier certificate for every exponent that no point of the cone of the rules separates from v.
      cert-of : ∀ u v → ¬ Point (map MC.Rule.rel rules) u v → MultiplierCert (map MC.Rule.rel rules) u v
      cert-of u v np = [ (λ p → ⊥-elim (np p)) , (λ C → C) ]′ (catalytic-dichotomy (map MC.Rule.rel rules) u v)

      -- The numeric inequality of `termChoice` for the term of c against y = β X^v.
      Ineq : ∀ {u v} → List (ℕ × Mono n) → ℕ → List ℕ → MultiplierCert (map MC.Rule.rel rules) u v → Set ℓ
      Ineq ps β c C = ∀ A′ B′ →
        proj₁ (premise R S 0-least X nzX rules (MultiplierCert.terms C) (MultiplierCert.members C)) ≈ nat A′ →
        proj₁ (proj₂ (premise R S 0-least X nzX rules (MultiplierCert.terms C) (MultiplierCert.members C))) ≈ nat B′ →
        A′ ℕ.* β ℕ.^ suc (MultiplierCert.power-pred C) ℕ.≤ B′ ℕ.* ncoef ps c ℕ.^ suc (MultiplierCert.power-pred C)

      choice : NatRules R S 0-least X rules → ∀ ps (pos : All (λ p → 1 ℕ.≤ proj₁ p) ps) β → 1 ℕ.≤ β → ∀ v c
        (C : MultiplierCert (map MC.Rule.rel rules) (expo ps c) v) → Ineq ps β c C →
        PBT.TermChoice R _≳_ M (NZ R S 0-least) (nz-one R S 0-least) (nz-mul R S 0-least) (nz-add R S 0-least) X nzX rules
          (term (ts ps) c) (nat β * MC.monv X v)
      choice nr ps pos β hβ v c C h =
        termChoice R S 0-least X nzX rules nr (expo ps c) v C {a = nat (ncoef ps c)} {b = nat β} {α = ncoef ps c} {β = β}
          (nz-nat (ncoef-pos ps pos c)) (term-form ps c) refl refl refl h

      -- Pⁿ is catalytically above L·y.
      polynomial-block-rules : NatRules R S 0-least X rules → ∀ ps (pos : All (λ p → 1 ℕ.≤ proj₁ p) ps) β → 1 ℕ.≤ β → ∀ v N →
        All (λ c → ∃ λ (C : MultiplierCert (map MC.Rule.rel rules) (expo ps c) v) → Ineq ps β c C) (comps (length ps) N) →
        NZM.Cat (lsum (ts ps) ^ N)
          (Algebra.CatalyticSumList.nat-mul R _≳_ M (NZ R S 0-least) (nz-one R S 0-least) (nz-mul R S 0-least) (nz-add R S 0-least)
            (length (comps (length ps) N)) (nat β * MC.monv X v))
      polynomial-block-rules nr ps pos β hβ v N hs =
        ≡.subst (λ k → NZM.Cat (lsum (ts ps) ^ N)
          (Algebra.CatalyticSumList.nat-mul R _≳_ M (NZ R S 0-least) (nz-one R S 0-least) (nz-mul R S 0-least) (nz-add R S 0-least)
            (length (comps k N)) (nat β * MC.monv X v))) (≡.sym len)
        (PBT.polynomial-block R _≳_ M (NZ R S 0-least) (nz-one R S 0-least) (nz-mul R S 0-least) (nz-add R S 0-least) X nzX rules
          (ts ps) N (go (≡.subst (λ k → All (λ c → ∃ λ (C : MultiplierCert (map MC.Rule.rel rules) (expo ps c) v) → Ineq ps β c C)
                                     (comps k N)) len hs)))
        where
        len : length ps ≡ length (ts ps)
        len = ≡.sym (LP.length-map _ ps)
        go : ∀ {cs} → All (λ c → ∃ λ (C : MultiplierCert (map MC.Rule.rel rules) (expo ps c) v) → Ineq ps β c C) cs →
          All (λ c → PBT.TermChoice R _≳_ M (NZ R S 0-least) (nz-one R S 0-least) (nz-mul R S 0-least) (nz-add R S 0-least) X nzX rules
                       (term (ts ps) c) (nat β * MC.monv X v)) cs
        go [] = []
        go ((C , h) ∷ hs′) = choice nr ps pos β hβ v _ C h ∷ go hs′
