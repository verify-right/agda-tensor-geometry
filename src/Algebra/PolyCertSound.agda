{-# OPTIONS --safe --without-K #-}
-- Soundness of syntactic root certificates.  Premises are pairs of natural polynomials (A , B) with a
-- natural polynomial multiplier h, to be read as  B(ρ) ≲ A(ρ)  at the point ρ.  A root certificate is an
-- equality of coefficient tables
--     H·U + Σ hⱼ·Bⱼ  =  H·V + d + Σ hⱼ·Aⱼ        (d = suc d′)
-- of natural polynomials.  By `Algebra.PolyCertCoef.coef-ev-eq` it evaluates to the identity required by
-- `Algebra.PolyCertRoot`, which produces the catalyst K = n·H + z with 1 ≲ K and V·K ≲ U·K.
-- Repeated premises keep their own positions in the list, so equal exponent pairs are not merged.
-- Source: HANDOFF-CODEX-HARD-PROBLEMS.md, "P3 extension" (turn the root certificate into a restriction).
module Algebra.PolyCertSound where

open import Algebra.Bundles using (CommutativeSemiring)
open import Algebra.StrassenPreorder using (natCast; IsStrassenPreorder)
open import Algebra.PolyCertSyntax
open import Algebra.PolyCertCoef using (coef; coef-ev-eq)
open import Algebra.PolyCertRoot using (Premise; prem; sumLhs; sumRhs; root-catalyst; root-catalyst-works; root-catalyst-lower)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.Nat.Base as ℕ using (ℕ; suc)
open import Data.Unit.Polymorphic using (⊤; tt)
open import Data.Product.Base using (_×_; _,_)
open import Data.Vec.Base using (Vec)
open import Relation.Binary.Core using (Rel)
open import Relation.Binary.PropositionalEquality.Core using (_≡_)

-- syntactic premise: multiplier and the two sides
record SynPremise (n : ℕ) : Set where
  constructor sp
  field
    mult lhs rhs : Poly n

-- the polynomials  Σ hⱼ·Aⱼ  and  Σ hⱼ·Bⱼ
sumLₚ sumRₚ : ∀ {n} → List (SynPremise n) → Poly n
sumLₚ [] = []
sumLₚ (sp h A B ∷ qs) = mulₚ h A ++ sumLₚ qs
sumRₚ [] = []
sumRₚ (sp h A B ∷ qs) = mulₚ h B ++ sumRₚ qs

module _ {c ℓ ℓ′} (R : CommutativeSemiring c ℓ) {_≲_ : Rel (CommutativeSemiring.Carrier R) ℓ′}
         (S : IsStrassenPreorder R _≲_)
         (zero-least : ∀ a → CommutativeSemiring.0# R ≲ a) where
  open CommutativeSemiring R
  open IsStrassenPreorder S
  private nat = natCast R

  -- every syntactic premise holds at ρ
  Holds : ∀ {n} → Vec Carrier n → List (SynPremise n) → Set ℓ′
  Holds ρ [] = ⊤
  Holds ρ (sp h A B ∷ qs) = (ev R B ρ ≲ ev R A ρ) × Holds ρ qs

  premList : ∀ {n} (ρ : Vec Carrier n) (qs : List (SynPremise n)) → Holds ρ qs → List (Premise R S zero-least)
  premList ρ [] _ = []
  premList ρ (sp h A B ∷ qs) (hd , tl) = prem (ev R h ρ) (ev R A ρ) (ev R B ρ) hd ∷ premList ρ qs tl

  open import Relation.Binary.Reasoning.Setoid setoid

  sumLhs-ev : ∀ {n} (ρ : Vec Carrier n) qs (hs : Holds ρ qs) → sumLhs R S zero-least (premList ρ qs hs) ≈ ev R (sumLₚ qs) ρ
  sumLhs-ev ρ [] _ = refl
  sumLhs-ev ρ (sp h A B ∷ qs) (hd , tl) =
    trans (+-cong (sym (ev-mul R h A ρ)) (sumLhs-ev ρ qs tl)) (sym (ev-++ R (mulₚ h A) (sumLₚ qs) ρ))

  sumRhs-ev : ∀ {n} (ρ : Vec Carrier n) qs (hs : Holds ρ qs) → sumRhs R S zero-least (premList ρ qs hs) ≈ ev R (sumRₚ qs) ρ
  sumRhs-ev ρ [] _ = refl
  sumRhs-ev ρ (sp h A B ∷ qs) (hd , tl) =
    trans (+-cong (sym (ev-mul R h B ρ)) (sumRhs-ev ρ qs tl)) (sym (ev-++ R (mulₚ h B) (sumRₚ qs) ρ))

  -- the root-certificate identity of evaluations, from an equality of coefficient tables
  identity-from-coef : ∀ {n} (H U V : Poly n) (d : ℕ) (qs : List (SynPremise n)) →
    (∀ m → coef (mulₚ H U ++ sumRₚ qs) m ≡ coef (mulₚ H V ++ (constₚ d ++ sumLₚ qs)) m) →
    ∀ ρ (hs : Holds ρ qs) →
    (ev R H ρ * ev R U ρ + sumRhs R S zero-least (premList ρ qs hs))
      ≈ ((ev R H ρ * ev R V ρ + nat d) + sumLhs R S zero-least (premList ρ qs hs))
  identity-from-coef H U V d qs tab ρ hs = begin
    ev R H ρ * ev R U ρ + sumRhs R S zero-least (premList ρ qs hs)   ≈⟨ +-cong (sym (ev-mul R H U ρ)) (sumRhs-ev ρ qs hs) ⟩
    ev R (mulₚ H U) ρ + ev R (sumRₚ qs) ρ                  ≈⟨ sym (ev-++ R (mulₚ H U) (sumRₚ qs) ρ) ⟩
    ev R (mulₚ H U ++ sumRₚ qs) ρ                          ≈⟨ coef-ev-eq R (mulₚ H U ++ sumRₚ qs) (mulₚ H V ++ (constₚ d ++ sumLₚ qs)) tab ρ ⟩
    ev R (mulₚ H V ++ (constₚ d ++ sumLₚ qs)) ρ            ≈⟨ ev-++ R (mulₚ H V) _ ρ ⟩
    ev R (mulₚ H V) ρ + ev R (constₚ d ++ sumLₚ qs) ρ     ≈⟨ +-cong (ev-mul R H V ρ) (ev-++ R (constₚ d) (sumLₚ qs) ρ) ⟩
    ev R H ρ * ev R V ρ + (ev R (constₚ d) ρ + ev R (sumLₚ qs) ρ)
      ≈⟨ +-cong refl (+-cong (ev-const R d ρ) (sym (sumLhs-ev ρ qs hs))) ⟩
    ev R H ρ * ev R V ρ + (nat d + sumLhs R S zero-least (premList ρ qs hs))  ≈⟨ sym (+-assoc _ _ _) ⟩
    (ev R H ρ * ev R V ρ + nat d) + sumLhs R S zero-least (premList ρ qs hs)  ∎

  -- Syntactic root certificate: a catalyst at the point ρ.
  module _ {n} (H U V : Poly n) (d′ z v : ℕ) (qs : List (SynPremise n))
           (tab : ∀ m → coef (mulₚ H U ++ sumRₚ qs) m ≡ coef (mulₚ H V ++ (constₚ (suc d′) ++ sumLₚ qs)) m)
           (ρ : Vec Carrier n) (hs : Holds ρ qs)
           (U≥1 : 1# ≲ ev R U ρ) (Z≤z : ev R (sumRₚ qs) ρ ≲ nat z) (V≤v : ev R V ρ ≲ nat v) where

    private
      Z≤z′ : sumRhs R S zero-least (premList ρ qs hs) ≲ nat z
      Z≤z′ = ≲-trans (≲-reflexive (sumRhs-ev ρ qs hs)) Z≤z

    syn-catalyst : Carrier
    syn-catalyst = root-catalyst R S zero-least (ev R H ρ) (ev R U ρ) (ev R V ρ) d′ z v (premList ρ qs hs)
                     U≥1 Z≤z′ V≤v (identity-from-coef H U V (suc d′) qs tab ρ hs)

    syn-catalyst-works : (ev R V ρ * syn-catalyst) ≲ (ev R U ρ * syn-catalyst)
    syn-catalyst-works = root-catalyst-works R S zero-least (ev R H ρ) (ev R U ρ) (ev R V ρ) d′ z v (premList ρ qs hs)
                     U≥1 Z≤z′ V≤v (identity-from-coef H U V (suc d′) qs tab ρ hs)

    syn-catalyst-lower : 1 ℕ.≤ z → 1# ≲ syn-catalyst
    syn-catalyst-lower = root-catalyst-lower R S zero-least (ev R H ρ) (ev R U ρ) (ev R V ρ) d′ z v (premList ρ qs hs)
                     U≥1 Z≤z′ V≤v (identity-from-coef H U V (suc d′) qs tab ρ hs)
