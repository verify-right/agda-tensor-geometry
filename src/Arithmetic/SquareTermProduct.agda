{-# OPTIONS --safe --without-K #-}
-- One summand of the expanded matched polynomial.
--
-- Fix matching labels h, v₁, v₂ and k, u₁, u₂, nodes i and j, and centre
-- labels g, g′. Multiply the constant C(h, k), the four vertex polynomials
-- and one centre monomial. C(h, k) is the weight entry at the primary
-- labels. The vertex polynomials are the matched entries of
-- SquareVertexMaps: A and A′ read node i, and B and B′ read node j. The
-- node weight N sits on A and on B once each; A′ and B′ are pure node
-- powers. The centre monomial is
--   c⁻¹(g, g′) · (node i)^g · (node j)^{g′} · ε^{g² + g′²},
-- one pair of the centre sum. Its node powers are Vandermonde powers.
-- pw-^ sends each of them to the semiring power used by the node factor,
-- and the degree is Centre.deg.
--
-- monomial-product multiplies the six monomials. The ε-degree is the sum
-- of the four vertex exponents and Centre.deg; degree≡ identifies that
-- sum with square-exponent, the degree of Expanded.term. The coefficient
-- reassociates to factorˡ · factorʳ · (C(h, k) · c⁻¹(g, g′)), which is
-- Expanded.amplitude. Each node weight occurs once.
--
-- This is one summand. It is not the five-leg contraction.
--
-- Eto, Theorem 7.8, the values of T_C.
-- https://hexagonmath.org/pdf/2612.04265v1#page=33
-- The polynomial ring is Lang, Algebra, GTM 211, Chapter IV, §1.
open import Algebra.Bundles using (CommutativeRing)
module Arithmetic.SquareTermProduct {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R
  using (Carrier; _≈_; _*_; refl; *-cong; setoid; semiring)
open import Algebra.Properties.Semiring.Exp semiring using (_^_)
open import Data.Fin.Base using (Fin; toℕ; combine)
open import Data.Fin.Properties using (toℕ≤pred[n])
open import Data.List.Base using (List; length)
open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Binary.PropositionalEquality as PE using (_≡_; cong)
open import Polynomial.ListRing R
  using (Poly; _*ₚ_; _≈ₚ_; coeffs; ≈-refl; ≈-trans; *-congˡ; *-congʳ)
open import Polynomial.UnitNodeVanishing R using (Sep)
open import Arithmetic.VandermondeInverse R using (pw)
open import Arithmetic.SquareWeights R using (Weight; entry; inverse)
open import Arithmetic.SquareCentreMap R using (restrict)
open import Arithmetic.SquareCentrePolynomial R using (monomial; module Centre)
open import Arithmetic.SquareMonomialProduct R using (monomial-product)
open import Arithmetic.SquareNodePowers R using (pw-^; module Factors)
open import Arithmetic.SquareFilterExponent using (square-exponent)
open import Arithmetic.SquareNodeDegree using (module WithDegree)
open import Arithmetic.SquareVertexMaps R using (module Maps)
open import Arithmetic.SquareNodePolynomial R using (module Expanded)
import Polynomial.IntegerSolver R as RS

open WithDegree R using (degree≡)

private
  open RS using (solve; _:*_; _:=_)

  open _≈ₚ_ using (at)

  -- A coefficient moves across a monomial without changing its degree.
  monomial-≈ : (a b : Carrier) (d : ℕ) → a ≈ b → monomial a d ≈ₚ monomial b d
  monomial-≈ a b ℕ.zero eq = coeffs λ
    { ℕ.zero → eq
    ; (ℕ.suc _) → refl }
  monomial-≈ a b (ℕ.suc d) eq = coeffs λ
    { ℕ.zero → refl
    ; (ℕ.suc t) → at (monomial-≈ a b d eq) t }

  ≡⇒≈ₚ : ∀ {p q} → p ≡ q → p ≈ₚ q
  ≡⇒≈ₚ PE.refl = ≈-refl

  -- Multiply on the right by one monomial.
  step : ∀ {p} a r b s → p ≈ₚ monomial a r →
         p *ₚ monomial b s ≈ₚ monomial (a * b) (r ℕ.+ s)
  step a r b s eq =
    ≈-trans (*-congˡ (monomial b s) eq) (monomial-product a b r s)

  -- C · (Nᵢ · ℓ_a) · ℓ_a′ · (Nⱼ · ℓ_b) · ℓ_b′ · (c⁻¹ · ℓ^g · m^{g′})
  --   ≈ (Nᵢ · ℓ_a · ℓ_a′ · ℓ^g) · (Nⱼ · ℓ_b · ℓ_b′ · m^{g′}) · (C · c⁻¹).
  rearrange : ∀ c ni pa qa nj pb qb i xg yg →
    ((((c * (ni * pa)) * qa) * (nj * pb)) * qb) * ((i * xg) * yg)
      ≈ (ni * ((pa * qa) * xg)) * (nj * ((pb * qb) * yg)) * (c * i)
  rearrange = solve 10 (λ c ni pa qa nj pb qb i xg yg →
    c :* (ni :* pa) :* qa :* (nj :* pb) :* qb :* ((i :* xg) :* yg)
      := (ni :* ((pa :* qa) :* xg)) :* (nj :* ((pb :* qb) :* yg)) :* (c :* i))
    refl

-- Fixed matching labels. The node indices and the centre labels vary.
module At (as : List Carrier) (sep : Sep as) (n : ℕ)
          (centre : Fin (length as)) (centre≡ : toℕ centre ≡ 2 ℕ.* n)
          (enough : 4 ℕ.* n ℕ.< length as) (w : Weight (ℕ × ℕ))
          (h v₁ v₂ k u₁ u₂ : Fin (ℕ.suc n)) where

  open Maps as sep n centre centre≡ enough public
    using (q; L; ω; node; A; A′; B; B′
          ; a-amplitude; a-degree; a′-amplitude; a′-degree
          ; a-matched; a′-matched)
  open Factors as sep n centre centre≡ enough using (atˡ; atʳ)
  open Expanded as sep n centre centre≡ enough w
    (toℕ h) (toℕ v₁) (toℕ v₂) (toℕ k) (toℕ u₁) (toℕ u₂)
    (toℕ≤pred[n] h) (toℕ≤pred[n] v₁) (toℕ≤pred[n] v₂)
    (toℕ≤pred[n] k) (toℕ≤pred[n] u₁) (toℕ≤pred[n] u₂)
    public using (term; amplitude)

  -- C(h, k).
  C : Carrier
  C = entry w (toℕ h , toℕ k)

  -- c⁻¹(g, g′) · (node i)^g · (node j)^{g′} · ε^{deg g g′}.
  -- The powers are pw. Centre.amplitude uses the semiring power; pw-^
  -- identifies the two, and the node factor is stated with that power.
  centreMonomial : Fin L → Fin L → Fin q → Fin q → Poly
  centreMonomial i j g g′ =
    monomial
      (inverse w (toℕ g , toℕ g′) * pw (node i) (toℕ g) * pw (node j) (toℕ g′))
      (Centre.deg (restrict {q} w) (node i) (node j) g g′)

  -- Constant, then A, A′, B, B′, then the centre monomial.
  summand : Fin L → Fin L → Fin q → Fin q → Poly
  summand i j g g′ =
    monomial C 0
    *ₚ A  (combine h v₁) (combine h i)
    *ₚ A′ (combine h v₂) (combine h i)
    *ₚ B  (combine k u₁) (combine k j)
    *ₚ B′ (combine k u₂) (combine k j)
    *ₚ centreMonomial i j g g′

  private
    open import Relation.Binary.Reasoning.Setoid setoid

    -- pw (node)^g ≈ (node)^g, inside the weighted a-factor.
    toˡ : ∀ (i : Fin L) (g : Fin q) →
      ω i * ((pw (node i) ((n ℕ.∸ toℕ h) ℕ.+ toℕ v₁) *
               pw (node i) (n ℕ.∸ toℕ v₂)) *
              pw (node i) (toℕ g))
        ≈ ω i * ((pw (node i) ((n ℕ.∸ toℕ h) ℕ.+ toℕ v₁) *
                   pw (node i) (n ℕ.∸ toℕ v₂)) *
                  (node i ^ toℕ g))
    toˡ i g = *-cong refl (*-cong refl (pw-^ (node i) (toℕ g)))

    toʳ : ∀ (j : Fin L) (g′ : Fin q) →
      ω j * ((pw (node j) ((n ℕ.∸ toℕ k) ℕ.+ toℕ u₁) *
               pw (node j) (n ℕ.∸ toℕ u₂)) *
              pw (node j) (toℕ g′))
        ≈ ω j * ((pw (node j) ((n ℕ.∸ toℕ k) ℕ.+ toℕ u₁) *
                   pw (node j) (n ℕ.∸ toℕ u₂)) *
                  (node j ^ toℕ g′))
    toʳ j g′ = *-cong refl (*-cong refl (pw-^ (node j) (toℕ g′)))

    coefficient : ∀ (i j : Fin L) (g g′ : Fin q) →
      ((((C * a-amplitude h v₁ i) * a′-amplitude h v₂ i) *
         a-amplitude k u₁ j) * a′-amplitude k u₂ j) *
        (inverse w (toℕ g , toℕ g′) * pw (node i) (toℕ g) * pw (node j) (toℕ g′))
        ≈ amplitude i j (toℕ g) (toℕ g′)
    coefficient i j g g′ = begin
      ((((C * a-amplitude h v₁ i) * a′-amplitude h v₂ i) *
         a-amplitude k u₁ j) * a′-amplitude k u₂ j) *
        (inverse w (toℕ g , toℕ g′) * pw (node i) (toℕ g) * pw (node j) (toℕ g′))
        ≈⟨ rearrange C (ω i)
             (pw (node i) ((n ℕ.∸ toℕ h) ℕ.+ toℕ v₁))
             (pw (node i) (n ℕ.∸ toℕ v₂))
             (ω j)
             (pw (node j) ((n ℕ.∸ toℕ k) ℕ.+ toℕ u₁))
             (pw (node j) (n ℕ.∸ toℕ u₂))
             (inverse w (toℕ g , toℕ g′))
             (pw (node i) (toℕ g))
             (pw (node j) (toℕ g′)) ⟩
      (ω i * ((pw (node i) ((n ℕ.∸ toℕ h) ℕ.+ toℕ v₁) *
                pw (node i) (n ℕ.∸ toℕ v₂)) *
               pw (node i) (toℕ g))) *
      (ω j * ((pw (node j) ((n ℕ.∸ toℕ k) ℕ.+ toℕ u₁) *
                pw (node j) (n ℕ.∸ toℕ u₂)) *
               pw (node j) (toℕ g′))) *
      (C * inverse w (toℕ g , toℕ g′))
        ≈⟨ *-cong (*-cong (toˡ i g) (toʳ j g′)) refl ⟩
      (ω i * ((pw (node i) ((n ℕ.∸ toℕ h) ℕ.+ toℕ v₁) *
                pw (node i) (n ℕ.∸ toℕ v₂)) *
               (node i ^ toℕ g))) *
      (ω j * ((pw (node j) ((n ℕ.∸ toℕ k) ℕ.+ toℕ u₁) *
                pw (node j) (n ℕ.∸ toℕ u₂)) *
               (node j ^ toℕ g′))) *
      (C * inverse w (toℕ g , toℕ g′))
        ≈⟨ *-cong (*-cong
             (atˡ (toℕ h) (toℕ v₁) (toℕ v₂) (toℕ g) i)
             (atʳ (toℕ k) (toℕ u₁) (toℕ u₂) (toℕ g′) j)) refl ⟩
      amplitude i j (toℕ g) (toℕ g′) ∎

  -- The product is the expanded monomial at i, j, g, g′.
  summand≈term : ∀ (i j : Fin L) (g g′ : Fin q) →
    summand i j g g′ ≈ₚ term i j (toℕ g) (toℕ g′)
  summand≈term i j g g′ =
    ≈-trans (≈-trans entries monomials)
      (≈-trans (monomial-≈ _ _ _ (coefficient i j g g′))
               (≡⇒≈ₚ (cong (monomial (amplitude i j (toℕ g) (toℕ g′)))
                           exponents)))
    where
    k0 = monomial C 0
    mA  = monomial (a-amplitude h v₁ i) (a-degree h v₁)
    mA′ = monomial (a′-amplitude h v₂ i) (a′-degree h v₂)
    mB  = monomial (a-amplitude k u₁ j) (a-degree k u₁)
    mB′ = monomial (a′-amplitude k u₂ j) (a′-degree k u₂)
    mO  = centreMonomial i j g g′
    vA  = A  (combine h v₁) (combine h i)
    vA′ = A′ (combine h v₂) (combine h i)
    vB  = B  (combine k u₁) (combine k j)
    vB′ = B′ (combine k u₂) (combine k j)

    entries : summand i j g g′ ≈ₚ (((k0 *ₚ mA) *ₚ mA′) *ₚ mB) *ₚ mB′ *ₚ mO
    entries =
      ≈-trans
        (*-congˡ mO (*-congˡ vB′ (*-congˡ vB (*-congˡ vA′
          (*-congʳ k0 (≡⇒≈ₚ (a-matched h v₁ i)))))))
        (≈-trans
          (*-congˡ mO (*-congˡ vB′ (*-congˡ vB
            (*-congʳ (k0 *ₚ mA) (≡⇒≈ₚ (a′-matched h v₂ i))))))
          (≈-trans
            (*-congˡ mO (*-congˡ vB′
              (*-congʳ ((k0 *ₚ mA) *ₚ mA′) (≡⇒≈ₚ (a-matched k u₁ j)))))
            (*-congˡ mO
              (*-congʳ (((k0 *ₚ mA) *ₚ mA′) *ₚ mB) (≡⇒≈ₚ (a′-matched k u₂ j))))))

    Aa  = a-amplitude h v₁ i
    Aa′ = a′-amplitude h v₂ i
    Bb  = a-amplitude k u₁ j
    Bb′ = a′-amplitude k u₂ j
    Oc  = inverse w (toℕ g , toℕ g′) * pw (node i) (toℕ g) * pw (node j) (toℕ g′)
    da  = a-degree h v₁
    da′ = a′-degree h v₂
    db  = a-degree k u₁
    db′ = a′-degree k u₂
    dc  = Centre.deg (restrict {q} w) (node i) (node j) g g′

    monomials :
      (((k0 *ₚ mA) *ₚ mA′) *ₚ mB) *ₚ mB′ *ₚ mO ≈ₚ
      monomial (((((C * Aa) * Aa′) * Bb) * Bb′) * Oc)
               (((((0 ℕ.+ da) ℕ.+ da′) ℕ.+ db) ℕ.+ db′) ℕ.+ dc)
    monomials =
      step ((((C * Aa) * Aa′) * Bb) * Bb′) ((((0 ℕ.+ da) ℕ.+ da′) ℕ.+ db) ℕ.+ db′) Oc dc
        (step (((C * Aa) * Aa′) * Bb) (((0 ℕ.+ da) ℕ.+ da′) ℕ.+ db) Bb′ db′
          (step ((C * Aa) * Aa′) ((0 ℕ.+ da) ℕ.+ da′) Bb db
            (step (C * Aa) (0 ℕ.+ da) Aa′ da′
              (step C 0 Aa da ≈-refl))))

    exponents :
      ((((0 ℕ.+ a-degree h v₁) ℕ.+ a′-degree h v₂) ℕ.+ a-degree k u₁)
        ℕ.+ a′-degree k u₂)
        ℕ.+ Centre.deg (restrict {q} w) (node i) (node j) g g′
        ≡ square-exponent n (toℕ h) (toℕ v₁) (toℕ v₂) (toℕ g)
            (toℕ k) (toℕ u₁) (toℕ u₂) (toℕ g′)
    exponents =
      degree≡ (restrict {q} w) (node i) (node j) n
        (toℕ h) (toℕ v₁) (toℕ v₂) (toℕ k) (toℕ u₁) (toℕ u₂) g g′
