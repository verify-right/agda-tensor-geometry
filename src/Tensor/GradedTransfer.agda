{-# OPTIONS --safe --without-K #-}
-- Graded certificate transfer: a scalar cost replaces scale invariance.
--
-- Problem.  `Tensor.CertificateTransfer` bounds F(B^⊗m) for an admissible F using a
-- decomposition B ≈ Σᵢ αᵢ • Cᵢ, and needs the scale law (iv) F(α • T) = F T.  Height-like
-- observations break (iv) (`Tensor.AdmissibleHeightExample`): scaling by α costs something.
-- Here (iv) is replaced by a *cost law*
--
--   (iv′)  G(α • T) ≤ w α * G T          for α ≠ 0,
--
-- where w : Scalar → ℕ is the coefficient cost (for example 2^height of α).  With (i), (ii)
-- and (iv′) only:
--
--   `graded-transfer`   G(B^⊗m) ≤ x^m,     x = Σᵢ wαᵢ * G Cᵢ,
--
-- the same induction as in the scale-invariant case, with each term charged its coefficient
-- cost once per factor.  The distortion is therefore exactly the cost of the fixed-power
-- certificate: after taking m-th roots the bound is x^(1/m·m) per block, constant in m.
-- `uniform-cost` states the consequence for a cost bounded by c on all coefficients used:
-- x ≤ c * Σᵢ G Cᵢ.  This is the graded analogue (not an elimination of the coefficients)
-- of the transfer step in Christandl–Hoeberechts–Nieuwboer–Vrana–Zuiddam,
-- arXiv:2411.15789v2; the original-source statement was not re-read here.
-- Closure stability does not follow: the cost w stays in the bound.
--
-- Relation to the scale-invariant case.  An admissible F satisfies (iv′) with w ≡ 1, and
-- `Tensor.CertificateTransfer.transfer` is recovered as `admissible-transfer`.
-- The cost of a rational Cramer certificate (heights of αᵢ) is an input w, not computed here.
open import Tensor.AdmissibleFunctional using (AdmissibleFunctional)
module Tensor.GradedTransfer (A : AdmissibleFunctional) where

open AdmissibleFunctional A
open import Tensor.CertificateTransfer A using (_⊛_; _⊗^_; Dec)
import Tensor.CertificateTransfer A as CT
open import Data.Product.Base using (Σ; _,_; _×_)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _≤_; _^_)
open import Data.Nat.Properties using (*-monoʳ-≤; *-monoˡ-≤; +-mono-≤; ≤-trans; ≤-reflexive; *-assoc; *-distribʳ-+; *-identityˡ; +-identityʳ; *-comm)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)
open import Relation.Binary.Structures using (IsEquivalence)

-- A graded functional: (i), (ii), invariance, (iv′), unit bound.
record GradedFunctional : Set where
  field
    w      : Scalar → ℕ
    G      : ∀ {n} → Pow n → ℕ
    G-cong : ∀ {n} {S T : Pow n} → S ≈ T → G S ≡ G T
    G-add  : ∀ {n} (S T : Pow n) → G (S ⊞ T) ≤ G S + G T
    G-mul  : ∀ {n m} (S : Pow n) (U : Pow m) → G (S ⊗ U) ≤ G S * G U
    G-cost : ∀ {n} α (T : Pow n) → Nonzero α → G (α • T) ≤ w α * G T
    G-unit : G unit ≤ 1

module Transfer (Γ : GradedFunctional) where
  open GradedFunctional Γ

  -- `DecW B x`: B is a combination of terms αᵢ • Cᵢ (αᵢ ≠ 0) with Σᵢ wαᵢ * G Cᵢ = x.
  data DecW {k} : Pow k → ℕ → Set where
    term : ∀ {B} α (C : Pow k) → Nonzero α → B ≈ α • C → DecW B (w α * G C)
    plus : ∀ {B} {B₁ B₂ : Pow k} {x₁ x₂} → B ≈ B₁ ⊞ B₂ → DecW B₁ x₁ → DecW B₂ x₂ → DecW B (x₁ + x₂)

  -- Multiplying a certified combination by U costs the graded mass times G U.
  decw-mul : ∀ {k j} {B : Pow k} {x} → DecW B x → (U : Pow j) → G (B ⊗ U) ≤ x * G U
  decw-mul (term {B} α C nz e) U =
    ≤-trans (≤-reflexive (trans (G-cong (⊗-congˡ e)) (G-cong (⊗-scale α C U))))
      (≤-trans (G-cost α (C ⊗ U) nz)
        (≤-trans (*-monoʳ-≤ (w α) (G-mul C U))
                 (≤-reflexive (sym (*-assoc (w α) (G C) (G U))))))
  decw-mul (plus {B} {B₁} {B₂} {x₁} {x₂} e d₁ d₂) U =
    ≤-trans (≤-reflexive (G-cong (E.trans (⊗-congˡ e) (⊗-distrib B₁ B₂ U))))
      (≤-trans (G-add (B₁ ⊗ U) (B₂ ⊗ U))
        (≤-trans (+-mono-≤ (decw-mul d₁ U) (decw-mul d₂ U))
                 (≤-reflexive (sym (*-distribʳ-+ (G U) x₁ x₂)))))
    where module E = IsEquivalence (≈-equiv {_})

  -- G(B^⊗m) ≤ x^m.
  graded-transfer : ∀ {k} {B : Pow k} {x} → DecW B x → ∀ m → G (B ⊗^ m) ≤ x ^ m
  graded-transfer d zero    = G-unit
  graded-transfer {B = B} {x} d (suc m) =
    ≤-trans (decw-mul d (B ⊗^ m)) (*-monoʳ-≤ x (graded-transfer d m))

  -- Monotone in the certificate mass.
  graded-transfer-≤ : ∀ {k} {B : Pow k} {x y} → DecW B x → x ≤ y → ∀ m → G (B ⊗^ m) ≤ y ^ m
  graded-transfer-≤ d x≤y m =
    ≤-trans (graded-transfer d m) (^-mono x≤y m)
    where
    open import Data.Nat.Properties using (^-monoˡ-≤)
    ^-mono : ∀ {a b} → a ≤ b → ∀ m → a ^ m ≤ b ^ m
    ^-mono a≤b m = ^-monoˡ-≤ m a≤b

  -- A single term with cost at most c: G(B^⊗m) ≤ (c * G C)^m.
  uniform-cost : ∀ {k} {B : Pow k} α (C : Pow k) (nz : Nonzero α) → B ≈ α • C →
    ∀ c → w α ≤ c → ∀ m → G (B ⊗^ m) ≤ (c * G C) ^ m
  uniform-cost α C nz e c wc =
    graded-transfer-≤ (term α C nz e) (*-monoˡ-≤ (G C) wc)

-- Every admissible functional is graded with unit cost, and the graded theorem returns
-- the scale-invariant `transfer`.
admissible : GradedFunctional
admissible = record
  { w = λ _ → 1
  ; G = F
  ; G-cong = F-cong
  ; G-add = add
  ; G-mul = mul
  ; G-cost = λ α T nz → ≤-reflexive (trans (scale α T nz) (sym (+-identityʳ _)))
  ; G-unit = unit-F
  }

private module TA = Transfer admissible

-- A scale-invariant certificate is a unit-cost graded certificate of equal mass.
dec→decw : ∀ {k} {B : Pow k} {x} → Dec B x → Σ ℕ λ y → TA.DecW B y × y ≡ x
dec→decw (CT.term α C nz e) = _ , TA.term α C nz e , +-identityʳ _
dec→decw (CT.plus e d₁ d₂) with dec→decw d₁ | dec→decw d₂
... | y₁ , g₁ , q₁ | y₂ , g₂ , q₂ = _ , TA.plus e g₁ g₂ , cong₂ _+_ q₁ q₂
  where open import Relation.Binary.PropositionalEquality using (cong₂)

-- `Tensor.CertificateTransfer.transfer`, re-derived from the graded theorem.
admissible-transfer : ∀ {k} {B : Pow k} {x} → Dec B x → ∀ m → F (B ⊗^ m) ≤ x ^ m
admissible-transfer d m with dec→decw d
... | y , g , refl = TA.graded-transfer g m
