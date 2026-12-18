{-# OPTIONS --safe --without-K #-}
-- Converse of `HN.Variational`, second half: a minimiser is semistable of slope γ/N on each
-- constant-grade stretch [F_p, F_{k+p}] that starts on the HN polygon.
--
--   `polygon-segment`      on the stretch the HN polygon is the line of slope γ:
--                          W x − W F_p = γ (ρx − ρF_p)             (`HN.GradeSegment.segment`);
--   `semistable-interval`  N (D x − D F_p) ≤ γ (ρx − ρF_p) for F_p ≤ x ≤ F_{k+p},
--                          i.e. F_{k+p}/F_p is semistable of slope γ/N, by E x ≥ 0 and E F_p = 0.
-- The start condition E F_p = 0 holds for p = 0 and after each strict drop (`polygon-at-drop`).
-- Grade matching (`HN.Variational.grades-match`) and polygon dominance (`HN.Objective.E-nonneg`)
-- suffice; the additional ingredient is monotonicity of the increments
-- uᵢ(x) = ρ(x∧C_{i+1}) − ρ(x∧C_i), a consequence of the modular law (`HN.NestedLength.Δ-mono`).
open import Relation.Binary.Lattice.Bundles using (Lattice)
module HN.SemistableInterval {c ℓ₁ ℓ₂} (L : Lattice c ℓ₁ ℓ₂) where

open Lattice L renaming (Carrier to A)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc) renaming (_<_ to _<ₙ_; _≤_ to _≤ₙ_; _+_ to _+ₙ_)
open import Data.Integer.Base using (ℤ; +_; _+_; _-_; _*_; 0ℤ) renaming (_≤_ to _≤ᶻ_)
open import Data.Integer.Properties using (0≤i-j⇒j≤i; +-monoˡ-≤; i-j≡0⇒i≡j)
open import Relation.Binary.PropositionalEquality as PE using (_≡_)
open import Lattice.Valued L using (Valuation; Strict; module Valuation)
open import Finite.SumZ using (sumZ)
open import HN.LayerCake using (tel)
import HN.Series L as Ser
import HN.Flag L as FL
import HN.Objective L as Obj
import HN.Variational L as Var
import HN.NestedLength L as NL
import HN.GradeSegment as GS

module Core (V : Valuation) (strict : Strict V)
            (D : A → ℤ) (D-cong : ∀ {x y} → x ≈ y → D x ≡ D y) (D-super : ∀ x y → D x + D y ≤ᶻ D (x ∧ y) + D (x ∨ y))
            {a b : A} where
  open Valuation V
  module S = Ser.Core V strict D D-cong D-super
  module F = FL.Core V strict D D-cong D-super
  module O = Obj.Core V strict D D-cong D-super
  module Vr = Var.Core V strict D D-cong D-super {a} {b}

  module Against (h : S.HN a b) (Fc : ℕ → A) (Fup : ∀ j → Fc j ≤ Fc (suc j)) (nq : ℕ) (g : ℕ → ℤ)
                 (Flo : ∀ j → a ≤ Fc j) (Fhi : ∀ j → Fc j ≤ b) (F0 : Fc 0 ≤ a) (Fn : b ≤ Fc nq)
                 (desc : ∀ k → g (suc k) ≤ᶻ g k) where
    module VA = Vr.Against h Fc Fup nq g Flo Fhi F0 Fn desc
    module P = VA.P

    ρ′ : A → ℤ
    ρ′ x = + val x

    u-mono : ∀ i {x y} → x ≤ y → P.u x i ≤ᶻ P.u y i
    u-mono i {x} {y} x≤y = PE.subst₂ _≤ᶻ_ (fix x) (fix y) (NL.Nested.Δ-mono V (P.C i) (P.C (suc i)) (F.chain-up h i) x≤y)
      where fix : ∀ z → NL.Nested.Δ V (P.C i) (P.C (suc i)) (F.chain-up h i) z ≡ P.u z i
            fix z = PE.cong₂ _-_ (PE.cong +_ (O.val-comm (P.C (suc i)) z)) (PE.cong +_ (O.val-comm (P.C i) z))

    tot : ∀ x → a ≤ x → x ≤ b → sumZ (F.lenH h) (P.u x) ≡ ρ′ x - ρ′ a
    tot x a≤x x≤b = PE.trans (tel (λ i → ρ′ (x ∧ P.C i)) (F.lenH h))
      (PE.cong₂ _-_ (O.meet-below (trans x≤b (F.chain-end h))) (O.meet-above a≤x))

    module _ (le : VA.J ≤ᶻ VA.JH) (p : ℕ) (γ : ℤ) where
      module Seg = GS _≤_ (F.lenH h) nq (F.gradeH h) g Fc P.u P.mt P.cell (VA.grades-match le) u-mono
                      P.W (F.wsumC-sum h) ρ′ a b tot p γ

      polygon-segment : ∀ k → k +ₙ p ≤ₙ nq → (∀ m → m <ₙ k → g (m +ₙ p) ≡ γ) →
                        ∀ x → Fc p ≤ x → x ≤ Fc (k +ₙ p) → P.W x - P.W (Fc p) ≡ γ * (ρ′ x - ρ′ (Fc p))
      polygon-segment k kp≤ hγ x Fp≤x x≤Fk =
        Seg.segment k kp≤ hγ (Flo p) (Fhi p) x Fp≤x x≤Fk (trans (Flo p) Fp≤x) (trans x≤Fk (Fhi (k +ₙ p)))

      semistable-interval : ∀ k → k +ₙ p ≤ₙ nq → (∀ m → m <ₙ k → g (m +ₙ p) ≡ γ) → O.E h (Fc p) ≡ 0ℤ →
                            ∀ x → Fc p ≤ x → x ≤ Fc (k +ₙ p) → P.K x - P.K (Fc p) ≤ᶻ γ * (ρ′ x - ρ′ (Fc p))
      semistable-interval k kp≤ hγ Ep x Fp≤x x≤Fk =
        PE.subst (_ ≤ᶻ_) (polygon-segment k kp≤ hγ x Fp≤x x≤Fk)
          (PE.subst (λ t → P.K x - t ≤ᶻ P.W x - P.W (Fc p)) (i-j≡0⇒i≡j _ _ Ep)
            (+-monoˡ-≤ (Data.Integer.Base.- (P.W (Fc p))) Kx≤Wx))
        where Kx≤Wx : P.K x ≤ᶻ P.W x
              Kx≤Wx = 0≤i-j⇒j≤i (O.E-nonneg h x (trans (Flo p) Fp≤x) (trans x≤Fk (Fhi (k +ₙ p))))
