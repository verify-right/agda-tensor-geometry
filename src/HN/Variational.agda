{-# OPTIONS --safe --without-K #-}
-- Variational characterisation of an HN flag H among integer-graded flags F.
--
-- With J(F) = ‖F‖² − 2 ID(F) (the objective E of Cornut, Prop. 2.12, scaled by N = denom H),
-- `HN.Objective` proves   J(F) − J(H) = D2(H,F) + 2 (pair(H,F) − ID(F)),   ID(F) ≤ pair(H,F),
-- and ID(H) = ‖H‖². This module reads off the consequences, using that H is given by the
-- constructive producer (no minimising sequence or completeness is needed):
--   `minimal`      J(H) ≤ J(F)                                     H minimises J;
--   `gap`          D2(H,F) ≤ J(F) − J(H)                          quantitative minimality;
--   `optimal`      J(F) ≤ J(H) ⇒ D2(H,F) = 0 and pair(H,F) = ID(F);
--   `grades-match` J(F) ≤ J(H) ⇒ every cell of positive joint multiplicity has equal H- and
--                   F-grades: a minimiser has the slopes of H on every graded piece it shares with H.
-- Equivalence of "F minimises J" with "the graded factors of F are semistable of the right
-- slopes" is not proved here: the direction from semistability is `HN.Uniqueness`; the converse
-- (a minimiser's factors are semistable) is open.
open import Relation.Binary.Lattice.Bundles using (Lattice)
module HN.Variational {c ℓ₁ ℓ₂} (L : Lattice c ℓ₁ ℓ₂) where

open Lattice L renaming (Carrier to A)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc) renaming (_<_ to _<ₙ_)
open import Data.Integer.Base using (ℤ; +_; _+_; _-_; _*_; 0ℤ) renaming (_≤_ to _≤ᶻ_)
open import Data.Integer.Properties using (0≤i-j⇒j≤i; i≤j⇒i-j≤0; +-mono-≤; i-j≡0⇒i≡j; i*j≡0⇒i≡0∨j≡0; ≤-trans; ≤-reflexive; ≤-antisym; +-monoʳ-≤; +-monoˡ-≤; +-identityʳ; *-monoˡ-≤-nonNeg; i≤j⇒0≤j-i; *-zeroʳ)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality as PE using (_≡_)
open import Lattice.Valued L using (Valuation; Strict; module Valuation)
import HN.Series L as Ser
import HN.Flag L as FL
import HN.Objective L as Obj
open import Lattice.PolarizationZero using (nonneg-zero; D2-zero)
import Lattice.Polarization as Pol

module Core (V : Valuation) (strict : Strict V)
            (D : A → ℤ) (D-cong : ∀ {x y} → x ≈ y → D x ≡ D y) (D-super : ∀ x y → D x + D y ≤ᶻ D (x ∧ y) + D (x ∨ y))
            {a b : A} where
  open Valuation V
  module S = Ser.Core V strict D D-cong D-super
  module F = FL.Core V strict D D-cong D-super
  module O = Obj.Core V strict D D-cong D-super

  module Against (h : S.HN a b) (Fc : ℕ → A) (Fup : ∀ j → Fc j ≤ Fc (suc j)) (nq : ℕ) (g : ℕ → ℤ)
                 (Flo : ∀ j → a ≤ Fc j) (Fhi : ∀ j → Fc j ≤ b) (F0 : Fc 0 ≤ a) (Fn : b ≤ Fc nq)
                 (desc : ∀ k → g (suc k) ≤ᶻ g k) where
    module P = O.Pairing h Fc Fup
    module Q = P.Graded nq g
    module E = Q.Flag Flo Fhi F0 Fn desc

    J JH : ℤ
    J = E.normF - (+ 2) * Q.ID
    JH = E.normH - (+ 2) * E.IDH

    d2≥0 : 0ℤ ≤ᶻ E.D2
    d2≥0 = Pol.D2-nonneg (F.lenH h) nq P.mt P.Rk P.Sk (F.gradeH h) g

    pair≥ID : 0ℤ ≤ᶻ (+ 2) * (Q.pairH - Q.ID)
    pair≥ID = ≤-trans (≤-reflexive (PE.sym (*-zeroʳ (+ 2)))) (*-monoˡ-≤-nonNeg (+ 2) (i≤j⇒0≤j-i E.pair-ge-ID))

    gap : E.D2 ≤ᶻ J - JH
    gap = E.objective-gap

    -- H minimises J
    minimal : JH ≤ᶻ J
    minimal = 0≤i-j⇒j≤i (≤-trans d2≥0 gap)

    -- J(F) ≤ J(H) forces D2 = 0 and pair = ID
    optimal : J ≤ᶻ JH → E.D2 ≡ 0ℤ × Q.pairH ≡ Q.ID
    optimal le = d2z , pairID
      where
      sum≤0 : E.D2 + (+ 2) * (Q.pairH - Q.ID) ≤ᶻ 0ℤ
      sum≤0 = ≤-trans (≤-reflexive (PE.sym E.J-gap)) (i≤j⇒i-j≤0 le)
      sum≥0 : 0ℤ ≤ᶻ E.D2 + (+ 2) * (Q.pairH - Q.ID)
      sum≥0 = ≤-trans (≤-reflexive (PE.sym (+-identityʳ 0ℤ))) (+-mono-≤ d2≥0 pair≥ID)
      split = nonneg-zero _ _ d2≥0 pair≥ID (≤-antisym sum≤0 sum≥0)
      d2z = proj₁ split
      pairID : Q.pairH ≡ Q.ID
      pairID with i*j≡0⇒i≡0∨j≡0 (+ 2) (proj₂ split)
      ... | inj₁ ()
      ... | inj₂ z = i-j≡0⇒i≡j _ _ z

    -- a minimiser has H's slope on every graded piece it shares with H
    grades-match : J ≤ᶻ JH → ∀ i j → i <ₙ F.lenH h → j <ₙ nq → P.mt i j ≡ 0 ⊎ F.gradeH h i ≡ g j
    grades-match le = D2-zero (F.lenH h) nq P.mt P.Rk P.Sk (F.gradeH h) g (proj₁ (optimal le))
