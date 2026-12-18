{-# OPTIONS --safe --without-K #-}
-- Tate twists as slope translations.
--
-- Twisting a degree by n ∈ ℤ replaces D by D′ x = D x + n·ρ x, where ρ = val is the rank. Rank is modular,
-- so D′ is supermodular whenever D is (`super′`, `cong′`), and every cross-multiplied slope defect is
-- unchanged once the slope p/q is translated by n:
--     `twist-G`   G′ a (p + n·q) q x = G a p q x,   G a p q x = q (D x − D a) − p (ρ x − ρ a).
-- Consequences:
--     `twist-max`  p/q is a maximal slope on [a,b] for D iff (p + n q)/q is one for D′ (`untwist-max`);
--     `twist-semistable`  [a,b] semistable for D is semistable for D′, its slope translated by n:
--                  dg′ a b = dg a b + n · rk a b (`dg-twist`).
-- So weak admissibility, read as degree-zero semistability, is preserved by a twist of the degree that
-- shifts the zero: a pair (D, 0) twists to (D′, n). In the abstract valued-lattice model this is a
-- reindexing of slopes, with no change of filtration: every HN-type statement for D transfers to D′ with
-- its slopes translated. This is the finite counterpart of the effect of a Tate twist on slopes of
-- filtered modules; it is not a statement about φ-modules or their Hodge–Pink structure.
open import Relation.Binary.Lattice.Bundles using (Lattice)
module HN.TateTwist {c ℓ₁ ℓ₂} (L : Lattice c ℓ₁ ℓ₂) where

open Lattice L renaming (Carrier to A)
open import Data.Nat.Base using (ℕ)
open import Data.Integer.Base using (ℤ; +_; _+_; _-_; _*_; 0ℤ) renaming (_≤_ to _≤ᶻ_)
import Data.Integer.Properties as ZP
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality as PE using (_≡_)
open import Lattice.Valued L using (Valuation; Strict; module Valuation; val-cong)
import HN.Slope L as S
import HN.Series L as Ser

module Core (V : Valuation) (strict : Strict V)
            (D : A → ℤ) (D-cong : ∀ {x y} → x ≈ y → D x ≡ D y)
            (D-super : ∀ x y → D x + D y ≤ᶻ D (x ∧ y) + D (x ∨ y)) (n : ℤ) where
  open Valuation V
  module S₀ = S.Core V strict D D-cong D-super

  D′ : A → ℤ
  D′ x = D x + n * + val x

  cong′ : ∀ {x y} → x ≈ y → D′ x ≡ D′ y
  cong′ e = PE.cong₂ _+_ (D-cong e) (PE.cong (λ t → n * + t) (val-cong V e))

  super′ : ∀ x y → D′ x + D′ y ≤ᶻ D′ (x ∧ y) + D′ (x ∨ y)
  super′ x y = ZP.≤-trans (ZP.≤-reflexive (split (D x) (D y) n (+ val x) (+ val y)))
    (ZP.≤-trans (ZP.+-monoˡ-≤ (n * (+ val x + + val y)) (D-super x y))
      (ZP.≤-reflexive (PE.trans (PE.cong (λ t → (D (x ∧ y) + D (x ∨ y)) + n * t) rank-eq)
                                (PE.sym (split (D (x ∧ y)) (D (x ∨ y)) n (+ val (x ∧ y)) (+ val (x ∨ y)))))))
    where
    split : ∀ a b m u v → (a + m * u) + (b + m * v) ≡ (a + b) + m * (u + v)
    split = solve-∀
    -- rank is modular: val x + val y = val (x∧y) + val (x∨y)
    rank-eq : + val x + + val y ≡ + val (x ∧ y) + + val (x ∨ y)
    rank-eq = PE.trans (PE.sym (S₀.ρ-modular x y)) (ZP.+-comm (+ val (x ∨ y)) (+ val (x ∧ y)))

  module S₁ = S.Core V strict D′ cong′ super′
  module O = Ser.Core V strict D D-cong D-super
  module N = Ser.Core V strict D′ cong′ super′

  twist-G : ∀ a p q x → S₁.G a (p + n * + q) q x ≡ S₀.G a p q x
  twist-G a p q x = ident (+ q) p n (D x) (D a) (+ val x) (+ val a)
    where
    ident : ∀ q p n Dx Da rx ra → q * ((Dx + n * rx) - (Da + n * ra)) - (p + n * q) * (rx - ra) ≡ q * (Dx - Da) - p * (rx - ra)
    ident = solve-∀

  -- p/q is a maximal slope on [a,b] for D iff (p + n q)/q is one for the twist.
  twist-max : ∀ a b p q → S₀.Max a b p q → S₁.Max a b (p + n * + q) q
  twist-max a b p q m x a≤x x≤b = PE.subst (_≤ᶻ 0ℤ) (PE.sym (twist-G a p q x)) (m x a≤x x≤b)

  untwist-max : ∀ a b p q → S₁.Max a b (p + n * + q) q → S₀.Max a b p q
  untwist-max a b p q m x a≤x x≤b = PE.subst (_≤ᶻ 0ℤ) (twist-G a p q x) (m x a≤x x≤b)

  -- The slope of [a,b] translates by n times its rank.
  dg-twist : ∀ {a b} → a ≤ b → N.dg a b ≡ O.dg a b + n * + O.rk a b
  dg-twist {a} {b} a≤b = PE.trans (ident (D b) (D a) n (+ val b) (+ val a)) (PE.cong (λ t → O.dg a b + n * t) (PE.sym (O.cast a≤b)))
    where
    ident : ∀ Db Da n rb ra → (Db + n * rb) - (Da + n * ra) ≡ (Db - Da) + n * (rb - ra)
    ident = solve-∀

  -- Semistability survives a twist; the slope is translated by n.
  twist-semistable : ∀ {a b} → O.Semistable a b → N.Semistable a b
  twist-semistable {a} {b} (above , m) =
    above , PE.subst (λ p → S₁.Max a b p (O.rk a b)) (PE.sym (dg-twist (proj₁ above))) (twist-max a b (O.dg a b) (O.rk a b) m)

  untwist-semistable : ∀ {a b} → N.Semistable a b → O.Semistable a b
  untwist-semistable {a} {b} (above , m) =
    above , untwist-max a b (O.dg a b) (O.rk a b)
              (PE.subst (λ p → S₁.Max a b p (O.rk a b)) (dg-twist (proj₁ above)) m)
