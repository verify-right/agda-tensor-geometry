{-# OPTIONS --safe --without-K #-}
-- Objective gap of an HN flag against an integer-graded flag.
--
-- H: an HN series from a to b, with integer grades hᵢ = (N/rᵢ)dᵢ (N = Π rᵢ), i.e. the slopes scaled by N.
-- F: an ascending flag a ≈ F₀ ≤ F₁ ≤ … ≤ F_n ≈ b with integer grades gⱼ not increasing in j.
-- With the joint multiplicities mᵢⱼ of H and F (`Lattice.JointGrade`) put
--     pair(H,F) = Σ mᵢⱼ hᵢ gⱼ,      D2(H,F) = Σ mᵢⱼ (hᵢ − gⱼ)²,
--     ID(F)     = Σⱼ gⱼ · N (D Fⱼ₊₁ − D Fⱼ)   (integrated degree, scaled by N),
--     J(F)      = norm²(F) − 2 ID(F).
-- Results:  pair(H,F) ≥ ID(F)                       (`pair-ge-ID`),
--           ID(H) = norm²(H),
--           J(F) − J(H) = D2(H,F) + 2 (pair(H,F) − ID(F)) ≥ D2(H,F).
-- The proof of `pair-ge-ID` is chainwise dominance `N(D x − D a) ≤ Σᵢ hᵢ uᵢ(x)` plus summation by parts.
-- Neither CAT(0) geometry nor an adapted basis is used. Source: Cornut §6.3–6.4; Alpöge,
-- Filtrations/J/JointPairingSuperadditivity.lean (`pairing_eq_integrated_degree`).
open import Relation.Binary.Lattice.Bundles using (Lattice)
module HN.Objective {c ℓ₁ ℓ₂} (L : Lattice c ℓ₁ ℓ₂) where

open Lattice L renaming (Carrier to A)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _∸_) renaming (_*_ to _*ₙ_; _<_ to _<ₙ_)
open import Data.Nat.Properties using (m+n∸n≡m)
open import Data.Integer.Base using (ℤ; +_; _+_; _-_; _*_; 0ℤ; -_; 1ℤ) renaming (_≤_ to _≤ᶻ_)
open import Data.Integer.Properties using (≤-trans; ≤-reflexive; pos-*; pos-+; +-mono-≤)
open import Data.Integer.Tactic.RingSolver
open import Data.Product.Base using (proj₁; proj₂)
open import Relation.Binary.PropositionalEquality as PE using (_≡_)
open import Lattice.Valued L using (Valuation; Strict; module Valuation)
open import Finite.SumZ
open import Finite.Abel
import HN.Slope L as S
import HN.Series L as Ser
import HN.Chainwise L as CW
import HN.Flag L as FL
import HN.Uniqueness L as U
import Lattice.ModularLaw L as ML
import Lattice.JointGrade as JG
import Lattice.Polarization as Pol

module Core (V : Valuation) (strict : Strict V)
         (D : A → ℤ) (D-cong : ∀ {x y} → x ≈ y → D x ≡ D y)
         (D-super : ∀ x y → D x + D y ≤ᶻ D (x ∧ y) + D (x ∨ y)) where
  open Valuation V
  open S.Core V strict D D-cong D-super
  open Ser.Core V strict D D-cong D-super
  open CW.Core V strict D D-cong D-super
  open FL.Core V strict D D-cong D-super
  open U.Core V strict D D-cong D-super using (ρ-cong)

  meet-below : ∀ {x y} → x ≤ y → ρ (x ∧ y) ≡ ρ x
  meet-below x≤y = ρ-cong (antisym (x∧y≤x _ _) (∧-greatest refl x≤y))

  meet-above : ∀ {x y} → y ≤ x → ρ (x ∧ y) ≡ ρ y
  meet-above y≤x = ρ-cong (antisym (x∧y≤y _ _) (∧-greatest y≤x refl))

  zero-diff : ∀ z → z - z ≡ 0ℤ
  zero-diff = solve-∀

  -- Below the base all increments vanish.
  W-below : ∀ {p q a b} (h : HNFrom p q a b) x → x ≤ a → wsumC h x ≡ 0ℤ
  W-below (nilF _) x _ = PE.refl
  W-below {a = a} (stepF {m = m} sem _ _ rest) x x≤a =
    PE.trans (PE.cong₂ _+_ (PE.cong (λ t → (+ denom rest) * dg a m * t)
                (PE.trans (PE.cong₂ _-_ (meet-below x≤m) (meet-below x≤a)) (zero-diff (ρ x))))
              (PE.cong (λ t → (+ rk a m) * t) (W-below rest x x≤m)))
      (z₂ (+ denom rest * dg a m) (+ rk a m))
    where x≤m = trans x≤a (proj₁ (proj₁ sem))
          z₂ : ∀ u r → u * 0ℤ + r * 0ℤ ≡ 0ℤ
          z₂ = solve-∀

  -- At the top the weighted sum is exact: N (D b − D a).
  W-top : ∀ {p q a b} (h : HNFrom p q a b) x → b ≤ x → wsumC h x ≡ (+ denom h) * (D b - D a)
  W-top {a = a} {b} (nilF a≈b) x _ = PE.sym (PE.trans (PE.cong (λ t → (+ 1) * (D b - t)) (D-cong a≈b)) (z (D b)))
    where z : ∀ d → (+ 1) * (d - d) ≡ 0ℤ
          z = solve-∀
  W-top {a = a} {b} (stepF {m = m} sem m≤b _ rest) x b≤x =
    PE.trans (PE.cong₂ _+_ (PE.cong (λ t → (+ denom rest) * dg a m * t)
                 (PE.trans (PE.cong₂ _-_ (meet-above (trans m≤b b≤x)) (meet-above a≤x)) (PE.sym (cast a≤m))))
               (PE.cong (λ t → (+ rk a m) * t) (W-top rest x b≤x)))
      (PE.trans (top-ring (+ denom rest) (D m) (D a) (D b) (+ rk a m))
        (PE.cong (λ t → t * (D b - D a)) (PE.sym (pos-* (rk a m) (denom rest)))))
    where a≤m = proj₁ (proj₁ sem)
          a≤x = trans a≤m (trans m≤b b≤x)
          top-ring : ∀ n dm da db k → n * (dm - da) * k + k * (n * (db - dm)) ≡ (k * n) * (db - da)
          top-ring = solve-∀

  -- Chainwise defect E x = Σᵢ hᵢ uᵢ(x) − N (D x − D a): nonnegative on [a, b].
  E : ∀ {p q a b} → HNFrom p q a b → A → ℤ
  E {a = a} h x = wsumC h x - (+ denom h) * (D x - D a)

  E-nonneg : ∀ {p q a b} (h : HNFrom p q a b) x → a ≤ x → x ≤ b → 0ℤ ≤ᶻ E h x
  E-nonneg h x a≤x x≤b = nonneg-diff (PE.subst ((+ denom h) * (D x - _) ≤ᶻ_) (wsum≡wsumC h x a≤x) (chainwise h x a≤x x≤b))
    where nonneg-diff : ∀ {u v : ℤ} → u ≤ᶻ v → 0ℤ ≤ᶻ v - u
          nonneg-diff = Data.Integer.Properties.i≤j⇒0≤j-i

  E-bot : ∀ {p q a b} (h : HNFrom p q a b) x → x ≤ a → a ≤ x → E h x ≡ 0ℤ
  E-bot {a = a} h x x≤a a≤x = PE.trans (PE.cong₂ _-_ (W-below h x x≤a) (PE.cong (λ t → (+ denom h) * (t - D a)) (D-cong (antisym x≤a a≤x))))
    (z (+ denom h) (D a))
    where z : ∀ n d → 0ℤ - n * (d - d) ≡ 0ℤ
          z = solve-∀

  E-top : ∀ {p q a b} (h : HNFrom p q a b) x → b ≤ x → x ≤ b → E h x ≡ 0ℤ
  E-top {a = a} {b} h x b≤x x≤b = PE.trans (PE.cong₂ _-_ (W-top h x b≤x) (PE.cong (λ t → (+ denom h) * (t - D a)) (D-cong (antisym x≤b b≤x))))
    (z (+ denom h) (D b - D a))
    where z : ∀ n d → n * d - n * d ≡ 0ℤ
          z = solve-∀

  ------------------------------------------------------------------------
  -- The pairing of an HN flag with a graded flag F, as a sum over F.

  val-comm : ∀ x y → val (x ∧ y) ≡ val (y ∧ x)
  val-comm x y = Data.Nat.Properties.≤-antisym (val-mono (∧-greatest (x∧y≤y _ _) (x∧y≤x _ _))) (val-mono (∧-greatest (x∧y≤y _ _) (x∧y≤x _ _)))

  module Pairing {a b} (h : HNFrom 1ℤ 0 a b) (Fc : ℕ → A)
                 (Fup : ∀ j → Fc j ≤ Fc (suc j)) where
    C : ℕ → A
    C = chainH h
    mt : ℕ → ℕ → ℕ
    mt = JG.Chains.m L V C Fc (chain-up h) Fup

    -- r i j = val (C i ∧ F j); as ρ (F j ∧ C i)
    rF : ℕ → ℕ → ℤ
    rF i j = ρ (Fc j ∧ C i)

    rN : ℕ → ℕ → ℕ
    rN i j = val (C i ∧ Fc j)

    rF≡ : ∀ i j → rF i j ≡ + rN i j
    rF≡ i j = PE.cong +_ (val-comm (Fc j) (C i))

    lin : ∀ m x y z w → m + x + y ≡ z + w → m ≡ (z - x) - (y - w)
    lin m x y z w e = PE.trans (r₁ m x y) (PE.trans (PE.cong (λ t → t - x - y) e) (r₂ x y z w))
      where r₁ : ∀ m x y → m ≡ (m + x + y) - x - y
            r₁ = solve-∀
            r₂ : ∀ x y z w → (z + w) - x - y ≡ (z - x) - (y - w)
            r₂ = solve-∀

    cellN : ∀ i j → (+ mt i j) + (+ rN i (suc j)) + (+ rN (suc i) j) ≡ (+ rN (suc i) (suc j)) + (+ rN i j)
    cellN i j = PE.trans (PE.cong (λ t → t + + rN (suc i) j) (PE.sym (pos-+ (mt i j) (rN i (suc j)))))
      (PE.trans (PE.sym (pos-+ (mt i j ℕ.+ rN i (suc j)) (rN (suc i) j)))
        (PE.trans (PE.cong +_ (JG.Chains.balanced L V C Fc (chain-up h) Fup i j)) (pos-+ (rN (suc i) (suc j)) (rN i j))))

    cell : ∀ i j → + mt i j ≡ (rF (suc i) (suc j) - rF i (suc j)) - (rF (suc i) j - rF i j)
    cell i j = PE.trans (lin (+ mt i j) (+ rN i (suc j)) (+ rN (suc i) j) (+ rN (suc i) (suc j)) (+ rN i j) (cellN i j))
      (PE.sym (PE.cong₂ _-_ (PE.cong₂ _-_ (rF≡ (suc i) (suc j)) (rF≡ i (suc j))) (PE.cong₂ _-_ (rF≡ (suc i) j) (rF≡ i j))))

    W : A → ℤ
    W = wsumC h

    u : A → ℕ → ℤ
    u x i = ρ (x ∧ C (suc i)) - ρ (x ∧ C i)

    -- Σᵢ mᵢⱼ hᵢ = W(F_{j+1}) − W(F_j)
    column : ∀ j → sumZ (lenH h) (λ i → (+ mt i j) * gradeH h i) ≡ W (Fc (suc j)) - W (Fc j)
    column j = PE.trans (sumZ-cong (lenH h) (λ i _ → PE.trans (PE.cong (λ t → t * gradeH h i) (cell i j)) (r (gradeH h i) (rF (suc i) (suc j)) (rF i (suc j)) (rF (suc i) j) (rF i j))))
        (PE.trans (sumZ-sub (lenH h) (λ i → gradeH h i * u (Fc (suc j)) i) (λ i → gradeH h i * u (Fc j) i))
          (PE.cong₂ _-_ (PE.sym (wsumC-sum h (Fc (suc j)))) (PE.sym (wsumC-sum h (Fc j)))))
      where r : ∀ g x y z w → ((x - y) - (z - w)) * g ≡ g * (x - y) - g * (z - w)
            r = solve-∀

    Rk : ℕ → ℕ
    Rk = rankH h
    Sk : ℕ → ℕ
    Sk j = val (Fc (suc j)) ∸ val (Fc j)

    K : A → ℤ
    K x = (+ denom h) * (D x - D a)

    module Graded (nq : ℕ) (g : ℕ → ℤ) where
      pairH : ℤ
      pairH = Pol.pair (lenH h) nq mt Rk Sk (gradeH h) g

      -- integrated degree of F, scaled by N
      ID : ℤ
      ID = sumZ nq (λ j → g j * (K (Fc (suc j)) - K (Fc j)))

      pair-cols : pairH ≡ sumZ nq (λ j → g j * (W (Fc (suc j)) - W (Fc j)))
      pair-cols = PE.trans (sumZ-swap (lenH h) nq (λ i j → + mt i j * gradeH h i * g j))
        (sumZ-cong nq λ j _ →
          PE.trans (sumZ-cong (lenH h) (λ i _ → r (+ mt i j) (gradeH h i) (g j)))
            (PE.trans (sumZ-scale (lenH h) (g j) (λ i → (+ mt i j) * gradeH h i))
              (PE.cong (λ t → g j * t) (column j))))
        where r : ∀ m hh gg → m * hh * gg ≡ gg * (m * hh)
              r = solve-∀

      defect : sumZ nq (λ j → g j * (E h (Fc (suc j)) - E h (Fc j))) ≡ pairH - ID
      defect = PE.trans (sumZ-cong nq λ j _ → r (g j) (W (Fc (suc j))) (K (Fc (suc j))) (W (Fc j)) (K (Fc j)))
        (PE.trans (sumZ-sub nq (λ j → g j * (W (Fc (suc j)) - W (Fc j))) (λ j → g j * (K (Fc (suc j)) - K (Fc j))))
          (PE.cong (λ t → t - ID) (PE.sym pair-cols)))
        where r : ∀ g w′ k′ w k → g * ((w′ - k′) - (w - k)) ≡ g * (w′ - w) - g * (k′ - k)
              r = solve-∀

      module Flag (Flo : ∀ j → a ≤ Fc j) (Fhi : ∀ j → Fc j ≤ b)
                  (F0 : Fc 0 ≤ a) (Fn : b ≤ Fc nq) (desc : ∀ k → g (suc k) ≤ᶻ g k) where

        pair-ge-ID : ID ≤ᶻ pairH
        pair-ge-ID = Data.Integer.Properties.0≤i-j⇒j≤i (PE.subst (0ℤ ≤ᶻ_) defect
          (abel g (λ j → E h (Fc j)) (E-bot h (Fc 0) F0 (Flo 0)) desc (λ k → E-nonneg h (Fc (suc k)) (Flo (suc k)) (Fhi (suc k))) nq
            (E-top h (Fc nq) Fn (Fhi nq))))
