{-# OPTIONS --safe --without-K #-}
-- Rescaling the degree: an HN series for D is an HN series for c·D (c > 0).
--
-- Every condition of `HNFrom` (semistability, strictly decreasing slopes) compares cross
-- products of degree differences and ranks, so multiplying D by c > 0 multiplies both sides by c.
-- The series has the same breakpoints, length and denominator, and its integer grades are
-- multiplied by c (`gradeS`):   gradeH (scale h) i = c · gradeH h i.
-- This puts the HN flags of two degree functionals on one scale (grades N₁N₂·slope) for the
-- comparison of `HN.Stability`.
open import Relation.Binary.Lattice.Bundles using (Lattice)
module HN.Rescale {c ℓ₁ ℓ₂} (L : Lattice c ℓ₁ ℓ₂) where

open Lattice L renaming (Carrier to A)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Integer.Base using (ℤ; +_; _+_; _-_; _*_; 0ℤ; 1ℤ) renaming (_≤_ to _≤ᶻ_; _<_ to _<ᶻ_)
open import Data.Integer.Properties using (≤-trans; ≤-reflexive; *-monoˡ-≤-nonNeg; *-monoˡ-<-pos; *-zeroʳ)
open import Data.Integer.Tactic.RingSolver
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality as PE using (_≡_)
open import Lattice.Valued L using (Valuation; Strict; module Valuation)
import HN.Slope L as S
import HN.Series L as Ser
import HN.Chainwise L as CW
import HN.Flag L as FL

module Core (V : Valuation) (strict : Strict V)
         (D : A → ℤ) (D-cong : ∀ {x y} → x ≈ y → D x ≡ D y)
         (D-super : ∀ x y → D x + D y ≤ᶻ D (x ∧ y) + D (x ∨ y))
         (k : ℕ) where
  -- the multiplier is c = k + 1
  m : ℤ
  m = + suc k

  D′ : A → ℤ
  D′ x = m * D x

  D′-cong : ∀ {x y} → x ≈ y → D′ x ≡ D′ y
  D′-cong e = PE.cong (m *_) (D-cong e)

  private
    super-eq′ : ∀ m a b → m * (a + b) ≡ m * a + m * b
    super-eq′ = solve-∀

  D′-super : ∀ x y → D′ x + D′ y ≤ᶻ D′ (x ∧ y) + D′ (x ∨ y)
  D′-super x y = ≤-trans (≤-reflexive (PE.sym (super-eq′ m (D x) (D y))))
    (≤-trans (*-monoˡ-≤-nonNeg m (D-super x y)) (≤-reflexive (super-eq′ m (D (x ∧ y)) (D (x ∨ y)))))

  module O = Ser.Core V strict D D-cong D-super
  module N = Ser.Core V strict D′ D′-cong D′-super
  module OS = S.Core V strict D D-cong D-super
  module NS = S.Core V strict D′ D′-cong D′-super
  module OC = CW.Core V strict D D-cong D-super
  module NC = CW.Core V strict D′ D′-cong D′-super
  module OF = FL.Core V strict D D-cong D-super
  module NF = FL.Core V strict D′ D′-cong D′-super
  open Valuation V

  private
    dg-law : ∀ m x y → m * x - m * y ≡ m * (x - y)
    dg-law = solve-∀
    G-law : ∀ m q x a p r → q * (m * x - m * a) - (m * p) * r ≡ m * (q * (x - a) - p * r)
    G-law = solve-∀
    lhs-law : ∀ m x a q → (m * x - m * a) * q ≡ m * ((x - a) * q)
    lhs-law = solve-∀
    rhs-law : ∀ m p r → (m * p) * r ≡ m * (p * r)
    rhs-law = solve-∀

  dg-eq : ∀ a x → N.dg a x ≡ m * O.dg a x
  dg-eq a x = dg-law m (D x) (D a)

  scale-sem : ∀ {a x} → O.Semistable a x → N.Semistable a x
  scale-sem {a} {x} (lt , mx) = lt , λ y a≤y y≤x →
    PE.subst (_≤ᶻ 0ℤ) (PE.sym (PE.trans (PE.cong (λ t → NS.G a t (O.rk a x) y) (dg-eq a x))
                                  (G-law m (+ O.rk a x) (D y) (D a) (O.dg a x) (OS.ρ y - OS.ρ a))))
      (≤-trans (*-monoˡ-≤-nonNeg m (mx y a≤y y≤x)) (≤-reflexive (*-zeroʳ m)))

  scale : ∀ {p q p′ a b} → p′ ≡ m * p → O.HNFrom p q a b → N.HNFrom p′ q a b
  scale e (O.nilF eq) = N.nilF eq
  scale {p} {q} {p′} {a} e (O.stepF {m = x} sem x≤b ok rest) =
    N.stepF (scale-sem sem) x≤b ok′ (scale (dg-eq a x) rest)
    where
    ok′ : (D′ x - D′ a) * (+ q) <ᶻ p′ * (OS.ρ x - OS.ρ a)
    ok′ = PE.subst₂ _<ᶻ_ (PE.sym (lhs-law m (D x) (D a) (+ q))) (PE.sym (PE.trans (PE.cong (_* (OS.ρ x - OS.ρ a)) e) (rhs-law m p _)))
            (*-monoˡ-<-pos m ok)

  scale-top : ∀ {a b} → O.HN a b → N.HN a b
  scale-top (O.nilF eq) = N.nilF eq
  scale-top (O.stepF {m = x} sem x≤b _ rest) =
    N.stepF (scale-sem sem) x≤b (N.top-ok _ _ x (proj₁ sem) x≤b) (scale (dg-eq _ x) rest)

  ------------------------------------------------------------------
  -- Invariants of the rescaled series.

  lenS : ∀ {p q p′ a b} (e : p′ ≡ m * p) (h : O.HNFrom p q a b) → NF.lenH (scale e h) ≡ OF.lenH h
  lenS e (O.nilF _) = PE.refl
  lenS e (O.stepF _ _ _ rest) = PE.cong suc (lenS _ rest)

  chainS : ∀ {p q p′ a b} (e : p′ ≡ m * p) (h : O.HNFrom p q a b) i → NF.chainH (scale e h) i ≡ OF.chainH h i
  chainS e (O.nilF _) zero = PE.refl
  chainS e (O.nilF _) (suc _) = PE.refl
  chainS e (O.stepF _ _ _ rest) zero = PE.refl
  chainS e (O.stepF _ _ _ rest) (suc i) = chainS _ rest i

  denomS : ∀ {p q p′ a b} (e : p′ ≡ m * p) (h : O.HNFrom p q a b) → NC.denom (scale e h) ≡ OC.denom h
  denomS e (O.nilF _) = PE.refl
  denomS e (O.stepF {a} {x} _ _ _ rest) = PE.cong (O.rk a x ℕ.*_) (denomS _ rest)

  gradeS : ∀ {p q p′ a b} (e : p′ ≡ m * p) (h : O.HNFrom p q a b) i →
           NF.gradeH (scale e h) i ≡ m * OF.gradeH h i
  gradeS e (O.nilF _) i = PE.sym (*-zeroʳ m)
  gradeS e (O.stepF {a} {x} _ _ _ rest) zero =
    PE.trans (PE.cong₂ (λ n d → (+ n) * d) (denomS _ rest) (dg-eq a x)) (swap (+ OC.denom rest) m (O.dg a x))
    where swap : ∀ n m d → n * (m * d) ≡ m * (n * d)
          swap = solve-∀
  gradeS e (O.stepF {a} {x} _ _ _ rest) (suc i) =
    PE.trans (PE.cong (λ t → (+ O.rk a x) * t) (gradeS _ rest i)) (swap (+ O.rk a x) m (OF.gradeH rest i))
    where swap : ∀ n m d → n * (m * d) ≡ m * (n * d)
          swap = solve-∀

  -- the same for the top-level rescaling
  lenT : ∀ {a b} (h : O.HN a b) → NF.lenH (scale-top h) ≡ OF.lenH h
  lenT (O.nilF _) = PE.refl
  lenT (O.stepF _ _ _ rest) = PE.cong suc (lenS _ rest)

  chainT : ∀ {a b} (h : O.HN a b) i → NF.chainH (scale-top h) i ≡ OF.chainH h i
  chainT (O.nilF _) zero = PE.refl
  chainT (O.nilF _) (suc _) = PE.refl
  chainT (O.stepF _ _ _ rest) zero = PE.refl
  chainT (O.stepF _ _ _ rest) (suc i) = chainS _ rest i

  denomT : ∀ {a b} (h : O.HN a b) → NC.denom (scale-top h) ≡ OC.denom h
  denomT (O.nilF _) = PE.refl
  denomT (O.stepF {a} {x} _ _ _ rest) = PE.cong (O.rk a x ℕ.*_) (denomS _ rest)

  gradeT : ∀ {a b} (h : O.HN a b) i → NF.gradeH (scale-top h) i ≡ m * OF.gradeH h i
  gradeT (O.nilF _) i = PE.sym (*-zeroʳ m)
  gradeT (O.stepF {a} {x} _ _ _ rest) zero =
    PE.trans (PE.cong₂ (λ n d → (+ n) * d) (denomS _ rest) (dg-eq a x)) (swap (+ OC.denom rest) m (O.dg a x))
    where swap : ∀ n m d → n * (m * d) ≡ m * (n * d)
          swap = solve-∀
  gradeT (O.stepF {a} {x} _ _ _ rest) (suc i) =
    PE.trans (PE.cong (λ t → (+ O.rk a x) * t) (gradeS _ rest i)) (swap (+ O.rk a x) m (OF.gradeH rest i))
    where swap : ∀ n m d → n * (m * d) ≡ m * (n * d)
          swap = solve-∀
