{-# OPTIONS --safe --without-K #-}
-- Dominance and uniqueness of Harder–Narasimhan series.
--
-- Let a series from a to b have first step [a, m] of slope λ = dg/rk and later slopes < λ.
-- Dominance: every x in [a, b] has slope(a, x) ≤ λ, with equality only for x ≤ m.
--   Proof (induction on the series). Put w = x ∧ m and y = x ∨ m. Supermodularity of D and
--   modularity of ρ give G(x) + G(m) ≤ G(w) + G(y), where G = G a dg rk vanishes at m.
--   G(w) ≤ 0 by semistability of [a, m]; G(y) = G_m(y) < 0 unless y ≈ m, by the induction
--   hypothesis for the rest of the series (its slopes lie below λ). Hence G(x) ≤ 0, and
--   G(x) = 0 forces y ≈ m, i.e. x ≤ m.
-- Consequences: every HN series satisfies the slope bound `Ok` of its predecessor (`hn-ok`);
-- the first breakpoint is the greatest element of maximal slope (`Step.bound`, `Step.greatest`);
-- two HN series of [a, b] have ≈-equal breakpoints (`uniq`).
-- The argument is the "dominance" proof of Cornut's Harder–Narasimhan construction, replacing
-- the chain projection u_i = ρ(x∧c_i) − ρ(x∧c_{i−1}) by induction on the series.
open import Relation.Binary.Lattice.Bundles using (Lattice)
module HN.Uniqueness {c ℓ₁ ℓ₂} (L : Lattice c ℓ₁ ℓ₂) where

open Lattice L renaming (Carrier to A)
open import Level using (_⊔_)
open import Data.Nat.Base as ℕ using (ℕ; _∸_) renaming (_<_ to _<ₙ_; _≤_ to _≤ₙ_)
open import Data.Integer.Base using (+<+; ℤ; +_; _+_; _-_; _*_; 0ℤ; -_; positive; nonNegative) renaming (_≤_ to _≤ᶻ_; _<_ to _<ᶻ_)
open import Data.Integer.Properties using (≤-trans; ≤-antisym; ≤-reflexive; <-irrefl; <-≤-trans; ≤-<-trans; <⇒≤; i≤j⇒i-j≤0; i-j≤0⇒i≤j; +-mono-≤; +-mono-≤-<; +-monoˡ-<; +-identityʳ; +-inverseʳ; neg-involutive; neg-mono-≤; *-monoˡ-≤-nonNeg; *-monoʳ-<-pos; *-cancelʳ-<-nonNeg)
open import Data.Integer.Tactic.RingSolver
open import Data.Nat.Properties as ℕP using (<-cmp; m<n⇒0<n∸m) renaming (<⇒≱ to <ₙ⇒≱; ≤-antisym to ≤ₙ-antisym; ≤-trans to ≤ₙ-trans)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.List.Base using (List)
open import Data.List.Relation.Binary.Pointwise using (Pointwise; []; _∷_)
open import Relation.Nullary.Negation using (contradiction)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality as PE using (_≡_)
open import Lattice.Valued L using (Valuation; Strict; module Valuation)
import HN.Slope L as S
import HN.Series L as Ser

lt⇒neg : ∀ {i j} → i <ᶻ j → (i - j) <ᶻ 0ℤ
lt⇒neg {i} {j} lt = PE.subst ((i - j) <ᶻ_) (+-inverseʳ j) (+-monoˡ-< (- j) lt)

-- Slope comparison by cross-multiplication: a weaker bound on a smaller slope.
weaken : ∀ (d p X T : ℤ) (q r : ℕ) → 0ℤ <ᶻ T → d * (+ q) <ᶻ p * (+ r) →
         ((+ r) * X - d * T) ≤ᶻ 0ℤ → X * (+ q) <ᶻ p * T
weaken d p X T q r 0<T slope h = *-cancelʳ-<-nonNeg (+ r) (≤-<-trans (≤-trans (≤-reflexive e₁) (≤-trans s₁ (≤-reflexive e₂))) (<-≤-trans s₂ (≤-reflexive e₃)))
  where
  r≤ : (+ r) * X ≤ᶻ d * T
  r≤ = i-j≤0⇒i≤j h
  s₁ : (+ q) * ((+ r) * X) ≤ᶻ (+ q) * (d * T)
  s₁ = *-monoˡ-≤-nonNeg (+ q) r≤
  s₂ : (d * (+ q)) * T <ᶻ (p * (+ r)) * T
  s₂ = *-monoʳ-<-pos T {{positive 0<T}} slope
  e₁ : (X * (+ q)) * (+ r) ≡ (+ q) * ((+ r) * X)
  e₁ = ring₁ X (+ q) (+ r)
    where ring₁ : ∀ X Q R → (X * Q) * R ≡ Q * (R * X)
          ring₁ = solve-∀
  e₂ : (+ q) * (d * T) ≡ (d * (+ q)) * T
  e₂ = ring₂ d T (+ q)
    where ring₂ : ∀ d T Q → Q * (d * T) ≡ (d * Q) * T
          ring₂ = solve-∀
  e₃ : (p * (+ r)) * T ≡ (p * T) * (+ r)
  e₃ = ring₃ p T (+ r)
    where ring₃ : ∀ p T R → (p * R) * T ≡ (p * T) * R
          ring₃ = solve-∀

private
  zeroG : ∀ Dm r d rm → (Dm - Dm) * r - d * (rm - rm) ≡ 0ℤ
  zeroG = solve-∀

  cross : ∀ ρm ρa Dm′ Da Dm ρm′ → (ρm - ρa) * (Dm′ - Da) - (Dm - Da) * (ρm′ - ρa)
            ≡ - ((ρm′ - ρa) * (Dm - Da) - (Dm′ - Da) * (ρm - ρa))
  cross = solve-∀

module Core (V : Valuation) (strict : Strict V)
         (D : A → ℤ) (D-cong : ∀ {x y} → x ≈ y → D x ≡ D y)
         (D-super : ∀ x y → D x + D y ≤ᶻ D (x ∧ y) + D (x ∨ y)) where
  open Valuation V
  open S.Core V strict D D-cong D-super
  open Ser.Core V strict D D-cong D-super

  val-cong : ∀ {x y} → x ≈ y → val x ≡ val y
  val-cong e = ≤ₙ-antisym (val-mono (reflexive e)) (val-mono (reflexive (Eq.sym e)))

  ρ-cong : ∀ {x y} → x ≈ y → ρ x ≡ ρ y
  ρ-cong e = PE.cong +_ (val-cong e)

  -- G a d r m = 0 at the top of a step.
  G-top : ∀ {a m} → a ≤ m → G a (dg a m) (rk a m) m ≡ 0ℤ
  G-top {a} {m} a≤m = PE.trans (G-shift a≤m m) (zeroG (D m) (+ rk a m) (dg a m) (ρ m))

  module Step {a m b : A} (sem : Semistable a m) (m≤b : m ≤ b)
              (ih : Ok (dg a m) (rk a m) m b) where
    a≤m : a ≤ m
    a≤m = proj₁ (proj₁ sem)

    d : ℤ
    d = dg a m
    r : ℕ
    r = rk a m

    -- Above m the function G a d r is G m d r, which is negative by the induction hypothesis.
    above<0 : ∀ y → m ≤ y → val m <ₙ val y → y ≤ b → G a d r y <ᶻ 0ℤ
    above<0 y m≤y m<y y≤b = PE.subst (_<ᶻ 0ℤ) (PE.sym (G-shift a≤m y)) (lt⇒neg (ih y (m≤y , m<y) y≤b))

    above≈ : ∀ y → m ≤ y → val y ≡ val m → G a d r y ≡ 0ℤ
    above≈ y m≤y e = PE.trans (G-shift a≤m y)
      (PE.trans (PE.cong₂ (λ u v → (u - D m) * (+ r) - d * (v - ρ m)) (D-cong y≈m) (ρ-cong y≈m)) (zeroG (D m) (+ r) d (ρ m)))
      where y≈m = Eq.sym (strict m≤y (PE.sym e))

    above≤0 : ∀ y → m ≤ y → y ≤ b → G a d r y ≤ᶻ 0ℤ
    above≤0 y m≤y y≤b with <-cmp (val m) (val y)
    ... | tri< lt _ _ = <⇒≤ (above<0 y m≤y lt y≤b)
    ... | tri≈ _ e _ = ≤-reflexive (above≈ y m≤y (PE.sym e))
    ... | tri> _ _ gt = contradiction (val-mono m≤y) (<ₙ⇒≱ gt)

    private
      comb : ∀ x → a ≤ x → G a d r x ≤ᶻ G a d r (x ∧ m) + G a d r (x ∨ m)
      comb x a≤x = ≤-trans (≤-reflexive (PE.sym (+-identityʳ _)))
        (≤-trans (≤-reflexive (PE.cong (λ t → G a d r x + t) (PE.sym (G-top a≤m)))) (G-super a d r x m))

    -- Dominance: no element of [a, b] has slope above that of the first step.
    bound : ∀ x → a ≤ x → x ≤ b → G a d r x ≤ᶻ 0ℤ
    bound x a≤x x≤b = ≤-trans (comb x a≤x) (≤-trans (+-mono-≤ gw gy) (≤-reflexive (+-identityʳ 0ℤ)))
      where
      gw = proj₂ sem (x ∧ m) (∧-greatest a≤x a≤m) (x∧y≤y x m)
      gy = above≤0 (x ∨ m) (y≤x∨y x m) (∨-least x≤b m≤b)

    -- Equality forces x ≤ m: the first step is the greatest element of maximal slope.
    greatest : ∀ x → a ≤ x → x ≤ b → G a d r x ≡ 0ℤ → x ≤ m
    greatest x a≤x x≤b g0 with <-cmp (val m) (val (x ∨ m))
    ... | tri< lt _ _ = contradiction (<-irrefl PE.refl strict0) (λ ())
      where
      strict0 = ≤-<-trans (≤-trans (≤-reflexive (PE.sym g0)) (comb x a≤x))
                  (+-mono-≤-< (proj₂ sem (x ∧ m) (∧-greatest a≤x a≤m) (x∧y≤y x m)) (above<0 (x ∨ m) (y≤x∨y x m) lt (∨-least x≤b m≤b)))
    ... | tri≈ _ e _ = trans (x≤x∨y x m) (reflexive (Eq.sym (strict (y≤x∨y x m) e)))
    ... | tri> _ _ gt = contradiction (val-mono (y≤x∨y x m)) (<ₙ⇒≱ gt)

  private
    pos-rank : ∀ {a x} → a ≤ x → val a <ₙ val x → 0ℤ <ᶻ ρ x - ρ a
    pos-rank {a} {x} a≤x a<x = PE.subst (0ℤ <ᶻ_) (cast a≤x) (+<+ (m<n⇒0<n∸m a<x))

  -- Every HN series dominates: all slopes inside [a, b] are below the predecessor's slope p/q.
  hn-ok : ∀ {p q a b} → HNFrom p q a b → Ok p q a b
  hn-ok (nilF a≈b) x (a≤x , a<x) x≤b =
    contradiction (val-mono (trans x≤b (reflexive (Eq.sym a≈b)))) (<ₙ⇒≱ a<x)
  hn-ok {p} {q} (stepF {a} {m} {b} sem m≤b sl rest) x (a≤x , a<x) x≤b =
    weaken (dg a m) p (D x - D a) (ρ x - ρ a) q (rk a m) (pos-rank a≤x a<x) slope′
      (Step.bound sem m≤b (hn-ok rest) x a≤x x≤b)
    where
    slope′ : dg a m * (+ q) <ᶻ p * (+ rk a m)
    slope′ = PE.subst (λ w → dg a m * (+ q) <ᶻ p * w) (PE.sym (cast (proj₁ (proj₁ sem)))) sl

  Gcast : ∀ {a t} → a ≤ t → ∀ x →
          G a (dg a t) (rk a t) x ≡ (ρ t - ρ a) * (D x - D a) - (D t - D a) * (ρ x - ρ a)
  Gcast {a} {t} a≤t x = PE.cong (λ w → w * (D x - D a) - dg a t * (ρ x - ρ a)) (cast a≤t)

  -- Two series with bases a ≈ a′ have ≈-equal first breakpoints.
  first-≈ : ∀ {a a′ m m′ b} → a ≈ a′ → (sem : Semistable a m) (sem′ : Semistable a′ m′) →
            m ≤ b → m′ ≤ b → (ih : Ok (dg a m) (rk a m) m b) (ih′ : Ok (dg a′ m′) (rk a′ m′) m′ b) → m ≈ m′
  first-≈ {a} {a′} {m} {m′} {b} a≈a′ sem sem′ m≤b m′≤b ih ih′ = antisym m≤m′ m′≤m
    where
    module St = Step sem m≤b ih
    module St′ = Step sem′ m′≤b ih′
    a≤a′ = reflexive a≈a′
    a′≤a = reflexive (Eq.sym a≈a′)
    a′≤m′ = proj₁ (proj₁ sem′)
    a≤m = proj₁ (proj₁ sem)
    a≤m′ = trans a≤a′ a′≤m′
    a′≤m = trans a′≤a a≤m
    Z = G a (dg a m) (rk a m) m′
    eDa : D a′ ≡ D a
    eDa = D-cong (Eq.sym a≈a′)
    eρa : ρ a′ ≡ ρ a
    eρa = ρ-cong (Eq.sym a≈a′)
    neg : G a′ (dg a′ m′) (rk a′ m′) m ≡ - Z
    neg = PE.trans (Gcast a′≤m′ m)
            (PE.trans (PE.cong₂ (λ u v → (ρ m′ - v) * (D m - u) - (D m′ - u) * (ρ m - v)) eDa eρa)
              (PE.trans (cross′ ) (PE.cong -_ (PE.sym (Gcast a≤m m′)))))
      where cross′ = cross (ρ m′) (ρ a) (D m) (D a) (D m′) (ρ m)
    B1 : Z ≤ᶻ 0ℤ
    B1 = St.bound m′ a≤m′ m′≤b
    B2 : - Z ≤ᶻ 0ℤ
    B2 = PE.subst (_≤ᶻ 0ℤ) neg (St′.bound m a′≤m m≤b)
    Z≡0 : Z ≡ 0ℤ
    Z≡0 = ≤-antisym B1 (PE.subst (0ℤ ≤ᶻ_) (neg-involutive Z) (neg-mono-≤ B2))
    m′≤m : m′ ≤ m
    m′≤m = St.greatest m′ a≤m′ m′≤b Z≡0
    m≤m′ : m ≤ m′
    m≤m′ = St′.greatest m a′≤m m≤b (PE.trans neg (PE.trans (PE.cong -_ Z≡0) PE.refl))

  -- Breakpoints do not depend on the proof that the slope indices agree.
  bp-subst : ∀ {p p′ q q′ a b} (e : p ≡ p′) (f : q ≡ q′) (s : HNFrom p q a b) →
             breakpoints (PE.subst₂ (λ u v → HNFrom u v a b) e f s) ≡ breakpoints s
  bp-subst PE.refl PE.refl s = PE.refl

  -- Uniqueness: two HN series of [a, b] (from ≈-equal bases) have ≈-equal breakpoints.
  uniq : ∀ {p q a a′ b} → a ≈ a′ → (s : HNFrom p q a b) (s′ : HNFrom p q a′ b) →
         Pointwise _≈_ (breakpoints s) (breakpoints s′)
  uniq a≈a′ (nilF _) (nilF _) = []
  uniq a≈a′ (nilF a≈b) (stepF {m = m′} ((_ , a′<m′) , _) m′≤b _ _) =
    contradiction (≤ₙ-trans (val-mono m′≤b) (ℕP.≤-reflexive (PE.trans (PE.sym (val-cong a≈b)) (val-cong a≈a′)))) (<ₙ⇒≱ a′<m′)
  uniq a≈a′ (stepF {m = m} ((_ , a<m) , _) m≤b _ _) (nilF a′≈b) =
    contradiction (≤ₙ-trans (val-mono m≤b) (ℕP.≤-reflexive (PE.trans (PE.sym (val-cong a′≈b)) (PE.sym (val-cong a≈a′))))) (<ₙ⇒≱ a<m)
  uniq {a = a} {a′ = a′} {b = b} a≈a′ (stepF {m = m} sem m≤b sl rest) (stepF {m = m′} sem′ m′≤b sl′ rest′) =
    m≈m′ ∷ PE.subst (Pointwise _≈_ (breakpoints rest)) (bp-subst (PE.sym eD) (PE.sym eR) rest′)
             (uniq m≈m′ rest (PE.subst₂ (λ u v → HNFrom u v m′ b) (PE.sym eD) (PE.sym eR) rest′))
    where
    m≈m′ = first-≈ a≈a′ sem sem′ m≤b m′≤b (hn-ok rest) (hn-ok rest′)
    eD : dg a m ≡ dg a′ m′
    eD = PE.cong₂ _-_ (D-cong m≈m′) (D-cong a≈a′)
    eR : rk a m ≡ rk a′ m′
    eR = PE.cong₂ _∸_ (val-cong m≈m′) (val-cong a≈a′)
