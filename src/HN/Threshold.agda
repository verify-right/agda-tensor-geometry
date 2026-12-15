{-# OPTIONS --safe --without-K #-}
-- Greatest and least maximizers of the threshold objective Q_t = D − t·ρ along an HN series.
--
-- For a threshold t = P/Q put G a P Q x = Q·(D x − D a) − P·(ρ x − ρ a) = Q·(Q_t x − Q_t a).
-- For an HN series, the greatest maximizer of Q_t on [a, b] is the last breakpoint reached while
-- the step slopes are ≥ t (`greatest`); the least maximizer is the last reached while they are
-- > t (`least`). They differ exactly when t equals a step slope. The proofs use the dominance
-- bound of `HN.Uniqueness` (all slopes in [a, b] are at most the first step's), supermodularity
-- of G, and the shift G a = G a m + G m above m.
open import Relation.Binary.Lattice.Bundles using (Lattice)
module HN.Threshold {c ℓ₁ ℓ₂} (L : Lattice c ℓ₁ ℓ₂) where

open Lattice L renaming (Carrier to A)
open import Level using (_⊔_)
open import Data.Nat.Base as ℕ using (ℕ; _∸_) renaming (_<_ to _<ₙ_; _≤_ to _≤ₙ_)
open import Data.Integer.Base using (+<+; +≤+; ℤ; +_; _+_; _-_; _*_; 0ℤ; -_) renaming (_≤_ to _≤ᶻ_; _<_ to _<ᶻ_)
open import Data.Integer.Properties using (≤-trans; ≤-antisym; ≤-reflexive; <-irrefl; <-≤-trans; <⇒≱; ≤-<-trans; <-cmp; <⇒≤; i≤j⇒i-j≤0; i-j≤0⇒i≤j; +-mono-≤; +-mono-≤-<; +-monoˡ-≤; +-monoʳ-≤; +-cancelˡ-≤; *-comm; +-identityʳ; +-inverseʳ; +-comm)
open import Data.Integer.Tactic.RingSolver
open import Data.Nat.Properties as ℕP using (m<n⇒0<n∸m) renaming (<⇒≱ to <ₙ⇒≱; ≤-antisym to ≤ₙ-antisym; <-cmp to <ₙ-cmp)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Nullary.Negation using (contradiction)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality as PE using (_≡_)
open import Lattice.Valued L using (Valuation; Strict; module Valuation)
import HN.Slope L as S
import HN.Series L as Ser
import HN.Uniqueness L as U
open import HN.ThresholdArith

private
  cancel-ring : ∀ x y → - x + (x + y) ≡ y
  cancel-ring = solve-∀

  +-cancelˡ-≤ : ∀ x {y z} → x + y ≤ᶻ x + z → y ≤ᶻ z
  +-cancelˡ-≤ x {y} {z} h = PE.subst₂ _≤ᶻ_ (cancel-ring x y) (cancel-ring x z) (+-monoʳ-≤ (- x) h)

  Gadd-ring : ∀ Q P Da Dm Dx ρa ρm ρx →
    Q * (Dx - Da) - P * (ρx - ρa) ≡ (Q * (Dm - Da) - P * (ρm - ρa)) + (Q * (Dx - Dm) - P * (ρx - ρm))
  Gadd-ring = solve-∀

  Gself-ring : ∀ Q P Da ρa → Q * (Da - Da) - P * (ρa - ρa) ≡ 0ℤ
  Gself-ring = solve-∀

module Core (V : Valuation) (strict : Strict V)
         (D : A → ℤ) (D-cong : ∀ {x y} → x ≈ y → D x ≡ D y)
         (D-super : ∀ x y → D x + D y ≤ᶻ D (x ∧ y) + D (x ∨ y)) where
  open Valuation V
  open S.Core V strict D D-cong D-super
  open Ser.Core V strict D D-cong D-super
  open U.Core V strict D D-cong D-super

  Gadd : ∀ a m P Q x → G a P Q x ≡ G a P Q m + G m P Q x
  Gadd a m P Q x = Gadd-ring (+ Q) P (D a) (D m) (D x) (ρ a) (ρ m) (ρ x)

  Gself : ∀ a P Q → G a P Q a ≡ 0ℤ
  Gself a P Q = Gself-ring (+ Q) P (D a) (ρ a)

  -- Maximizers of G a P Q over [a, b].
  record Result (P : ℤ) (Q : ℕ) (a b : A) : Set (c ⊔ ℓ₁ ⊔ ℓ₂) where
    field
      H     : A
      a≤H   : a ≤ H
      H≤b   : H ≤ b
      max   : ∀ y → a ≤ y → y ≤ b → G a P Q y ≤ᶻ G a P Q H

  IsMax : ℤ → ℕ → A → A → A → Set (c ⊔ ℓ₂)
  IsMax P Q a b x = ∀ y → a ≤ y → y ≤ b → G a P Q y ≤ᶻ G a P Q x

  pos-rk : ∀ {a m} → val a <ₙ val m → 0ℤ <ᶻ + rk a m
  pos-rk a<m = +<+ (m<n⇒0<n∸m a<m)

  module Steps {a m b : A} (sem : Semistable a m) (m≤b : m ≤ b) (ih : Ok (dg a m) (rk a m) m b) (P : ℤ) (Q : ℕ) where
    module St = Step {a} {m} {b} sem m≤b ih
    a≤m : a ≤ m
    a≤m = proj₁ (proj₁ sem)
    a<m : val a <ₙ val m
    a<m = proj₂ (proj₁ sem)
    d : ℤ
    d = dg a m
    r : ℕ
    r = rk a m

    -- rank increment of z above a, z ≤ m
    T≤r : ∀ z → a ≤ z → z ≤ m → ρ z - ρ a ≤ᶻ + r
    T≤r z a≤z z≤m = ≤-trans (+-monoˡ-≤ (- ρ a) (+≤+ (val-mono z≤m))) (≤-reflexive (PE.sym (cast a≤m)))

    h-slope : ∀ z → a ≤ z → z ≤ b → (+ r) * (D z - D a) ≤ᶻ d * (ρ z - ρ a)
    h-slope z a≤z z≤b = i-j≤0⇒i≤j (St.bound z a≤z z≤b)

    cast-G : G a P Q m ≡ (+ Q) * d - P * (+ r)
    cast-G = PE.cong (λ w → (+ Q) * d - P * w) (PE.sym (cast a≤m))

    -- slope of the step ≥ threshold: G a P Q increases up to m.
    incr≤ : P * (+ r) ≤ᶻ d * (+ Q) → ∀ z → a ≤ z → z ≤ m → G a P Q z ≤ᶻ G a P Q m
    incr≤ s z a≤z z≤m = PE.subst (G a P Q z ≤ᶻ_) (PE.sym cast-G)
      (ge-increment d P (D z - D a) (ρ z - ρ a) (+ r) Q (pos-rk a<m) (h-slope z a≤z (trans z≤m m≤b)) s (T≤r z a≤z z≤m))

    incr< : P * (+ r) <ᶻ d * (+ Q) → ∀ z → a ≤ z → z ≤ m → val z <ₙ val m → G a P Q z <ᶻ G a P Q m
    incr< s z a≤z z≤m z<m = PE.subst (G a P Q z <ᶻ_) (PE.sym cast-G)
      (ge-increment< d P (D z - D a) (ρ z - ρ a) (+ r) Q (pos-rk a<m) (h-slope z a≤z (trans z≤m m≤b)) s
        (<-≤-trans (PE.subst (ρ z - ρ a <ᶻ_) PE.refl (+-monoˡ-< (- ρ a) (+<+ z<m))) (≤-reflexive (PE.sym (cast a≤m)))))
      where open import Data.Integer.Properties using (+-monoˡ-<)

    pos-T : ∀ x → a ≤ x → 0ℤ ≤ᶻ ρ x - ρ a
    pos-T x a≤x = PE.subst (0ℤ ≤ᶻ_) (cast a≤x) (+≤+ ℕ.z≤n)

    -- slope of the step ≤ threshold: no element of [a, b] beats a.
    decr≤ : d * (+ Q) ≤ᶻ P * (+ r) → ∀ x → a ≤ x → x ≤ b → G a P Q x ≤ᶻ 0ℤ
    decr≤ s x a≤x x≤b = i≤j⇒i-j≤0′ (≤-trans (≤-reflexive (*-comm (+ Q) (D x - D a)))
      (le-bound d P (D x - D a) (ρ x - ρ a) (+ r) Q (pos-rk a<m) (pos-T x a≤x) (h-slope x a≤x x≤b) s))
      where i≤j⇒i-j≤0′ = i≤j⇒i-j≤0

    decr< : d * (+ Q) <ᶻ P * (+ r) → ∀ x → a ≤ x → x ≤ b → val a <ₙ val x → G a P Q x <ᶻ 0ℤ
    decr< s x a≤x x≤b a<x = U.lt⇒neg (PE.subst (_<ᶻ P * (ρ x - ρ a)) (*-comm (D x - D a) (+ Q))
      (le-bound< d P (D x - D a) (ρ x - ρ a) (+ r) Q (pos-rk a<m)
        (PE.subst (0ℤ <ᶻ_) (cast a≤x) (+<+ (m<n⇒0<n∸m a<x))) (h-slope x a≤x x≤b) s))

  G-cong : ∀ a P Q {x y} → x ≈ y → G a P Q x ≡ G a P Q y
  G-cong a P Q e = PE.cong₂ (λ u v → (+ Q) * (u - D a) - P * (v - ρ a)) (D-cong e) (ρ-cong e)

  -- The greatest maximizer of G a P Q over [a, b].
  record Greatest (P : ℤ) (Q : ℕ) (a b : A) : Set (c ⊔ ℓ₁ ⊔ ℓ₂) where
    field
      H     : A
      a≤H   : a ≤ H
      H≤b   : H ≤ b
      max   : ∀ y → a ≤ y → y ≤ b → G a P Q y ≤ᶻ G a P Q H
      least : ∀ y → a ≤ y → y ≤ b → G a P Q y ≡ G a P Q H → y ≤ H

  -- Lifting a maximizer H of G m P Q on [m, b] to [a, b] when the step [a, m] has slope ≥ threshold:
  -- G a y ≤ G a (y ∨ m) ≤ G a H.
  module Lift {a m b : A} (sem : Semistable a m) (m≤b : m ≤ b) (ok : Ok (dg a m) (rk a m) m b)
              (P : ℤ) (Q : ℕ) (s : P * (+ rk a m) ≤ᶻ dg a m * (+ Q))
              (H : A) (maxR : ∀ y → m ≤ y → y ≤ b → G m P Q y ≤ᶻ G m P Q H) where
    module S′ = Steps {a} {m} {b} sem m≤b ok P Q
    a≤m = S′.a≤m
    u : A → A
    u y = y ∨ m
    y≤u : ∀ y → y ≤ u y
    y≤u y = x≤x∨y y m
    m≤u : ∀ y → m ≤ u y
    m≤u y = y≤x∨y y m
    u≤b : ∀ y → y ≤ b → u y ≤ b
    u≤b y y≤b = ∨-least y≤b m≤b
    -- G a y ≤ G a (y ∨ m)
    dom : ∀ y → a ≤ y → y ≤ b → G a P Q y ≤ᶻ G a P Q (u y)
    dom y a≤y y≤b = +-cancelˡ-≤ (G a P Q m) (≤-trans (≤-reflexive (+-comm (G a P Q m) (G a P Q y)))
      (≤-trans (G-super a P Q y m)
        (+-monoˡ-≤ (G a P Q (u y)) (S′.incr≤ s (y ∧ m) (∧-greatest a≤y a≤m) (x∧y≤y y m)))))
    -- G a (y ∨ m) = G a m + G m (y ∨ m) ≤ G a m + G m H = G a H
    up : ∀ y → y ≤ b → G a P Q (u y) ≤ᶻ G a P Q H
    up y y≤b = ≤-trans (≤-reflexive (Gadd a m P Q (u y)))
      (≤-trans (+-monoʳ-≤ (G a P Q m) (maxR (u y) (m≤u y) (u≤b y y≤b))) (≤-reflexive (PE.sym (Gadd a m P Q H))))
    max : ∀ y → a ≤ y → y ≤ b → G a P Q y ≤ᶻ G a P Q H
    max y a≤y y≤b = ≤-trans (dom y a≤y y≤b) (up y y≤b)
    -- a maximizer y of G a over [a, b] gives a maximizer y ∨ m of G m
    G-eq : ∀ y → a ≤ y → y ≤ b → G a P Q y ≡ G a P Q H → G m P Q (u y) ≡ G m P Q H
    G-eq y a≤y y≤b e = ≤-antisym (maxR (u y) (m≤u y) (u≤b y y≤b))
      (+-cancelˡ-≤ (G a P Q m) (≤-trans (≤-reflexive (PE.sym (Gadd a m P Q H)))
        (≤-trans (≤-reflexive (PE.sym e)) (≤-trans (dom y a≤y y≤b) (≤-reflexive (Gadd a m P Q (u y)))))))

  forward : ∀ {a m b} (sem : Semistable a m) (m≤b : m ≤ b) (ok : Ok (dg a m) (rk a m) m b) (P : ℤ) (Q : ℕ) →
            P * (+ rk a m) ≤ᶻ dg a m * (+ Q) → Greatest P Q m b → Greatest P Q a b
  forward {a} {m} {b} sem m≤b ok P Q s R = record
    { H = R.H ; a≤H = trans L.a≤m R.a≤H ; H≤b = R.H≤b ; max = L.max
    ; least = λ y a≤y y≤b e → trans (L.y≤u y) (R.least (y ∨ m) (L.m≤u y) (L.u≤b y y≤b) (L.G-eq y a≤y y≤b e)) }
    where
    module R = Greatest R
    module L = Lift sem m≤b ok P Q s R.H R.max

  -- The least maximizer of G a P Q over [a, b].
  record Least (P : ℤ) (Q : ℕ) (a b : A) : Set (c ⊔ ℓ₁ ⊔ ℓ₂) where
    field
      H     : A
      a≤H   : a ≤ H
      H≤b   : H ≤ b
      max   : ∀ y → a ≤ y → y ≤ b → G a P Q y ≤ᶻ G a P Q H
      below : ∀ y → a ≤ y → y ≤ b → G a P Q y ≡ G a P Q H → H ≤ y

  -- Slope of the first step > threshold: every maximizer lies above m.
  forward< : ∀ {a m b} (sem : Semistable a m) (m≤b : m ≤ b) (ok : Ok (dg a m) (rk a m) m b) (P : ℤ) (Q : ℕ) →
             P * (+ rk a m) <ᶻ dg a m * (+ Q) → Least P Q m b → Least P Q a b
  forward< {a} {m} {b} sem m≤b ok P Q s R = record
    { H = R.H ; a≤H = trans L.a≤m R.a≤H ; H≤b = R.H≤b ; max = L.max ; below = below }
    where
    module R = Least R
    module L = Lift sem m≤b ok P Q (<⇒≤ s) R.H R.max
    below : ∀ y → a ≤ y → y ≤ b → G a P Q y ≡ G a P Q R.H → R.H ≤ y
    below y a≤y y≤b e = trans (R.below u′ (L.m≤u y) (L.u≤b y y≤b) (L.G-eq y a≤y y≤b e)) (∨-least refl m≤y)
      where
      u′ = y ∨ m
      w = y ∧ m
      a≤w : a ≤ w
      a≤w = ∧-greatest a≤y L.a≤m
      w≤m : w ≤ m
      w≤m = x∧y≤y y m
      -- G y = G (y ∨ m), so supermodularity gives G m ≤ G w
      Gy≡Gu : G a P Q y ≡ G a P Q u′
      Gy≡Gu = ≤-antisym (L.dom y a≤y y≤b) (≤-trans (L.up y y≤b) (≤-reflexive (PE.sym e)))
      m≤w′ : G a P Q m ≤ᶻ G a P Q w
      m≤w′ = +-cancelˡ-≤ (G a P Q u′) (≤-trans (≤-reflexive (PE.cong (_+ G a P Q m) (PE.sym Gy≡Gu)))
        (≤-trans (G-super a P Q y m) (≤-reflexive (+-comm (G a P Q w) (G a P Q u′)))))
      m≤y : m ≤ y
      m≤y with <ₙ-cmp (val w) (val m)
      ... | tri< w<m _ _ = contradiction m≤w′ (<⇒≱ (L.S′.incr< s w a≤w w≤m w<m))
      ... | tri≈ _ eq _ = trans (reflexive (Eq.sym (strict w≤m eq))) (x∧y≤x y m)
      ... | tri> _ _ gt = contradiction (val-mono w≤m) (<ₙ⇒≱ gt)

  greatest : ∀ {p q a b} → HNFrom p q a b → ∀ P Q → Greatest P Q a b
  greatest {a = a} {b} (nilF a≈b) P Q = record
    { H = a ; a≤H = refl ; H≤b = reflexive a≈b
    ; max = λ y a≤y y≤b → ≤-reflexive (G-cong a P Q (antisym (trans y≤b (reflexive (Eq.sym a≈b))) a≤y))
    ; least = λ y a≤y y≤b _ → trans y≤b (reflexive (Eq.sym a≈b)) }
  greatest {a = a} {b} (stepF {m = m} sem m≤b sl rest) P Q with <-cmp (P * (+ rk a m)) (dg a m * (+ Q))
  ... | tri> _ _ lt = record
    { H = a ; a≤H = refl ; H≤b = trans a≤m m≤b
    ; max = λ y a≤y y≤b → ≤-trans (S′.decr≤ (<⇒≤ lt′) y a≤y y≤b) (≤-reflexive (PE.sym (Gself a P Q)))
    ; least = λ y a≤y y≤b e → least-a y a≤y y≤b e }
    where
    module S′ = Steps {a} {m} {b} sem m≤b (hn-ok rest) P Q
    a≤m = S′.a≤m
    lt′ : dg a m * (+ Q) <ᶻ P * (+ rk a m)
    lt′ = lt
    least-a : ∀ y → a ≤ y → y ≤ b → G a P Q y ≡ G a P Q a → y ≤ a
    least-a y a≤y y≤b e with <ₙ-cmp (val a) (val y)
    ... | tri< a<y _ _ = contradiction (PE.trans e (Gself a P Q)) (<⇒≢ (S′.decr< lt′ y a≤y y≤b a<y))
      where <⇒≢ = λ {u} (h : u <ᶻ 0ℤ) (eq : u ≡ 0ℤ) → <-irrefl eq h
    ... | tri≈ _ eq _ = reflexive (Eq.sym (strict a≤y eq))
    ... | tri> _ _ gt = contradiction (val-mono a≤y) (<ₙ⇒≱ gt)
  ... | tri< le _ _ = forward sem m≤b (hn-ok rest) P Q (<⇒≤ le) (greatest rest P Q)
  ... | tri≈ _ eq _ = forward sem m≤b (hn-ok rest) P Q (≤-reflexive eq) (greatest rest P Q)

  -- Slope of the first step ≤ threshold: a is the least maximizer.
  stop : ∀ {a m b} (sem : Semistable a m) (m≤b : m ≤ b) (ok : Ok (dg a m) (rk a m) m b) (P : ℤ) (Q : ℕ) →
         dg a m * (+ Q) ≤ᶻ P * (+ rk a m) → Least P Q a b
  stop {a} {m} {b} sem m≤b ok P Q le = record
    { H = a ; a≤H = refl ; H≤b = trans S′.a≤m m≤b
    ; max = λ y a≤y y≤b → ≤-trans (S′.decr≤ le y a≤y y≤b) (≤-reflexive (PE.sym (Gself a P Q)))
    ; below = λ y a≤y _ _ → a≤y }
    where module S′ = Steps {a} {m} {b} sem m≤b ok P Q

  least : ∀ {p q a b} → HNFrom p q a b → ∀ P Q → Least P Q a b
  least {a = a} {b} (nilF a≈b) P Q = record
    { H = a ; a≤H = refl ; H≤b = reflexive a≈b
    ; max = λ y a≤y y≤b → ≤-reflexive (G-cong a P Q (antisym (trans y≤b (reflexive (Eq.sym a≈b))) a≤y))
    ; below = λ y a≤y _ _ → a≤y }
  least {a = a} {b} (stepF {m = m} sem m≤b sl rest) P Q with <-cmp (P * (+ rk a m)) (dg a m * (+ Q))
  ... | tri< lt _ _ = forward< sem m≤b (hn-ok rest) P Q lt (least rest P Q)
  ... | tri≈ _ eq _ = stop sem m≤b (hn-ok rest) P Q (≤-reflexive (PE.sym eq))
  ... | tri> _ _ gt = stop sem m≤b (hn-ok rest) P Q (<⇒≤ gt)
