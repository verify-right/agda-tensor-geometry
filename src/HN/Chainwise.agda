{-# OPTIONS --safe --without-K #-}
-- Chainwise bound along an HN series.
--
-- For an HN series with steps [aᵢ₋₁, aᵢ] of degree dᵢ and rank rᵢ (slope λᵢ = dᵢ/rᵢ) and any x in [a, b]:
--     mass x = Σᵢ uᵢ(x) = ρ x − ρ a                       (`mass-total`)
--     N · (D x − D a) ≤ Σᵢ (N/rᵢ) dᵢ uᵢ(x)                (`chainwise`), N = Πᵢ rᵢ,
-- that is  D x − D a ≤ Σᵢ λᵢ uᵢ(x)  with the denominator N cleared.
--
-- The increments are computed recursively: u₁(x) = ρ(x ∧ m) − ρ a for the first step [a, m], and the remaining
-- increments are those of x ∨ m for the rest of the series. By the modular law
-- (x ∨ m) ∧ c = (x ∧ c) ∨ m for m ≤ c, so this agrees with uᵢ(x) = ρ(x ∧ cᵢ) − ρ(x ∧ cᵢ₋₁).
-- Proof of `chainwise`: supermodularity gives D x − D a ≤ (D(x∧m) − D a) + (D(x∨m) − D m); the first
-- term is bounded by semistability of [a, m], the second by induction.
-- Source: Cornut §6.3–6.4 (dominance), reproved with integer cross multiplication.
open import Relation.Binary.Lattice.Bundles using (Lattice)
module HN.Chainwise {c ℓ₁ ℓ₂} (L : Lattice c ℓ₁ ℓ₂) where

open Lattice L renaming (Carrier to A)
open import Data.Nat.Base as ℕ using (ℕ) renaming (_*_ to _*ₙ_; _≤_ to _≤ₙ_)
open import Data.Integer.Base as ℤ using (ℤ; +_; _+_; _-_; _*_; 0ℤ) renaming (_≤_ to _≤ᶻ_)
open import Data.Integer.Properties using (≤-trans; ≤-reflexive; i-j≤0⇒i≤j; +-mono-≤; *-monoˡ-≤-nonNeg; pos-*; +-monoʳ-≤; +-monoˡ-≤)
open import Data.Integer.Tactic.RingSolver
open import Data.Product.Base using (proj₁; proj₂)
open import Relation.Binary.PropositionalEquality as PE using (_≡_)
open import Lattice.Valued L using (Valuation; Strict; module Valuation)
import HN.Slope L as S
import HN.Series L as Ser
import HN.Uniqueness L as U
import Lattice.ModularLaw L as ML
open import Data.Integer.Properties using (pos-+)

private
  assemble : ∀ (r N : ℕ) (Δ δ₁ δ₂ d u W : ℤ) → Δ ≤ᶻ δ₁ + δ₂ → (+ r) * δ₁ ≤ᶻ d * u → (+ N) * δ₂ ≤ᶻ W →
             (+ (r *ₙ N)) * Δ ≤ᶻ (+ N) * d * u + (+ r) * W
  assemble r N Δ δ₁ δ₂ d u W hΔ h₁ h₂ =
    ≤-trans (*-monoˡ-≤-nonNeg (+ (r *ₙ N)) hΔ)
      (≤-trans (≤-reflexive (rearr (+ r) (+ N) δ₁ δ₂ (pos-* r N)))
        (≤-trans (+-mono-≤ (*-monoˡ-≤-nonNeg (+ N) h₁) (*-monoˡ-≤-nonNeg (+ r) h₂))
          (≤-reflexive (PE.cong (_+ (+ r) * W) (asc (+ N) d u)))))
    where
    rearr : ∀ (r′ N′ δ₁′ δ₂′ : ℤ) → + (r *ₙ N) ≡ r′ * N′ → (+ (r *ₙ N)) * (δ₁′ + δ₂′) ≡ N′ * (r′ * δ₁′) + r′ * (N′ * δ₂′)
    rearr r′ N′ δ₁′ δ₂′ e = PE.trans (PE.cong (_* (δ₁′ + δ₂′)) e) (ringid r′ N′ δ₁′ δ₂′)
      where ringid : ∀ r′ N′ a b → (r′ * N′) * (a + b) ≡ N′ * (r′ * a) + r′ * (N′ * b)
            ringid = solve-∀
    asc : ∀ N′ d′ u′ → N′ * (d′ * u′) ≡ N′ * d′ * u′
    asc = solve-∀

  -- D x − D a ≤ (D w − D a) + (D y − D m) from D x + D m ≤ D w + D y
  split-ring₁ : ∀ x a m → (x + m) + ℤ.- (a + m) ≡ x - a
  split-ring₁ = solve-∀
  split-ring₂ : ∀ w y a m → (w + y) + ℤ.- (a + m) ≡ (w - a) + (y - m)
  split-ring₂ = solve-∀
  mass-ring : ∀ ρx ρm ρa ρw ρy → ρy + ρw ≡ ρx + ρm → ρx - ρa ≡ (ρw - ρa) + (ρy - ρm)
  mass-ring ρx ρm ρa ρw ρy e =
    PE.trans (r₁ ρx ρm ρa) (PE.trans (PE.cong (λ t → t - ρm - ρa) (PE.sym e)) (r₂ ρy ρw ρa ρm))
    where r₁ : ∀ x m a → x - a ≡ (x + m) - m - a
          r₁ = solve-∀
          r₂ : ∀ y w a m → (y + w) - m - a ≡ (w - a) + (y - m)
          r₂ = solve-∀

  diff-ring : ∀ (P₁ P₂ Q₁ Q₂ K M : ℤ) → P₁ + K ≡ M + Q₁ → P₂ + K ≡ M + Q₂ → P₁ - P₂ ≡ Q₁ - Q₂
  diff-ring P₁ P₂ Q₁ Q₂ K M h₁ h₂ = PE.trans (r₁ P₁ P₂ K) (PE.trans (PE.cong₂ _-_ h₁ h₂) (r₂ M Q₁ Q₂))
    where r₁ : ∀ a b k → a - b ≡ (a + k) - (b + k)
          r₁ = solve-∀
          r₂ : ∀ m a b → (m + a) - (m + b) ≡ a - b
          r₂ = solve-∀

module Core (V : Valuation) (strict : Strict V)
         (D : A → ℤ) (D-cong : ∀ {x y} → x ≈ y → D x ≡ D y)
         (D-super : ∀ x y → D x + D y ≤ᶻ D (x ∧ y) + D (x ∨ y)) where
  open Valuation V
  open S.Core V strict D D-cong D-super
  open Ser.Core V strict D D-cong D-super
  open U.Core V strict D D-cong D-super using (val-cong; ρ-cong)

  denom : ∀ {p q a b} → HNFrom p q a b → ℕ
  denom (nilF _) = 1
  denom (stepF {a} {m} _ _ _ rest) = rk a m *ₙ denom rest

  -- Σ uᵢ(x)
  mass : ∀ {p q a b} → HNFrom p q a b → A → ℤ
  mass (nilF _) x = 0ℤ
  mass (stepF {a} {m} _ _ _ rest) x = (ρ (x ∧ m) - ρ a) + mass rest (x ∨ m)

  -- Σ (N/rᵢ) dᵢ uᵢ(x)
  wsum : ∀ {p q a b} → HNFrom p q a b → A → ℤ
  wsum (nilF _) x = 0ℤ
  wsum (stepF {a} {m} _ _ _ rest) x = (+ denom rest) * dg a m * (ρ (x ∧ m) - ρ a) + (+ rk a m) * wsum rest (x ∨ m)

  mass-total : ∀ {p q a b} (h : HNFrom p q a b) x → a ≤ x → x ≤ b → mass h x ≡ ρ x - ρ a
  mass-total {a = a} {b} (nilF a≈b) x a≤x x≤b = PE.sym (PE.trans (PE.cong (λ t → ρ x - t) (ρ-cong (Eq.sym (antisym (trans x≤b (reflexive (Eq.sym a≈b))) a≤x)))) (ring-self (ρ x)))
    where ring-self : ∀ z → z - z ≡ 0ℤ
          ring-self = solve-∀
  mass-total {a = a} (stepF {m = m} sem m≤b _ rest) x a≤x x≤b =
    PE.trans (PE.cong (λ t → (ρ (x ∧ m) - ρ a) + t) (mass-total rest (x ∨ m) (y≤x∨y x m) (∨-least x≤b m≤b)))
      (PE.sym (mass-ring (ρ x) (ρ m) (ρ a) (ρ (x ∧ m)) (ρ (x ∨ m)) (ρ-modular x m)))

  chainwise : ∀ {p q a b} (h : HNFrom p q a b) x → a ≤ x → x ≤ b → (+ denom h) * (D x - D a) ≤ᶻ wsum h x
  chainwise {a = a} {b} (nilF a≈b) x a≤x x≤b = ≤-reflexive (PE.trans (PE.cong (λ t → (+ 1) * (D x - t)) (PE.sym (D-cong x≈a))) (zero′ (D x)))
    where x≈a = antisym (trans x≤b (reflexive (Eq.sym a≈b))) a≤x
          zero′ : ∀ z → (+ 1) * (z - z) ≡ 0ℤ
          zero′ = solve-∀
  chainwise {a = a} (stepF {m = m} sem m≤b _ rest) x a≤x x≤b =
    assemble (rk a m) (denom rest) (D x - D a) (D (x ∧ m) - D a) (D (x ∨ m) - D m) (dg a m) (ρ (x ∧ m) - ρ a) (wsum rest (x ∨ m))
      Δ≤ semi (chainwise rest (x ∨ m) (y≤x∨y x m) (∨-least x≤b m≤b))
    where
    a≤m = proj₁ (proj₁ sem)
    Δ≤ : D x - D a ≤ᶻ (D (x ∧ m) - D a) + (D (x ∨ m) - D m)
    Δ≤ = PE.subst₂ _≤ᶻ_ (split-ring₁ (D x) (D a) (D m)) (split-ring₂ (D (x ∧ m)) (D (x ∨ m)) (D a) (D m))
           (+-monoˡ-≤ (ℤ.- (D a + D m)) (D-super x m))
    semi : (+ rk a m) * (D (x ∧ m) - D a) ≤ᶻ dg a m * (ρ (x ∧ m) - ρ a)
    semi = i-j≤0⇒i≤j (proj₂ sem (x ∧ m) (∧-greatest a≤x a≤m) (x∧y≤y x m))

  ------------------------------------------------------------------------
  -- The recursive increments are the chain increments ρ(x∧cᵢ) − ρ(x∧cᵢ₋₁).

  shiftZ : ∀ m x c → m ≤ c → ρ ((x ∨ m) ∧ c) + ρ (x ∧ m) ≡ ρ m + ρ (x ∧ c)
  shiftZ m x c m≤c = PE.trans (PE.sym (pos-+ (val ((x ∨ m) ∧ c)) (val (x ∧ m))))
    (PE.trans (PE.cong +_ (ML.shift V strict m x c m≤c)) (pos-+ (val m) (val (x ∧ c))))

  -- Increments computed from x itself.
  massC : ∀ {p q a b} → HNFrom p q a b → A → ℤ
  massC (nilF _) x = 0ℤ
  massC (stepF {a} {m} _ _ _ rest) x = (ρ (x ∧ m) - ρ (x ∧ a)) + massC rest x

  wsumC : ∀ {p q a b} → HNFrom p q a b → A → ℤ
  wsumC (nilF _) x = 0ℤ
  wsumC (stepF {a} {m} _ _ _ rest) x = (+ denom rest) * dg a m * (ρ (x ∧ m) - ρ (x ∧ a)) + (+ rk a m) * wsumC rest x

  base≤ : ∀ {p q a b} → HNFrom p q a b → ∀ {m} → m ≤ a → ∀ {c} → a ≤ c → m ≤ c
  base≤ _ m≤a a≤c = trans m≤a a≤c

  -- Joining x with something below the base does not change the increments.
  inc-eq : ∀ {a} {m′} m x → m ≤ a → a ≤ m′ → ρ ((x ∨ m) ∧ m′) - ρ ((x ∨ m) ∧ a) ≡ ρ (x ∧ m′) - ρ (x ∧ a)
  inc-eq {a} {m′} m x m≤a a≤m′ = diff-ring (ρ ((x ∨ m) ∧ m′)) (ρ ((x ∨ m) ∧ a)) (ρ (x ∧ m′)) (ρ (x ∧ a)) (ρ (x ∧ m)) (ρ m) (shiftZ m x _ (trans m≤a a≤m′)) (shiftZ m x _ m≤a)

  massC-join : ∀ {p q a b} (h : HNFrom p q a b) {m} x → m ≤ a → massC h (x ∨ m) ≡ massC h x
  massC-join (nilF _) x _ = PE.refl
  massC-join (stepF {a} {m = m′} sem _ _ rest) {m} x m≤a =
    PE.cong₂ _+_ (inc-eq m x m≤a (proj₁ (proj₁ sem))) (massC-join rest x (trans m≤a (proj₁ (proj₁ sem))))

  wsumC-join : ∀ {p q a b} (h : HNFrom p q a b) {m} x → m ≤ a → wsumC h (x ∨ m) ≡ wsumC h x
  wsumC-join (nilF _) x _ = PE.refl
  wsumC-join (stepF {a} {m = m′} sem _ _ rest) {m} x m≤a =
    PE.cong₂ _+_ (PE.cong (λ t → (+ denom rest) * dg a m′ * t) (inc-eq m x m≤a (proj₁ (proj₁ sem))))
                 (PE.cong (λ t → (+ rk a m′) * t) (wsumC-join rest x (trans m≤a (proj₁ (proj₁ sem)))))

  meet-base : ∀ {a x} → a ≤ x → ρ (x ∧ a) ≡ ρ a
  meet-base a≤x = ρ-cong (antisym (x∧y≤y _ _) (∧-greatest a≤x refl))

  mass≡massC : ∀ {p q a b} (h : HNFrom p q a b) x → a ≤ x → mass h x ≡ massC h x
  mass≡massC (nilF _) x _ = PE.refl
  mass≡massC (stepF {a} {m} sem _ _ rest) x a≤x =
    PE.cong₂ _+_ (PE.cong (λ t → ρ (x ∧ m) - t) (PE.sym (meet-base a≤x)))
      (PE.trans (mass≡massC rest (x ∨ m) (y≤x∨y x m)) (massC-join rest x refl))

  wsum≡wsumC : ∀ {p q a b} (h : HNFrom p q a b) x → a ≤ x → wsum h x ≡ wsumC h x
  wsum≡wsumC (nilF _) x _ = PE.refl
  wsum≡wsumC (stepF {a} {m} sem _ _ rest) x a≤x =
    PE.cong₂ _+_ (PE.cong (λ t → (+ denom rest) * dg a m * (ρ (x ∧ m) - t)) (PE.sym (meet-base a≤x)))
      (PE.cong (λ t → (+ rk a m) * t) (PE.trans (wsum≡wsumC rest (x ∨ m) (y≤x∨y x m)) (wsumC-join rest x refl)))
