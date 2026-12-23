{-# OPTIONS --safe --without-K #-}
-- Carry-free base-2H encoding of digit vectors with a common leading bit.
--
-- A digit is a pair (b, r) with a leading bit b ∈ {0,1} and a remainder r < H; its value is bH + r.
-- A point of n digits has value Σ dᵢ·(2H)ⁱ (least significant digit first, `val`).
-- If p₁, p₂, p have the same leading bits, the bits cancel in p₁ + p₂ − 2p and each digit of the
-- difference, r₁ + r₂ − 2r, has absolute value < 2H. So val p₁ + val p₂ = 2·val p holds exactly when
-- r₁ + r₂ = 2r in every digit (`carry-free`): no carries occur between positions.
-- Proof: induction on the number of digits; at the lowest digit a + k·B = c + l·B with a, c < B forces
-- a = c (`[m+kn]%n≡m%n`) and then k = l.
-- Source: the digit encoding in Behrend's construction, "On sets of integers which contain no three
-- terms in arithmetic progression", PNAS 32 (1946), doi:10.1073/pnas.32.12.331.
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _<_; _≤_; NonZero)
module Combinatorics.CarryFree (h : ℕ) where

open import Data.Nat.Properties
open import Data.Nat.DivMod using ([m+kn]%n≡m%n; m<n⇒m%n≡m)
open import Data.Bool.Base using (Bool; true; false)
open import Data.Fin.Base using (Fin; toℕ) renaming (zero to fz; suc to fs)
open import Data.Fin.Properties using (toℕ<n)
open import Data.Product.Base using (_×_; _,_)
open import Data.Unit.Base using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; sym; trans)
open import Data.Nat.Tactic.RingSolver using (solve-∀)

H B : ℕ
H = suc h
B = 2 * H

Digit : Set
Digit = Bool × Fin H

bitval : Bool → ℕ
bitval true  = H
bitval false = 0

dval : Digit → ℕ
dval (b , r) = bitval b + toℕ r

Pts : ℕ → Set
Pts zero    = ⊤
Pts (suc n) = Digit × Pts n

val : ∀ {n} → Pts n → ℕ
val {zero}  _       = 0
val {suc n} (d , p) = dval d + B * val p

-- Remainders of the digits.
rs : ∀ {n} → Pts n → Fin n → ℕ
rs {suc n} ((b , r) , p) fz     = toℕ r
rs {suc n} ((b , r) , p) (fs i) = rs p i

SameBits : ∀ {n} → Pts n → Pts n → Set
SameBits {zero}  _              _              = ⊤
SameBits {suc n} ((b , _) , p) ((b′ , _) , q) = b ≡ b′ × SameBits p q

private
  instance
    nzB : NonZero B
    nzB = _

  shift : ∀ w r₁ r₂ r v₁ v₂ v → (w + r₁ + B * v₁) + (w + r₂ + B * v₂) ≡ 2 * (w + r + B * v) →
    (r₁ + r₂) + (v₁ + v₂) * B ≡ 2 * r + (2 * v) * B
  shift w r₁ r₂ r v₁ v₂ v e = +-cancelˡ-≡ (w + w) _ _ (trans (lhs B w r₁ r₂ v₁ v₂) (trans e (sym (rhs B w r v))))
    where
    lhs : ∀ B w r₁ r₂ v₁ v₂ → (w + w) + ((r₁ + r₂) + (v₁ + v₂) * B) ≡ (w + r₁ + B * v₁) + (w + r₂ + B * v₂)
    lhs = solve-∀
    rhs : ∀ B w r v → (w + w) + (2 * r + (2 * v) * B) ≡ 2 * (w + r + B * v)
    rhs = solve-∀

  -- Two numbers below B with the same residue are equal.
  mod-inj : ∀ a c k l → a < B → c < B → a + k * B ≡ c + l * B → a ≡ c
  mod-inj a c k l a<B c<B e = trans (sym (m<n⇒m%n≡m a<B))
    (trans (sym ([m+kn]%n≡m%n a k B)) (trans (cong (_% B) e) (trans ([m+kn]%n≡m%n c l B) (m<n⇒m%n≡m c<B))))
    where open import Data.Nat.DivMod using (_%_)

  small : ∀ (r₁ r₂ : Fin H) → toℕ r₁ + toℕ r₂ < B
  small r₁ r₂ = <-≤-trans (+-mono-< (toℕ<n r₁) (toℕ<n r₂)) (≤-reflexive (sym (two H)))
    where two : ∀ H → 2 * H ≡ H + H
          two = solve-∀

  small₂ : ∀ (r : Fin H) → 2 * toℕ r < B
  small₂ r = *-monoʳ-< 2 (toℕ<n r)

carry-free : ∀ n (p₁ p₂ p : Pts n) → SameBits p₁ p → SameBits p₂ p → val p₁ + val p₂ ≡ 2 * val p →
  ∀ i → rs p₁ i + rs p₂ i ≡ 2 * rs p i
carry-free zero    _ _ _ _ _ _ ()
carry-free (suc n) ((b , r₁) , q₁) ((b₂ , r₂) , q₂) ((b₃ , r) , q) (refl , s₁) (refl , s₂) e = go
  where
  w = bitval b
  k = shift w (toℕ r₁) (toℕ r₂) (toℕ r) (val q₁) (val q₂) (val q) e
  head : toℕ r₁ + toℕ r₂ ≡ 2 * toℕ r
  head = mod-inj (toℕ r₁ + toℕ r₂) (2 * toℕ r) (val q₁ + val q₂) (2 * val q) (small r₁ r₂) (small₂ r) k
  tail : val q₁ + val q₂ ≡ 2 * val q
  tail = *-cancelʳ-≡ _ _ B (+-cancelˡ-≡ (toℕ r₁ + toℕ r₂) _ _ (trans k (cong (_+ (2 * val q) * B) (sym head))))
  go : ∀ i → rs ((b , r₁) , q₁) i + rs ((b , r₂) , q₂) i ≡ 2 * rs ((b , r) , q) i
  go fz     = head
  go (fs i) = carry-free n q₁ q₂ q s₁ s₂ tail i
