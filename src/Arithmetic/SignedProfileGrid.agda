{-# OPTIONS --safe --without-K #-}
-- A single interval [-H,H] for signed grades. On this interval, for B>0,
-- F z = (B+d) ((B+d)B)^H ((B+d)/B)^z. The prefactor is shared by
-- all terms of the comparison. A zero terminal slope handles rank zero.
module Arithmetic.SignedProfileGrid where

open import Data.Nat.Base using (ℕ; suc; zero; z≤n; pred)
  renaming (_≤_ to _≤ₙ_; _<_ to _<ₙ_; _+_ to _+ₙ_)
import Data.Nat.Properties as N
open import Data.Integer.Base using (ℤ; ∣_∣; +_; -_; -[1+_]; _+_; _-_; _*_; _≤_; 0ℤ; +≤+; -≤+)
import Data.Integer.Properties as Z
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂)
open import Relation.Nullary using (yes; no)
open import Data.Empty using (⊥-elim)
open import Arithmetic.GeometricSupport using (module Grid)
open import Arithmetic.ProfileMixture using (gap; module Compare)
open import Arithmetic.DyadicRestrictionBinomialBound using (maxUpTo; le-maxUpTo)

-- A computable radius for any prefix. Extra entries are never used
-- to bound a nonempty prefix.
radius : ℕ → (ℕ → ℤ) → ℕ
radius n f = maxUpTo (λ i → ∣ f i ∣) (pred n)

covers : ∀ n f i → i <ₙ n → ∣ f i ∣ ≤ₙ radius n f
covers (suc n) f i lt = le-maxUpTo (λ j → ∣ f j ∣) n i (N.≤-pred lt)

private
  neg-le : ∀ z → - z ≤ + ∣ z ∣
  neg-le (+ zero) = Z.≤-refl
  neg-le (+ suc n) = -≤+
  neg-le -[1+ n ] = Z.≤-refl

  translate : ∀ i j h → i + h - (j + h) ≡ i - j
  translate = solve-∀

module Window (B d H : ℕ) where
  private
    module G = Grid B d (H +ₙ H)
    ix : ℤ → ℕ
    ix z = ∣ z + + H ∣

    exact : ∀ z → ∣ z ∣ ≤ₙ H → + ix z ≡ z + + H
    exact z le = Z.0≤i⇒+∣i∣≡i (Z.≤-trans (Z.≤-reflexive (sym (Z.+-inverseʳ z)))
      (Z.+-monoʳ-≤ z (Z.≤-trans (neg-le z) (+≤+ le))))

    upper : ∀ z → ∣ z ∣ ≤ₙ H → ix z ≤ₙ H +ₙ H
    upper z le = N.≤-trans (Z.∣i+j∣≤∣i∣+∣j∣ z (+ H)) (N.+-monoˡ-≤ H le)

    mono : ∀ x y → ∣ x ∣ ≤ₙ H → ∣ y ∣ ≤ₙ H → x ≤ y → ix x ≤ₙ ix y
    mono x y hx hy le = Z.drop‿+≤+ (Z.≤-trans (Z.≤-reflexive (exact x hx))
      (Z.≤-trans (Z.+-monoˡ-≤ (+ H) le) (Z.≤-reflexive (sym (exact y hy)))))

  F slope : ℤ → ℤ
  F z = G.F (ix z)
  slope z = G.s (ix z)

  positive : ∀ z → 0ℤ ≤ F z
  positive z = +≤+ z≤n

  slope-nonneg : ∀ z → 0ℤ ≤ slope z
  slope-nonneg z = +≤+ z≤n

  slope-mono : ∀ x y → ∣ x ∣ ≤ₙ H → ∣ y ∣ ≤ₙ H → x ≤ y → slope x ≤ slope y
  slope-mono x y hx hy le = G.monotone _ _ (mono x y hx hy le) (upper y hy)

  monotone : ∀ x y → ∣ x ∣ ≤ₙ H → ∣ y ∣ ≤ₙ H → x ≤ y → F x ≤ F y
  monotone x y hx hy le = G.F-mono _ _ (mono x y hx hy le) (upper y hy)

  support : ∀ x y → ∣ x ∣ ≤ₙ H → ∣ y ∣ ≤ₙ H → slope x * (y - x) ≤ F y - F x
  support x y hx hy = Z.≤-trans (Z.≤-reflexive (cong (slope x *_) (sym
    (trans (cong₂ _-_ (exact y hy) (exact x hx)) (translate y x (+ H))))))
    (G.support _ _ (upper x hx) (upper y hy))

  module _ (n m : ℕ) (c g : ℕ → ℤ) (x : ℕ → ℕ → ℤ)
    (nn : ∀ p → p <ₙ m → 0ℤ ≤ c p)
    (desc : ∀ j → suc j <ₙ n → g (suc j) ≤ g j)
    (gu : ∀ j → j <ₙ n → ∣ g j ∣ ≤ₙ H)
    (xu : ∀ p j → p <ₙ m → j <ₙ n → ∣ x p j ∣ ≤ₙ H) where
    private
      w : ℕ → ℤ
      w i with i N.<? n
      ... | yes _ = slope (g i)
      ... | no _ = 0ℤ

      on : ∀ i → i <ₙ n → w i ≡ slope (g i)
      on i lt with i N.<? n
      ... | yes _ = refl
      ... | no ne = ⊥-elim (ne lt)

      last : 0ℤ ≤ w n
      last with n N.<? n
      ... | yes _ = +≤+ z≤n
      ... | no _ = Z.≤-refl

      decrease : ∀ j → j <ₙ n → w (suc j) ≤ w j
      decrease j lt = Z.≤-trans step (Z.≤-reflexive (sym (on j lt)))
        where
        step : w (suc j) ≤ slope (g j)
        step with suc j N.<? n
        ... | yes h = G.monotone _ _ (mono _ _ (gu _ h) (gu j lt) (desc j h)) (upper (g j) (gu j lt))
        ... | no _ = +≤+ z≤n

    transfer : (∀ k → k ≤ₙ n → 0ℤ ≤ gap m c g x (λ z → z) k) → 0ℤ ≤ gap m c g x F n
    transfer = Compare.transfer m c g x (λ z → z) n F w nn decrease last
      (λ p j pm jn → Z.≤-trans (Z.≤-reflexive (cong (_* (x p j - g j)) (on j jn)))
        (support (g j) (x p j) (gu j jn) (xu p j pm jn)))
