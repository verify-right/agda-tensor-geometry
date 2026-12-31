{-# OPTIONS --safe --without-K #-}
-- A simultaneous prefix comparison on integer grades is enough for the
-- product loss of their geometric sums. Only the base must be sorted.
-- The window is computed. A larger one can be shared by all
-- samples of a finite law, so their cleared sums have a common scale.
module Arithmetic.ProductLossTransfer where

open import Data.Nat.Base using (ℕ; zero; suc; z≤n; s≤s; _⊔_)
  renaming (_*_ to _*ₙ_; _≤_ to _≤ₙ_; _<_ to _<ₙ_)
import Data.Nat.Properties as N
open import Data.Integer.Base using (ℤ; ∣_∣; +_; -_; _+_; _-_; _*_; _≤_; 0ℤ; +≤+)
import Data.Integer.Properties as Z
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.List.Base using (List; []; _∷_; length)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂)
open import Finite.SumZ using (sumZ; sumZ-head)
open import Arithmetic.PrimeProfileLoss using (loss; credit)
open import Arithmetic.ProfileMixture using (gap)
open import Arithmetic.SignedProfileGrid using (radius; covers; module Window)
open import Arithmetic.DyadicRestrictionBinomialBound using (maxUpTo; le-maxUpTo)

value : ℕ → (ℤ → ℤ) → (ℕ → ℤ) → ℤ
value n f g = sumZ n (λ j → f (g j))

private
  place : List ℕ → ℕ → ℕ
  place [] i = 0
  place (q ∷ qs) zero = q
  place (q ∷ qs) (suc i) = place qs i

  local-sum : ∀ (qs : List ℕ) (w : ℕ → ℕ) δ z p →
    sumZ (length qs) (λ i → + (δ *ₙ w (place qs i)) * (p (place qs i) - z))
    ≡ - (+ δ * loss w qs z p)
  local-sum [] w δ z p = sym (cong -_ (Z.*-zeroʳ (+ δ)))
  local-sum (q ∷ qs) w δ z p =
    trans (sumZ-head (length qs) (λ i → + (δ *ₙ w (place (q ∷ qs) i)) * (p (place (q ∷ qs) i) - z)))
      (trans (cong₂ _+_ (cong (_* (p q - z)) (Z.pos-* δ (w q))) (local-sum qs w δ z p))
             (merge (+ δ) (+ w q) (p q) z (loss w qs z p)))
    where
    merge : ∀ d w y z a → d * w * (y - z) - d * a ≡ - (d * (w * (z - y) + a))
    merge = solve-∀

module Family (n : ℕ) (qs : List ℕ) (g b a : ℕ → ℤ) (p : ℕ → ℕ → ℤ) where
  private
    m = suc (suc (length qs))

    x : ℕ → ℕ → ℤ
    x zero = b
    x (suc zero) = a
    x (suc (suc i)) = p (place qs i)

    rad : ℕ → ℕ
    rad i = radius n (x i)

  width : ℕ
  width = radius n g ⊔ maxUpTo rad (suc (length qs))

  base-in : ∀ j → j <ₙ n → ∣ g j ∣ ≤ₙ width
  base-in j jn = N.≤-trans (covers n g j jn) (N.m≤m⊔n _ _)

  private
    in-window : ∀ i j → i <ₙ m → j <ₙ n → ∣ x i j ∣ ≤ₙ width
    in-window i j im jn = N.≤-trans (covers n (x i) j jn) (N.≤-trans
      (le-maxUpTo rad (suc (length qs)) i (N.≤-pred im)) (N.m≤n⊔m (radius n g) (maxUpTo rad (suc (length qs)))))

  row-in : ∀ j → j <ₙ n → ∣ b j ∣ ≤ₙ width
  row-in j = in-window 0 j (s≤s z≤n)

  col-in : ∀ j → j <ₙ n → ∣ a j ∣ ≤ₙ width
  col-in j = in-window 1 j (s≤s (s≤s z≤n))

  module _ (w : ℕ → ℕ) (t δ : ℕ) where
    private
      c : ℕ → ℤ
      c zero = + t
      c (suc zero) = + (δ *ₙ t)
      c (suc (suc i)) = + (δ *ₙ w (place qs i))

      nn : ∀ i → i <ₙ m → 0ℤ ≤ c i
      nn zero _ = +≤+ z≤n
      nn (suc zero) _ = +≤+ z≤n
      nn (suc (suc i)) _ = +≤+ z≤n

      expand : ∀ k f → let v = value k f in
        gap m c g x f k ≡ credit t δ (v g) (v b) (v a) - + δ * loss w qs (v g) (λ q → v (p q))
      expand k f = trans (sumZ-head (suc (length qs)) term)
        (trans (cong (λ e → term 0 + e) (sumZ-head (length qs) (λ i → term (suc i))))
        (trans (cong (λ e → term 0 + (term 1 + e)) (local-sum qs w δ (v g) (λ q → v (p q))))
          (sym (Z.+-assoc (term 0) (term 1) (- (+ δ * loss w qs (v g) (λ q → v (p q))))))))
        where
        v = value k f
        term = λ i → c i * (v (x i) - v g)

    geometric : ∀ B d H → width ≤ₙ H → (∀ j → suc j <ₙ n → g (suc j) ≤ g j) →
      (∀ k → k ≤ₙ n →
        + δ * loss w qs (sumZ k g) (λ q → sumZ k (p q))
        ≤ credit t δ (sumZ k g) (sumZ k b) (sumZ k a)) →
      let v = value n (Window.F B d H) in
      + δ * loss w qs (v g) (λ q → v (p q)) ≤ credit t δ (v g) (v b) (v a)
    geometric B d H le desc pre = Z.0≤i-j⇒j≤i (Z.≤-trans
      (Window.transfer B d H n m c g x nn desc
        (λ j jn → N.≤-trans (base-in j jn) le) (λ i j im jn → N.≤-trans (in-window i j im jn) le)
        (λ k kn → Z.≤-trans (Z.i≤j⇒0≤j-i (pre k kn)) (Z.≤-reflexive (sym (expand k (λ z → z))))))
      (Z.≤-reflexive (expand n (Window.F B d H))))
