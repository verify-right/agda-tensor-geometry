{-# OPTIONS --safe --without-K #-}
-- A family of overheads can be optimized by finite search. At n choose
-- the cheapest index p ≤ n, rounding its cost up to at least one.
-- For each tolerance it suffices to find one eventual upper bound.
module Algebra.SubexponentialDiagonal where

open import Algebra.SubexponentialSequence using (Subexp; upper; key-pow)
open import Arithmetic.MeanBlock using (argmin; least)
open import Data.Nat.Base using (ℕ; suc; _*_; _+_; _^_; _⊔_; _≤_; z≤n; s≤s)
open import Data.Nat.DivMod using (_/_; _%_; m≡m%n+[m/n]*n)
open import Data.Nat.Properties
open import Data.Fin.Base using (Fin; toℕ; fromℕ<)
open import Data.Fin.Properties using (toℕ-fromℕ<)
open import Data.Product.Base using (∃; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; cong; sym; trans; subst; subst₂)

module _ (f : ℕ → ℕ → ℕ) where
  private
    choices : ∀ n → Fin (suc n) → ℕ
    choices n i = f (toℕ i) n

  pick : ℕ → ℕ
  pick n = toℕ (argmin (choices n))

  diagonal : ℕ → ℕ
  diagonal n = 1 ⊔ f (pick n) n

  diagonal-subexp : (∀ k → 1 ≤ k → ∃ λ p → ∃ λ N →
    ∀ n → N ≤ n → f p n * k ^ n ≤ suc k ^ n) → Subexp diagonal
  diagonal-subexp bound k kp = p + N , both
    where
    p = proj₁ (bound k kp)
    N = proj₁ (proj₂ (bound k kp))
    both : ∀ n → p + N ≤ n → (diagonal n * k ^ n ≤ suc k ^ n) × (k ^ n ≤ diagonal n * suc k ^ n)
    both n le = ≤-trans (≤-reflexive (*-distribʳ-⊔ (k ^ n) 1 (f (pick n) n)))
      (⊔-lub (≤-trans (≤-reflexive (*-identityˡ _)) inc)
        (≤-trans (*-monoˡ-≤ (k ^ n) best)
          (proj₂ (proj₂ (bound k kp)) n (≤-trans (m≤n+m N p) le)))) ,
      ≤-trans inc (≤-trans (≤-reflexive (sym (*-identityˡ _)))
        (*-monoˡ-≤ (suc k ^ n) (m≤m⊔n 1 (f (pick n) n))))
      where
      inc = ^-monoˡ-≤ n (n≤1+n k)
      small = s≤s (≤-trans (m≤m+n p N) le)
      best : f (pick n) n ≤ f p n
      best = ≤-trans (least (choices n) (fromℕ< small))
        (≤-reflexive (cong (λ i → f i n) (toℕ-fromℕ< small)))

split : ∀ n p → n ≡ n % suc p + suc p * (n / suc p)
split n p = trans (m≡m%n+[m/n]*n n (suc p))
  (cong ((n % suc p) +_) (*-comm (n / suc p) (suc p)))

private
  blocks : ∀ c k m q → c * k ^ m ≤ suc k ^ m →
    c ^ q * k ^ (m * q) ≤ suc k ^ (m * q)
  blocks c k m q h = subst₂ _≤_
    (trans (^-distribʳ-* q c (k ^ m)) (cong (c ^ q *_) (^-*-assoc k m q)))
    (^-*-assoc (suc k) m q) (^-monoˡ-≤ q h)

  pad : ∀ c k r a → c * k ^ a ≤ suc k ^ a → c * k ^ (r + a) ≤ suc k ^ (r + a)
  pad c k r a h = subst₂ _≤_ lhs (sym (^-distribˡ-+-* (suc k) r a))
    (*-mono-≤ (^-monoˡ-≤ r (n≤1+n k)) h)
    where
    lhs = trans (sym (*-assoc (k ^ r) c (k ^ a)))
      (trans (cong (_* k ^ a) (*-comm (k ^ r) c)) (trans (*-assoc c (k ^ r) (k ^ a))
        (cong (c *_) (sym (^-distribˡ-+-* k r a)))))

  repeat-rate : ∀ c k p n → c * k ^ suc p ≤ suc k ^ suc p →
    c ^ (n / suc p) * k ^ n ≤ suc k ^ n
  repeat-rate c k p n h = subst (λ u → c ^ q * k ^ u ≤ suc k ^ u)
    (sym (split n p)) (pad (c ^ q) k (n % suc p) (suc p * q) (blocks c k (suc p) q h))
    where q = n / suc p

-- Block length p+1 costs g(p+1) per block, plus overhead h p n.
-- No common convergence threshold for the different h p is required.
block-cost : (ℕ → ℕ) → (ℕ → ℕ → ℕ) → ℕ → ℕ → ℕ
block-cost g h p n = h p n * g (suc p) ^ (n / suc p)

block-diagonal : ∀ g h → Subexp g → (∀ p → Subexp (h p)) →
  Subexp (diagonal (block-cost g h))
block-diagonal g h sg sh = diagonal-subexp (block-cost g h) λ k kp →
  let d = suc (2 * k)
      pos = s≤s z≤n
      p = proj₁ (sg d pos)
      rate = proj₁ (proj₂ (sg d pos) (suc p) (n≤1+n p))
      N = proj₁ (sh p d pos)
  in p , N , λ n le → upper (h p n) (g (suc p) ^ (n / suc p)) _ _ _ _
    (m^n>0 d n) (proj₁ (proj₂ (sh p d pos) n le))
    (repeat-rate (g (suc p)) d p n rate) (key-pow k n)
