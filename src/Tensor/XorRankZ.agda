{-# OPTIONS --safe --without-K #-}
-- Exact tensor ranks of the 2×2×2 XOR and diagonal tensors over ℤ.
--
-- X(a,b,c) = 1 iff a ⊕ b ⊕ c = 0, D(a,b,c) = 1 iff a = b = c, as integer tensors.
-- Results: rank_ℤ X = 3 (`X-le-3`, `X-not-le-2`) and rank_ℤ D = 2 (`D-le-2`, `D-not-le-1`), equal to the ranks over F₂
-- (`Tensor.XorRankF2`).
-- Upper bound for X: with z = e₀ − e₁, X = e₀⊗e₀⊗z + e₁⊗e₁⊗z + (e₀+e₁)⊗(e₀+e₁)⊗e₁. This is Karatsuba for the group ring
--   ℤ[g]/(g²−1): P = x₀y₀, Q = x₁y₁, R = (x₀+x₁)(y₀+y₁), and the coefficients are P+Q and R−P−Q.
-- Lower bound: reduction mod 2 (`par`, a ring homomorphism ℤ → F₂) maps a decomposition over ℤ to one over F₂, which
-- does not exist. Rank over ℚ is smaller: X ≅ ℚ[C₂] ≅ ℚ×ℚ is diagonalizable, so the bound 3 depends on the characteristic.
--
-- Relation to the Gaussian common-frame obstruction. The obstruction in examples/haskell/XorProfileObstruction.hs
-- (sites A, B, C = A xor B, a frame-independent scalar assignment that is linear in each frame) is a statement about
-- profiles and Gaussian common frames; it makes no claim about tensor rank. The statement here is the integral and F₂ rank
-- of one tensor and the equality of its flattening heights with those of D (`Arithmetic.XorFlatteningHeights`). Neither
-- implies the other: equal flattening profiles and equal heights hold while the tensor ranks differ (3 against 2).
-- An arithmetic certificate for one 2×2×2 tensor over ℤ and F₂, not a statement about general tensors.
module Tensor.XorRankZ where

open import Data.Bool.Base using (Bool; true; false; not; _∧_; _xor_; if_then_else_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_]; ∣_∣; _⊖_)
import Data.Integer.Properties as Z
import Data.Nat.Properties as NP
open import Data.Product.Base using (∃; _,_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Empty using (⊥)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; sym; trans)
import Tensor.XorRankF2 as F

Tensor : Set
Tensor = Bool → Bool → Bool → ℤ

X D : Tensor
X a b c = if not (a xor (b xor c)) then + 1 else + 0
D a b c = if (a ∧ b ∧ c) xor (not a ∧ not b ∧ not c) then + 1 else + 0

Vec₂ : Set
Vec₂ = Bool → ℤ

term : Vec₂ → Vec₂ → Vec₂ → Tensor
term u v w a b c = u a ℤ.* (v b ℤ.* w c)

Dec1 Dec2 Dec3 : Tensor → Set
Dec1 T = ∃ λ u → ∃ λ v → ∃ λ w → ∀ a b c → T a b c ≡ term u v w a b c
Dec2 T = ∃ λ u₁ → ∃ λ v₁ → ∃ λ w₁ → ∃ λ u₂ → ∃ λ v₂ → ∃ λ w₂ →
  ∀ a b c → T a b c ≡ term u₁ v₁ w₁ a b c ℤ.+ term u₂ v₂ w₂ a b c
Dec3 T = ∃ λ u₁ → ∃ λ v₁ → ∃ λ w₁ → ∃ λ u₂ → ∃ λ v₂ → ∃ λ w₂ → ∃ λ u₃ → ∃ λ v₃ → ∃ λ w₃ →
  ∀ a b c → T a b c ≡ (term u₁ v₁ w₁ a b c ℤ.+ term u₂ v₂ w₂ a b c) ℤ.+ term u₃ v₃ w₃ a b c

e₀ e₁ ones z : Vec₂
e₀ b = if b then + 0 else + 1
e₁ b = if b then + 1 else + 0
ones _ = + 1
z b = if b then ℤ.- (+ 1) else + 1

X-le-3 : Dec3 X
X-le-3 = e₀ , e₀ , z , e₁ , e₁ , z , ones , ones , e₁ ,
  λ { false false false → refl ; false false true → refl ; false true false → refl ; false true true → refl
    ; true false false → refl ; true false true → refl ; true true false → refl ; true true true → refl }

D-le-2 : Dec2 D
D-le-2 = e₀ , e₀ , e₀ , e₁ , e₁ , e₁ ,
  λ { false false false → refl ; false false true → refl ; false true false → refl ; false true true → refl
    ; true false false → refl ; true false true → refl ; true true false → refl ; true true true → refl }

------------------------------------------------------------------------
-- Parity, a ring homomorphism ℤ → F₂

parN : ℕ → Bool
parN zero = false
parN (suc n) = not (parN n)

par : ℤ → Bool
par x = parN ∣ x ∣

parN-+ : ∀ m n → parN (m ℕ.+ n) ≡ parN m xor parN n
parN-+ zero n = refl
parN-+ (suc m) n = trans (cong not (parN-+ m n)) (not-xor (parN m) (parN n))
  where
  not-xor : ∀ x y → not (x xor y) ≡ not x xor y
  not-xor true true = refl
  not-xor true false = refl
  not-xor false y = refl

parN-* : ∀ m n → parN (m ℕ.* n) ≡ parN m ∧ parN n
parN-* zero n = refl
parN-* (suc m) n = trans (parN-+ n (m ℕ.* n)) (trans (cong (parN n xor_) (parN-* m n)) (lem (parN m) (parN n)))
  where
  open import Data.Bool.Base using (_xor_)
  lem : ∀ x y → y xor (x ∧ y) ≡ not x ∧ y
  lem true y = xor-self y
    where
    xor-self : ∀ y → y xor y ≡ false
    xor-self true = refl
    xor-self false = refl
  lem false y = xor-false y
    where
    xor-false : ∀ y → y xor false ≡ y
    xor-false true = refl
    xor-false false = refl

par-* : ∀ x y → par (x ℤ.* y) ≡ par x ∧ par y
par-* x y = trans (cong parN (Z.abs-* x y)) (parN-* ∣ x ∣ ∣ y ∣)

xor-comm : ∀ x y → x xor y ≡ y xor x
xor-comm true true = refl
xor-comm true false = refl
xor-comm false true = refl
xor-comm false false = refl

xor-cancel : ∀ p a q → q ≡ p xor a → p ≡ q xor a
xor-cancel p a .(p xor a) refl = aux p a
  where
  aux : ∀ p a → p ≡ (p xor a) xor a
  aux true true = refl
  aux true false = refl
  aux false true = refl
  aux false false = refl

-- parity of a difference n ≤ m
parN-∸ : ∀ m n → n ℕ.≤ m → parN (m ℕ.∸ n) ≡ parN m xor parN n
parN-∸ m n h = xor-cancel (parN (m ℕ.∸ n)) (parN n) (parN m)
  (trans (cong parN (sym (NP.m∸n+n≡m h))) (parN-+ (m ℕ.∸ n) n))

parN-⊖ : ∀ m n → parN ∣ m ⊖ n ∣ ≡ parN m xor parN n
parN-⊖ m n with NP.≤-total n m
... | inj₁ n≤m = trans (cong (λ x → parN ∣ x ∣) (Z.⊖-≥ n≤m)) (parN-∸ m n n≤m)
... | inj₂ m≤n = trans (cong (λ x → parN ∣ x ∣) (Z.⊖-≤ m≤n)) (trans (cong parN (Z.∣-i∣≡∣i∣ (+ (n ℕ.∸ m)))) (trans (parN-∸ n m m≤n) (xor-comm (parN n) (parN m))))

par-+ : ∀ x y → par (x ℤ.+ y) ≡ par x xor par y
par-+ (+ m) (+ n) = parN-+ m n
par-+ (+ m) -[1+ n ] = parN-⊖ m (suc n)
par-+ -[1+ m ] (+ n) = trans (parN-⊖ n (suc m)) (comm (parN n) (not (parN m)))
  where
  comm : ∀ x y → x xor y ≡ y xor x
  comm true true = refl
  comm true false = refl
  comm false true = refl
  comm false false = refl
par-+ -[1+ m ] -[1+ n ] = trans (cong (λ q → not (not q)) (parN-+ m n)) (aux (parN m) (parN n))
  where
  aux : ∀ x y → not (not (x xor y)) ≡ not x xor not y
  aux true true = refl
  aux true false = refl
  aux false true = refl
  aux false false = refl

------------------------------------------------------------------------
-- Reduction mod 2

reduce : Vec₂ → F.Vec₂
reduce u a = par (u a)

par-term : ∀ u v w a b c → par (term u v w a b c) ≡ F.term (reduce u) (reduce v) (reduce w) a b c
par-term u v w a b c = trans (par-* (u a) (v b ℤ.* w c)) (cong (par (u a) ∧_) (par-* (v b) (w c)))

par-X : ∀ a b c → par (X a b c) ≡ F.X a b c
par-X false false false = refl
par-X false false true = refl
par-X false true false = refl
par-X false true true = refl
par-X true false false = refl
par-X true false true = refl
par-X true true false = refl
par-X true true true = refl

par-D : ∀ a b c → par (D a b c) ≡ F.D a b c
par-D false false false = refl
par-D false false true = refl
par-D false true false = refl
par-D false true true = refl
par-D true false false = refl
par-D true false true = refl
par-D true true false = refl
par-D true true true = refl

X-not-le-2 : Dec2 X → ⊥
X-not-le-2 (u₁ , v₁ , w₁ , u₂ , v₂ , w₂ , h) = F.X-not-le-2
  (reduce u₁ , reduce v₁ , reduce w₁ , reduce u₂ , reduce v₂ , reduce w₂ , λ a b c →
    trans (sym (par-X a b c)) (trans (cong par (h a b c)) (trans (par-+ (term u₁ v₁ w₁ a b c) (term u₂ v₂ w₂ a b c))
      (cong₂ _xor_ (par-term u₁ v₁ w₁ a b c) (par-term u₂ v₂ w₂ a b c)))))

D-not-le-1 : Dec1 D → ⊥
D-not-le-1 (u , v , w , h) = F.D-not-le-1
  (reduce u , reduce v , reduce w , λ a b c → trans (sym (par-D a b c)) (trans (cong par (h a b c)) (par-term u v w a b c)))
