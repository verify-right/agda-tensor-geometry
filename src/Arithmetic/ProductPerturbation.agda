{-# OPTIONS --safe --without-K #-}
-- Perturbation bound for a product of integers.
--
-- Let (x₁, y₁), …, (xₙ, yₙ) be pairs of integers with ∣xᵢ∣ ≤ B, ∣yᵢ∣ ≤ B and ∣xᵢ − yᵢ∣ ≤ e. Then
--     ∣x₁⋯xₙ − y₁⋯yₙ∣ ≤ n · e · B^(n ∸ 1)                                   (`product-perturbation`).
-- At n = 0 both products are 1 and both sides are 0, so truncated subtraction in the exponent is harmless.
--
-- Proof. The telescoping identity replaces one factor at a time:
--     x · X − y · Y = (x − y) · X + y · (X − Y)                               (`telescope`)
-- with X = x₂⋯xₙ and Y = y₂⋯yₙ. Here ∣X∣ ≤ B^(n−1) (`bound-prod`) and, by induction, ∣X − Y∣ ≤ (n−1) · e ·
-- B^(n−2), so the two terms are bounded by e · B^(n−1) and B · (n−1) · e · B^(n−2) = (n−1) · e · B^(n−1)
-- (`absorb`; at n = 1 both sides of `absorb` are 0). Unfolding the induction gives the usual sum
--     x₁⋯xₙ − y₁⋯yₙ = Σᵢ (x₁⋯xᵢ₋₁)(xᵢ − yᵢ)(yᵢ₊₁⋯yₙ),
-- whose n terms are each bounded by e · B^(n−1).
--
-- The pairs are stored in one list, so the two factor lists have equal length by construction.
-- Reuses `Arithmetic.HeightCalculus.bound-+`, `bound-*` and `bound-mono`.
module Arithmetic.ProductPerturbation where

open import Data.List.Base using (List; []; _∷_; foldr; length; map)
open import Data.List.Properties using (length-map)
open import Data.List.Relation.Unary.All as All using (All; []; _∷_)
open import Data.List.Relation.Unary.All.Properties using (map⁺)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _*_; _^_; _∸_)
import Data.Nat.Properties as NP
open import Data.Integer.Base using (ℤ; +_; _-_) renaming (_+_ to _+ᶻ_; _*_ to _*ᶻ_)
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality as PE using (_≡_)

open import Arithmetic.HeightCalculus using (Bound; bound-+; bound-*; bound-mono)

-- The product of a list of integers; the empty product is 1.
prod : List ℤ → ℤ
prod = foldr _*ᶻ_ (+ 1)

-- n factors bounded by B have product bounded by Bⁿ.
bound-prod : ∀ {B} xs → All (Bound B) xs → Bound (B ^ length xs) (prod xs)
bound-prod []       []       = NP.≤-refl
bound-prod (x ∷ xs) (h ∷ hs) = bound-* x (prod xs) h (bound-prod xs hs)

-- A pair (x, y) with ∣x∣ ≤ B, ∣y∣ ≤ B and ∣x − y∣ ≤ e.
record Close (B e : ℕ) (p : ℤ × ℤ) : Set where
  constructor close
  field
    left  : Bound B (proj₁ p)
    right : Bound B (proj₂ p)
    gap   : Bound e (proj₁ p - proj₂ p)

lefts rights : List (ℤ × ℤ) → List ℤ
lefts  = map proj₁
rights = map proj₂

private
  telescope : ∀ x y X Y → (x - y) *ᶻ X +ᶻ y *ᶻ (X - Y) ≡ x *ᶻ X - y *ᶻ Y
  telescope = solve-∀

  -- B · (n · e · B^(n ∸ 1)) = n · e · Bⁿ, including n = 0.
  absorb : ∀ B e n → B * (n * e * B ^ (n ∸ 1)) ≡ n * e * B ^ n
  absorb B e zero    = NP.*-zeroʳ B
  absorb B e (suc m) = begin
    B * (k * B ^ m) ≡⟨ PE.sym (NP.*-assoc B k (B ^ m)) ⟩
    B * k * B ^ m   ≡⟨ PE.cong (_* B ^ m) (NP.*-comm B k) ⟩
    k * B * B ^ m   ≡⟨ NP.*-assoc k B (B ^ m) ⟩
    k * B ^ suc m   ∎
    where
    open PE.≡-Reasoning
    k = suc m * e

  -- e · Bⁿ + B · (n · e · B^(n ∸ 1)) = (n + 1) · e · Bⁿ.
  budget : ∀ B e n → e * B ^ n + B * (n * e * B ^ (n ∸ 1)) ≡ suc n * e * B ^ n
  budget B e n = PE.trans (PE.cong (λ t → e * B ^ n + t) (absorb B e n))
                          (PE.sym (NP.*-distribʳ-+ (B ^ n) e (n * e)))

  bound-lefts : ∀ {B e} ps → All (Close B e) ps → Bound (B ^ length ps) (prod (lefts ps))
  bound-lefts {B} ps cs =
    PE.subst (λ n → Bound (B ^ n) (prod (lefts ps))) (length-map proj₁ ps)
             (bound-prod (lefts ps) (map⁺ (All.map Close.left cs)))

-- ∣x₁⋯xₙ − y₁⋯yₙ∣ ≤ n · e · B^(n ∸ 1).
product-perturbation : ∀ {B e} ps → All (Close B e) ps →
  Bound (length ps * e * B ^ (length ps ∸ 1)) (prod (lefts ps) - prod (rights ps))
product-perturbation             []             []       = ℕ.z≤n
product-perturbation {B} {e} ((x , y) ∷ ps) (c ∷ cs) =
  PE.subst (Bound (suc n * e * B ^ n)) (telescope x y X Y)
    (bound-mono {x = (x - y) *ᶻ X +ᶻ y *ᶻ (X - Y)} (NP.≤-reflexive (budget B e n))
      (bound-+ ((x - y) *ᶻ X) (y *ᶻ (X - Y))
        (bound-* (x - y) X (Close.gap c) (bound-lefts ps cs))
        (bound-* y (X - Y) (Close.right c) (product-perturbation ps cs))))
  where
  n = length ps
  X = prod (lefts ps)
  Y = prod (rights ps)
