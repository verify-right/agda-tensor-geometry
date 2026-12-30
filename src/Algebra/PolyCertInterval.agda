{-# OPTIONS --safe --without-K #-}
-- Evaluate at a rational corner without division. Both operations use
-- the product denominator, so no coprimality or degree tests are needed.
module Algebra.PolyCertInterval where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _≤_; z≤n; s≤s)
open import Data.Nat.Properties
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; subst; sym)
open import Data.Product.Base using (_×_; _,_)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Data.List.Base using ([]; _∷_)
open import Algebra.PolyCertSyntax using (Poly; Mon)

infixl 6 _⊞_
infixl 7 _⊠_
data Expr (I : Set) : Set where
  var : I → Expr I
  lit : ℕ → Expr I
  _⊞_ _⊠_ : Expr I → Expr I → Expr I

module _ {I : Set} where
  power : I → ℕ → Expr I
  power i zero = lit 1
  power i (suc e) = var i ⊠ power i e

  mixed : ∀ {n} → Mon n → Vec I n → Expr I
  mixed [] [] = lit 1
  mixed (e ∷ es) (i ∷ is) = power i e ⊠ mixed es is

  compile : ∀ {n} → Poly n → Vec I n → Expr I
  compile [] is = lit 0
  compile ((c , e) ∷ p) is = lit c ⊠ mixed e is ⊞ compile p is

  den : ℕ → Expr I → ℕ
  den b (var i) = b
  den b (lit k) = 1
  den b (p ⊞ q) = den b p * den b q
  den b (p ⊠ q) = den b p * den b q

  num : ℕ → (I → ℕ) → Expr I → ℕ
  num b t (var i) = t i
  num b t (lit k) = k
  num b t (p ⊞ q) = den b q * num b t p + den b p * num b t q
  num b t (p ⊠ q) = num b t p * num b t q

  cap : ℕ → Expr I → ℕ
  cap M (var i) = M
  cap M (lit k) = k
  cap M (p ⊞ q) = cap M p + cap M q
  cap M (p ⊠ q) = cap M p * cap M q

  lip : ℕ → ℕ → Expr I → ℕ
  lip M h (var i) = h
  lip M h (lit k) = 0
  lip M h (p ⊞ q) = lip M h p + lip M h q
  lip M h (p ⊠ q) = lip M h p * cap M q + cap M p * lip M h q

  den-pos : ∀ b → 1 ≤ b → ∀ (p : Expr I) → 1 ≤ den b p
  den-pos b b₊ (var i) = b₊
  den-pos b b₊ (lit k) = ≤-refl
  den-pos b b₊ (p ⊞ q) = *-mono-≤ (den-pos b b₊ p) (den-pos b b₊ q)
  den-pos b b₊ (p ⊠ q) = *-mono-≤ (den-pos b b₊ p) (den-pos b b₊ q)

-- u = l + error, u/d ≤ C and error/d ≤ L/b.
record Range (b d l u C L : ℕ) : Set where
  constructor bound
  field
    err : ℕ
    span : u ≡ l + err
    top : u ≤ d * C
    width : b * err ≤ d * L

private
  dist : ∀ d e l m x y → e * (l + x) + d * (m + y) ≡ (e * l + d * m) + (e * x + d * y)
  dist = solve-∀

  route : ∀ b x y d e → b * (e * x + d * y) ≡ e * (b * x) + d * (b * y)
  route = solve-∀

  collect : ∀ d e x y → e * (d * x) + d * (e * y) ≡ (d * e) * (x + y)
  collect = solve-∀

  times : ∀ l m x y → (l + x) * (m + y) ≡ l * m + (x * (m + y) + l * y)
  times = solve-∀

  route₂ : ∀ b x y l v → b * (x * v + l * y) ≡ (b * x) * v + l * (b * y)
  route₂ = solve-∀

  collect₂ : ∀ d e L N C D → (d * L) * (e * D) + (d * C) * (e * N) ≡ (d * e) * (L * D + C * N)
  collect₂ = solve-∀

  swap : ∀ d e C D → (d * C) * (e * D) ≡ (d * e) * (C * D)
  swap = solve-∀

plus : ∀ {b d e l m u v C D L N} → Range b d l u C L → Range b e m v D N →
  Range b (d * e) (e * l + d * m) (e * u + d * v) (C + D) (L + N)
plus {b} {d} {e} {l} {m} {_} {_} {C} {D} {L} {N} (bound x refl U X) (bound y refl V Y) =
  bound (e * x + d * y) (dist d e l m x y)
    (≤-trans (+-mono-≤ (*-monoʳ-≤ e U) (*-monoʳ-≤ d V)) (≤-reflexive (collect d e C D)))
    (≤-trans (≤-reflexive (route b x y d e))
      (≤-trans (+-mono-≤ (*-monoʳ-≤ e X) (*-monoʳ-≤ d Y)) (≤-reflexive (collect d e L N))))

times-bound : ∀ {b d e l m u v C D L N} → Range b d l u C L → Range b e m v D N →
  Range b (d * e) (l * m) (u * v) (C * D) (L * D + C * N)
times-bound {b} {d} {e} {l} {m} {_} {_} {C} {D} {L} {N} (bound x refl U X) (bound y refl V Y) =
  bound (x * (m + y) + l * y) (times l m x y)
    (≤-trans (*-mono-≤ U V) (≤-reflexive (swap d e C D)))
    (≤-trans (≤-reflexive (route₂ b x y l (m + y)))
      (≤-trans (+-mono-≤ (*-mono-≤ X V) (*-mono-≤ (≤-trans (m≤m+n l x) U) Y))
        (≤-reflexive (collect₂ d e L N C D))))

range : ∀ {I : Set} b M h (t : I → ℕ) → (∀ i → t i + h ≤ b * M) → ∀ p →
  Range b (den b p) (num b t p) (num b (λ i → t i + h) p) (cap M p) (lip M h p)
range b M h t hi (var i) = bound h refl (hi i) ≤-refl
range b M h t hi (lit k) = bound 0 (sym (+-identityʳ k)) (≤-reflexive (sym (*-identityˡ k))) (≤-reflexive (*-zeroʳ b))
range b M h t hi (p ⊞ q) = plus (range b M h t hi p) (range b M h t hi q)
range b M h t hi (p ⊠ q) = times-bound (range b M h t hi p) (range b M h t hi q)
