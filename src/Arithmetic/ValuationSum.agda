{-# OPTIONS --safe --without-K #-}
-- Unique minimum: if v(a) = e and v(b) > e then v(a + b) = e. Precisely, from factorizations a = pᵉu and b = p^{e+d+1}w
-- with p ∤ u, a + b = pᵉ(u + p^{d+1}w) and p ∤ u + p^{d+1}w, because p divides the second summand. No primality of p is needed.
-- `sum-higher` iterates `plus-higher` over a list of terms of higher valuation: the unique-minimum rule for finite sums.
open import Data.Nat.Base using (ℕ)
module Arithmetic.ValuationSum (q : ℕ) where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _^_)
import Data.Nat.Properties as NP
open import Data.Nat.Divisibility using (_∣_; ∣m+n∣n⇒∣m; m∣m*n; ∣-trans; n∣m*n)
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Relation.Nullary using (¬_)
open import Data.List.Base using (List; []; _∷_)
open import Data.Product.Base using (Σ; _,_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import NumberTheory.Valuation q using (Factorization; factorization; exponent; unit; equation; coprime; p)

-- p ∣ p^{d+1}·w.
private
  p∣high : ∀ d w → p ∣ p ^ suc d * w
  p∣high d w = ∣-trans (m∣m*n {p} (p ^ d)) (m∣m*n {p * p ^ d} w)

plus-higher : ∀ {a b} (d : ℕ) (u w e : ℕ) → a ≡ p ^ e * u → b ≡ p ^ (e + suc d) * w → ¬ p ∣ u → Factorization (a + b)
plus-higher {a} {b} d u w e ea eb p∤u = factorization e (u + p ^ suc d * w) eq nd
  where
  eq : a + b ≡ p ^ e * (u + p ^ suc d * w)
  eq = trans (cong₂ _+_ ea eb) (trans (cong (p ^ e * u +_) (cong (_* w) (NP.^-distribˡ-+-* p e (suc d))))
    (sym (trans (NP.*-distribˡ-+ (p ^ e) u (p ^ suc d * w)) (cong (p ^ e * u +_) (sym (NP.*-assoc (p ^ e) (p ^ suc d) w))))))
  nd : ¬ p ∣ u + p ^ suc d * w
  nd h = p∤u (∣m+n∣n⇒∣m h (p∣high d w))

-- b has valuation above e: b = p^(e+d+1)·w for some d, w.
Higher : ℕ → ℕ → Set
Higher e b = Σ ℕ (λ d → Σ ℕ (λ w → b ≡ p ^ (e + suc d) * w))

total : List ℕ → ℕ
total [] = 0
total (b ∷ bs) = b + total bs

-- a + Σ bs has exponent e (and some unit) when a does and every b ∈ bs is of higher valuation.
cast : ∀ {x y} → x ≡ y → Factorization x → Factorization y
cast refl G = G

exponent-cast : ∀ {x y} (e : x ≡ y) (G : Factorization x) → exponent (cast e G) ≡ exponent G
exponent-cast refl G = refl

sum-higher : ∀ bs {a} (F : Factorization a) → All (Higher (exponent F)) bs → Σ (Factorization (a + total bs)) (λ G → exponent G ≡ exponent F)
sum-higher [] {a} F [] = cast (sym (NP.+-identityʳ a)) F , exponent-cast (sym (NP.+-identityʳ a)) F
sum-higher (b ∷ bs) {a} F ((d , w , eb) ∷ hs) with sum-higher bs (plus-higher d (unit F) w (exponent F) (equation F) eb (coprime F)) hs
... | G , eG = cast (NP.+-assoc a b (total bs)) G , trans (exponent-cast (NP.+-assoc a b (total bs)) G) eG

------------------------------------------------------------------------
-- Equal valuations: cancellation of the normalized residues.
-- For a = pᵉu and b = pᵉw with p ∤ u, p ∤ w:  a + b = pᵉ(u + w).
--   * if p ∤ u + w, then a + b has valuation exactly e (`plus-equal`);
--   * if p ∣ u + w, say u + w = p·c, then pᵉ⁺¹ ∣ a + b with quotient c (`plus-equal-cancel`).
-- The two cases are the dichotomy used when the leading residues of two terms may cancel.

private
  eq-sum : ∀ {a b} e u w → a ≡ p ^ e * u → b ≡ p ^ e * w → a + b ≡ p ^ e * (u + w)
  eq-sum {a} {b} e u w ea eb = trans (cong₂ _+_ ea eb) (sym (NP.*-distribˡ-+ (p ^ e) u w))

plus-equal : ∀ {a b} e u w → a ≡ p ^ e * u → b ≡ p ^ e * w → ¬ p ∣ u + w → Factorization (a + b)
plus-equal e u w ea eb nd = factorization e (u + w) (eq-sum e u w ea eb) nd

plus-equal-cancel : ∀ {a b} e u w c → a ≡ p ^ e * u → b ≡ p ^ e * w → u + w ≡ p * c → a + b ≡ p ^ suc e * c
plus-equal-cancel {a} {b} e u w c ea eb h = trans (eq-sum e u w ea eb)
  (trans (cong (p ^ e *_) h) (sym (trans (cong (_* c) (NP.*-comm p (p ^ e))) (NP.*-assoc (p ^ e) p c))))
