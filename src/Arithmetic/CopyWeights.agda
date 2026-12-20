{-# OPTIONS --safe --without-K #-}
-- Eto, The Integers We Thought We Knew, Lemma A.3, steps 1–3.
-- https://hexagonmath.org/pdf/2612.04265v1#page=43
-- There are n+1 letters and l+1 old participating sites. The active
-- indices are g at the new site, then pairs (h,v) at the old sites.
import Data.Nat.Base
module Arithmetic.CopyWeights (n : Data.Nat.Base.ℕ) where

open import Data.Nat.Base as Nat using (ℕ; zero; suc)
open import Data.Integer.Base using (ℤ; +_; _+_; _-_; _*_; -_; _≤_; +≤+)
import Data.Integer.Properties as Z
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.Fin.Base using (Fin; remQuot; toℕ)
open import Data.List.Base using ([]; _∷_; replicate)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; trans; sym)
open import Algebra.Bundles using (CommutativeRing)
open import Tensor.Decomposition (CommutativeRing.commutativeSemiring Z.+-*-commutativeRing)
  using ([]; _∷_) renaming (Pure to Weights)
open import Tensor.Index using (Index; Shape)
import Data.Rational.Properties as Q
open import Arithmetic.LevelRestriction Q.+-*-commutativeRing using (total)

q = suc n
p = q Nat.* q
tail : ℕ → Shape
tail l = replicate l p
active : ℕ → Shape
active l = q ∷ p ∷ tail l
letter : Fin q → ℤ
letter i = + toℕ i
h v : Fin p → ℤ
h a = letter (proj₁ (remQuot {q} q a))
v a = letter (proj₂ (remQuot {q} q a))

Same : ∀ l → (Fin p → ℤ) → ℤ → Index (tail l) → Set
Same zero f z tt = ⊤
Same (suc l) f z (a , x) = (f a ≡ z) × Same l f z x

uniform : ∀ l → (Fin p → ℤ) → Weights (tail l)
uniform zero f = []
uniform (suc l) f = f ∷ uniform l f

square : ℤ → ℤ
square x = x * x

centre : ℕ → ℕ
centre l = n Nat.+ l Nat.* n

first second third : ∀ l → Weights (active l)
first l = letter ∷ (λ a → (+ n - h a) + + l * v a) ∷ uniform l (λ b → + n - v b)
second l = (λ i → square (letter i)) ∷ (λ a → - square (h a) + + 2 * h a * (+ l * v a))
  ∷ uniform l (λ b → - (+ 2 * h b * v b))
third l = (λ _ → + 0) ∷ (λ a → - (+ l * square (v a))) ∷ uniform l (λ b → square (v b))

balance spread : ∀ l → ℤ → Index (tail l) → ℤ
balance l z = total (uniform l (λ b → v b - z))
spread l z = total (uniform l (λ b → square (v b - z)))

private
  tail₁ : ∀ l z x → total (uniform l (λ b → + n - v b)) x ≡
    + l * (+ n - z) - balance l z x
  tail₁ zero z tt = sym (trans (cong (_- + 0) (Z.*-zeroˡ (+ n - z))) refl)
  tail₁ (suc l) z (b , x) rewrite tail₁ l z x | Z.suc-* (+ l) (+ n - z) =
    step (+ n) (v b) z (+ l * (+ n - z)) (balance l z x)
    where
    step : ∀ a b z c d → a - b + (c - d) ≡ a - z + c - (b - z + d)
    step = solve-∀

  tail₂ : ∀ l H z x → Same l h H x →
    total (uniform l (λ b → - (+ 2 * h b * v b))) x ≡
      - (+ 2 * H * (balance l z x + + l * z))
  tail₂ zero H z tt _ = base H z
    where
    base : ∀ a b → + 0 ≡ - (+ 2 * a * (+ 0 + + 0 * b))
    base = solve-∀
  tail₂ (suc l) .(h b) z (b , x) (refl , rest) rewrite tail₂ l (h b) z x rest | Z.suc-* (+ l) z =
    step (h b) (v b) z (balance l z x) (+ l * z)
    where
    step : ∀ a b z c d → - (+ 2 * a * b) + - (+ 2 * a * (c + d)) ≡
      - (+ 2 * a * (b - z + c + (z + d)))
    step = solve-∀

  tail₃ : ∀ l z x → total (uniform l (λ b → square (v b))) x ≡
    spread l z x + + 2 * z * balance l z x + + l * square z
  tail₃ zero z tt = base z
    where
    base : ∀ z → + 0 ≡ + 0 + + 2 * z * + 0 + + 0 * (z * z)
    base = solve-∀
  tail₃ (suc l) z (b , x) rewrite tail₃ l z x | Z.suc-* (+ l) (square z) =
    step (v b) z (spread l z x) (balance l z x) (+ l * square z)
    where
    step : ∀ b z c d e → b * b + (c + + 2 * z * d + e) ≡
      (b - z) * (b - z) + c + + 2 * z * (b - z + d) + (z * z + e)
    step = solve-∀

first-law : ∀ l g a x → total (first l) (g , a , x) ≡
  + centre l + ((letter g - h a) - balance l (v a) x)
first-law l g a x rewrite tail₁ l (v a) x =
  trans (step (letter g) (+ n) (h a) (+ l) (v a) (balance l (v a) x))
    (cong (λ u → u + ((letter g - h a) - balance l (v a) x))
      (sym (trans (Z.pos-+ n (l Nat.* n)) (cong (λ b → + n + b) (Z.pos-* l n)))))
  where
  step : ∀ g n h l v d → g + (n - h + l * v + (l * (n - v) - d)) ≡
    n + l * n + ((g - h) - d)
  step = solve-∀

second-law : ∀ l g a x → Same l h (h a) x →
  letter g - h a ≡ balance l (v a) x →
  total (second l) (g , a , x) ≡ square (letter g - h a)
second-law l g a x same e rewrite tail₂ l (h a) (v a) x same | sym e =
  step (letter g) (h a) (+ l * v a)
  where
  step : ∀ g h w → g * g + (- (h * h) + + 2 * h * w + - (+ 2 * h * (g - h + w))) ≡
    (g - h) * (g - h)
  step = solve-∀

third-law : ∀ l g a x → balance l (v a) x ≡ + 0 →
  total (third l) (g , a , x) ≡ spread l (v a) x
third-law l g a x e rewrite tail₃ l (v a) x | e =
  step (+ l * square (v a)) (spread l (v a) x) (v a)
  where
  step : ∀ u s z → + 0 + (- u + (s + + 2 * z * + 0 + u)) ≡ s
  step = solve-∀
