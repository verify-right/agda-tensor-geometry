{-# OPTIONS --safe --without-K #-}
-- Horizontal pasting of signed fibre squares.
--
-- For integer matrices M : a × b and P : b × c the product (M ·ᶻ P) x z = Σ_y M x y · P y z is a sum in ℤ.
-- The triangle inequality gives ∣(M ·ᶻ P) x z∣ ≤ (∣M∣ · ∣P∣) x z (`abs-product`), so cancellation inside the
-- product only helps. With `Finite.FiberSquare.horizontal` on the absolute-value matrices this yields
--   * `horizontal-signed`: `Square f g ∣M∣ N` and `Square g h ∣P∣ Q` give `SquareZ f h (M ·ᶻ P) (N · Q)`.
-- The hypotheses are squares over absolute values, as in `Finite.FiberSquareSigned.vertical-signed`;
-- `SquareZ` hypotheses alone would not control the products, because signed fibre sums lose the sizes of the entries.
-- Reference: the triangle inequality for finite sums; Mac Lane, Categories for the Working Mathematician, §IX.6.
module Finite.FiberSquareHorizontal where

open import Finite.FiberSquare
open import Finite.FiberSquareSigned
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _≤_; z≤n)
import Data.Nat.Properties as NP
import Data.Integer.Properties as ℤP
open import Data.Integer.Base using (ℤ; ∣_∣; 0ℤ) renaming (_+_ to _+ᶻ_; _*_ to _*ᶻ_)
open import Data.Fin.Base using (Fin) renaming (zero to fz; suc to fs)
open import Function.Base using (_∘_)
open import Algebra.Properties.Semiring.Sum NP.+-*-semiring using (sum; sum-cong-≋)
open import Relation.Binary.PropositionalEquality as PE using (_≡_; refl; cong; sym; trans; subst)

-- Finite sum in ℤ over Fin.
sumᶻ : ∀ {n} → (Fin n → ℤ) → ℤ
sumᶻ {zero}  f = 0ℤ
sumᶻ {suc n} f = f fz +ᶻ sumᶻ (f ∘ fs)

-- Triangle inequality.
abs-sumᶻ : ∀ {n} (f : Fin n → ℤ) → ∣ sumᶻ f ∣ ≤ sum (λ i → ∣ f i ∣)
abs-sumᶻ {zero}  f = z≤n
abs-sumᶻ {suc n} f = NP.≤-trans (ℤP.∣i+j∣≤∣i∣+∣j∣ (f fz) (sumᶻ (f ∘ fs)))
  (NP.+-mono-≤ NP.≤-refl (abs-sumᶻ (f ∘ fs)))

infixl 7 _·ᶻ_
_·ᶻ_ : ∀ {a b c} → ZMatrix a b → ZMatrix b c → ZMatrix a c
(M ·ᶻ P) x z = sumᶻ (λ y → M x y *ᶻ P y z)

abs-product : ∀ {a b c} (M : ZMatrix a b) (P : ZMatrix b c) x z →
  absM (M ·ᶻ P) x z ≤ (absM M · absM P) x z
abs-product M P x z = NP.≤-trans (abs-sumᶻ (λ y → M x y *ᶻ P y z))
  (NP.≤-reflexive (sum-cong-≋ (λ y → ℤP.∣i*j∣≡∣i∣*∣j∣ (M x y) (P y z))))

sum-mono : ∀ {n} {F G : Fin n → ℕ} → (∀ i → F i ≤ G i) → sum F ≤ sum G
sum-mono {zero}  h = z≤n
sum-mono {suc n} h = NP.+-mono-≤ (h fz) (sum-mono (h ∘ fs))

fiber-mono : ∀ {m n} (g : Fin m → Fin n) (v : Fin n) {F G : Fin m → ℕ} → (∀ y → F y ≤ G y) → fiber g v F ≤ fiber g v G
fiber-mono g v h = sum-mono (λ y → NP.*-monoʳ-≤ (ind (g y) v) (h y))

-- Squares are monotone in the matrix being bounded.
square-mono : ∀ {a b c d} {f : Fin a → Fin c} {g : Fin b → Fin d} {M M′ : Matrix a b} {N : Matrix c d} →
  (∀ x y → M x y ≤ M′ x y) → Square f g M′ N → Square f g M N
square-mono {g = g} le s x v = NP.≤-trans (fiber-mono g v (le x)) (s x v)

horizontal-signed : ∀ {a b c a′ b′ c′} {f : Fin a → Fin a′} {g : Fin b → Fin b′} {h : Fin c → Fin c′}
  {M : ZMatrix a b} {N : Matrix a′ b′} {P : ZMatrix b c} {Q : Matrix b′ c′} →
  Square f g (absM M) N → Square g h (absM P) Q → SquareZ f h (M ·ᶻ P) (N · Q)
horizontal-signed {f = f} {g} {h} {M} {N} {P} {Q} s t =
  square-abs {f = f} {g = h} {M = M ·ᶻ P} {N = N · Q}
    (square-mono {f = f} {g = h} {M = absM (M ·ᶻ P)} {M′ = absM M · absM P} {N = N · Q}
      (abs-product M P) (horizontal {f = f} {g = g} {h = h} {M = absM M} {N = N} {P = absM P} {Q = Q} s t))
