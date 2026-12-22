{-# OPTIONS --safe --without-K #-}
-- The rational vector space ℚ^d as a module for Arithmetic.ConvexClipTransport,
-- with the dot product as linear form.  The clip identity therefore holds in
-- every finite dimension.
module Arithmetic.ConvexClipTransportVec where

open import Arithmetic.ConvexClipTransport
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _*_)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Vec.Base using (Vec; []; _∷_; zipWith; map; replicate)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; trans; sym)

private
  variable d : ℕ

  _⊞_ : Vec ℚ d → Vec ℚ d → Vec ℚ d
  _⊞_ = zipWith _+_

  scale : ℚ → Vec ℚ d → Vec ℚ d
  scale s = map (s *_)

  zero′ : Vec ℚ d
  zero′ = replicate _ 0ℚ

  ⊞-assoc : (x y z : Vec ℚ d) → (x ⊞ y) ⊞ z ≡ x ⊞ (y ⊞ z)
  ⊞-assoc [] [] [] = refl
  ⊞-assoc (a ∷ x) (b ∷ y) (c ∷ z) = cong₂ _∷_ (Q.+-assoc a b c) (⊞-assoc x y z)

  ⊞-comm : (x y : Vec ℚ d) → x ⊞ y ≡ y ⊞ x
  ⊞-comm [] [] = refl
  ⊞-comm (a ∷ x) (b ∷ y) = cong₂ _∷_ (Q.+-comm a b) (⊞-comm x y)

  ⊞-identityˡ : (x : Vec ℚ d) → zero′ ⊞ x ≡ x
  ⊞-identityˡ [] = refl
  ⊞-identityˡ (a ∷ x) = cong₂ _∷_ (Q.+-identityˡ a) (⊞-identityˡ x)

  scale-zero : (x : Vec ℚ d) → scale 0ℚ x ≡ zero′
  scale-zero [] = refl
  scale-zero (a ∷ x) = cong₂ _∷_ (Q.*-zeroˡ a) (scale-zero x)

  scale-one : (x : Vec ℚ d) → scale 1ℚ x ≡ x
  scale-one [] = refl
  scale-one (a ∷ x) = cong₂ _∷_ (Q.*-identityˡ a) (scale-one x)

  scale-assoc : ∀ s t (x : Vec ℚ d) → scale (s * t) x ≡ scale s (scale t x)
  scale-assoc s t [] = refl
  scale-assoc s t (a ∷ x) = cong₂ _∷_ (Q.*-assoc s t a) (scale-assoc s t x)

  scale-distribʳ : ∀ s t (x : Vec ℚ d) → scale (s + t) x ≡ scale s x ⊞ scale t x
  scale-distribʳ s t [] = refl
  scale-distribʳ s t (a ∷ x) = cong₂ _∷_ (Q.*-distribʳ-+ a s t) (scale-distribʳ s t x)

  scale-distribˡ : ∀ s (x y : Vec ℚ d) → scale s (x ⊞ y) ≡ scale s x ⊞ scale s y
  scale-distribˡ s [] [] = refl
  scale-distribˡ s (a ∷ x) (b ∷ y) = cong₂ _∷_ (Q.*-distribˡ-+ s a b) (scale-distribˡ s x y)

  dot : Vec ℚ d → Vec ℚ d → ℚ
  dot [] [] = 0ℚ
  dot (a ∷ x) (b ∷ y) = a * b + dot x y

  dot-⊞ : (c x y : Vec ℚ d) → dot c (x ⊞ y) ≡ dot c x + dot c y
  dot-⊞ [] [] [] = refl
  dot-⊞ (c ∷ cs) (a ∷ x) (b ∷ y) = trans (cong (c * (a + b) +_) (dot-⊞ cs x y)) (step c a b _ _)
    where
    step : ∀ c a b p q → c * (a + b) + (p + q) ≡ (c * a + p) + (c * b + q)
    step = solve-∀

  dot-scale : ∀ s (c x : Vec ℚ d) → dot c (scale s x) ≡ s * dot c x
  dot-scale s [] [] = sym (Q.*-zeroʳ s)
  dot-scale s (c ∷ cs) (a ∷ x) = trans (cong (c * (s * a) +_) (dot-scale s cs x)) (step s c a _)
    where
    step : ∀ s c a p → c * (s * a) + s * p ≡ s * (c * a + p)
    step = solve-∀

  dot-zero : (c : Vec ℚ d) → dot c zero′ ≡ 0ℚ
  dot-zero [] = refl
  dot-zero (c ∷ cs) = trans (cong₂ _+_ (Q.*-zeroʳ c) (dot-zero cs)) (Q.+-identityˡ 0ℚ)

-- ℚ^d
ℚ^ : ℕ → QModule
ℚ^ d = record
  { P = Vec ℚ d ; 𝟎 = zero′ ; _⊕_ = _⊞_ ; _⊙_ = scale
  ; ⊕-assoc = ⊞-assoc ; ⊕-comm = ⊞-comm ; ⊕-identityˡ = ⊞-identityˡ
  ; ⊙-zero = scale-zero ; ⊙-one = scale-one ; ⊙-assoc = scale-assoc
  ; ⊙-distribʳ = scale-distribʳ ; ⊙-distribˡ = scale-distribˡ }

-- the linear form x ↦ ⟨c, x⟩
dotForm : (c : Vec ℚ d) → Linear (ℚ^ d)
dotForm c = record
  { ℓ = dot c ; ℓ-⊕ = dot-⊞ c ; ℓ-⊙ = dot-scale′ ; ℓ-𝟎 = dot-zero c }
  where dot-scale′ = λ s x → dot-scale s c x
