{-# OPTIONS --safe --without-K #-}
-- Mayer–Vietoris for 2ℤ and 3ℤ inside ℤ.
-- The pair (6, −6) ∈ 2ℤ ⊕ 3ℤ sums to zero, so `Algebra.MayerVietoris.middle` returns −6 together with witnesses
-- that it lies in both subgroups, that is in 6ℤ = 2ℤ ∩ 3ℤ. The returned element is read off by `refl`.
module Algebra.MayerVietorisExample where

open import Data.Integer.Base using (ℤ; +_; -_; _*_; _+_)
import Data.Integer.Properties as ZP
open import Data.Product.Base using (Σ; ∃; _,_; _×_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)

group = ZP.+-0-abelianGroup

open import Algebra.DeletionComplex group using (Subgroup)
open import Algebra.MayerVietoris group using (cell; middle)

multiples : ℤ → Subgroup _
multiples d = record
  { member = λ x → ∃ λ k → x ≡ d * k
  ; ε-closed = + 0 , sym (ZP.*-zeroʳ d)
  ; ∙-closed = λ { (a , e) (b , f) → a + b , trans (cong₂ _+_ e f) (sym (ZP.*-distribˡ-+ d a b)) }
  ; ⁻¹-closed = λ { (a , e) → - a , trans (cong -_ e) (ZP.neg-distribʳ-* d a) }
  ; resp = λ { refl m → m }
  }
  where
  open import Relation.Binary.PropositionalEquality using (cong₂)

two three : Subgroup _
two = multiples (+ 2)
three = multiples (+ 3)

-- 6 ∈ 2ℤ, −6 ∈ 3ℤ, and 6 + (−6) = 0.
witness : Σ ℤ λ x → _
witness = middle two three {+ 6} { - (+ 6)} (+ 3 , refl) ( - (+ 2) , refl) refl

intersection-element : proj₁ witness ≡ - (+ 6)
intersection-element = refl

-- and it is a multiple of 2 and of 3
in-two : proj₁ (proj₁ (proj₁ (proj₂ witness))) ≡ - (+ 3)
in-two = refl
