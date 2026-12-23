{-# OPTIONS --safe --without-K #-}
-- Convolution of fibre counts over 𝔽₂ (`count-convolution`).
-- f(x₁,x₂) = x₁·x₂ on 𝔽₂² has fibre counts (3,1); g(y₁,y₂) = y₁ on 𝔽₂² has (2,2).
-- Pairs (x,y) with f x + g y = 0: 3·2 + 1·2 = 8 of 16, and with value 1: 8, both by `refl`.
module Counting.CountConvolutionExample where

open import Data.Nat.Base using (_*_; _+_)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Vec.Base using (Vec; lookup)
open import Data.Fin.Properties using (_≟_)
open import Function.Bundles using (mk⇔)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Freyd.F2 using (F; o; i; _⊕_; _⊗_)
open import Counting.Finite using (count; vectors)
open import Counting.CountProduct using (finite-×)
open import Counting.CountConvolution
open import Data.Product.Base using (_,_)

V : Set
V = Vec F 2

f g : V → F
f x = lookup x zero ⊗ lookup x (suc zero)
g y = lookup y zero

-- c − k = k + c in 𝔽₂.
sub : F → F → F
sub c k = k ⊕ c

sub-⇔ : ∀ a b c → (a ⊕ b ≡ c) Function.Bundles.⇔ (b ≡ sub c a)
sub-⇔ o o o = mk⇔ (λ _ → refl) (λ _ → refl)
sub-⇔ o o i = mk⇔ (λ ()) (λ ())
sub-⇔ o i o = mk⇔ (λ ()) (λ ())
sub-⇔ o i i = mk⇔ (λ _ → refl) (λ _ → refl)
sub-⇔ i o o = mk⇔ (λ ()) (λ ())
sub-⇔ i o i = mk⇔ (λ _ → refl) (λ _ → refl)
sub-⇔ i i o = mk⇔ (λ _ → refl) (λ _ → refl)
sub-⇔ i i i = mk⇔ (λ ()) (λ ())

open Convolution _⊕_ sub sub-⇔

fibres-f : count (vectors 2 2) (λ x → f x ≟ o) ≡ 3
fibres-f = refl

fibres-g : count (vectors 2 2) (λ y → g y ≟ o) ≡ 2
fibres-g = refl

zeros-sum : count (finite-× (vectors 2 2) (vectors 2 2)) (λ { (x , y) → (f x ⊕ g y) ≟ o }) ≡ 8
zeros-sum = refl

-- The theorem: the pair count is the convolution of the fibre counts.
conv : count (finite-× (vectors 2 2) (vectors 2 2)) (λ { (x , y) → (f x ⊕ g y) ≟ o })
     ≡ count (vectors 2 2) (λ x → f x ≟ o) * count (vectors 2 2) (λ y → g y ≟ o)
       + count (vectors 2 2) (λ x → f x ≟ i) * count (vectors 2 2) (λ y → g y ≟ i)
conv = count-convolution (vectors 2 2) (vectors 2 2) f g o
