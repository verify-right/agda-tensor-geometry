{-# OPTIONS --safe --without-K #-}
-- A concrete biadditive crossing count instantiating `Arithmetic.SectorParity`.
--
-- Take degree vectors of a fixed size 2, represented as pairs `A = ℕ × ℕ`, with pointwise sum as
-- `_⊕_` and the dot product c (a , b) (a′ , b′) = a * a′ + b * b′ as the crossing count. This is
-- the n = 2 case of the bilinear pairing c(k,l) = Σᵢ kᵢ lᵢ that the row names; both biadditivity
-- laws are the elementary distributivity of `*` over `+` on each coordinate, checked here by the
-- commutative semiring solver. `crossing-rearrange` and `sign-reassociate` from
-- `Arithmetic.SectorParity` then specialise to this `c` by plain function application — no
-- additional proof. The two closing examples instantiate both identities at concrete degree
-- vectors, exhibiting their computational content.
module Arithmetic.SectorParityExample where

open import Data.Nat.Base using (ℕ; _+_; _*_)
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.Integer.Base as ℤ using (ℤ)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; trans; cong₂)

open import Probability.FactorialInversion using (alt)
open import Arithmetic.SectorParity using (crossing-rearrange; sign-reassociate)

Deg : Set
Deg = ℕ × ℕ

_⊕_ : Deg → Deg → Deg
(a , b) ⊕ (a′ , b′) = (a + a′) , (b + b′)

c : Deg → Deg → ℕ
c (a , b) (a′ , b′) = a * a′ + b * b′

private
  -- (x + y) * x′ ≡ x * x′ + y * x′
  distribˡ : ∀ x y x′ → (x + y) * x′ ≡ x * x′ + y * x′
  distribˡ = solve-∀

  -- x * (x′ + y′) ≡ x * x′ + x * y′
  distribʳ : ∀ x x′ y′ → x * (x′ + y′) ≡ x * x′ + x * y′
  distribʳ = solve-∀

  -- (w + y) + (x + z) ≡ w + x + (y + z), used to merge the two coordinatewise distributivities
  -- into the one biadditivity equation for the dot product `c`.
  swap-middle : ∀ w x y z → w + x + (y + z) ≡ (w + y) + (x + z)
  swap-middle = solve-∀

c-biadditiveˡ : ∀ k l m → c (k ⊕ l) m ≡ c k m + c l m
c-biadditiveˡ (a , b) (a′ , b′) (a″ , b″) =
  trans (cong₂ _+_ (distribˡ a a′ a″) (distribˡ b b′ b″))
        (swap-middle (a * a″) (a′ * a″) (b * b″) (b′ * b″))

c-biadditiveʳ : ∀ k l m → c k (l ⊕ m) ≡ c k l + c k m
c-biadditiveʳ (a , b) (a′ , b′) (a″ , b″) =
  trans (cong₂ _+_ (distribʳ a a′ a″) (distribʳ b b′ b″))
        (swap-middle (a * a′) (a * a″) (b * b′) (b * b″))

-- The crossing-count and sign-reassociation identities, specialised to this dot product.
dot-crossing-rearrange : ∀ k l m → c k l + c (k ⊕ l) m ≡ c l m + c k (l ⊕ m)
dot-crossing-rearrange = crossing-rearrange _⊕_ c c-biadditiveˡ c-biadditiveʳ

dot-sign-reassociate :
  ∀ k l m → alt (c k l) ℤ.* alt (c (k ⊕ l) m) ≡ alt (c l m) ℤ.* alt (c k (l ⊕ m))
dot-sign-reassociate = sign-reassociate _⊕_ c c-biadditiveˡ c-biadditiveʳ

-- Concrete blocks k = (1,2), l = (3,1), m = (2,0): both identities compute to `refl`.
_ : c (1 , 2) (3 , 1) + c ((1 , 2) ⊕ (3 , 1)) (2 , 0)
    ≡ c (3 , 1) (2 , 0) + c (1 , 2) ((3 , 1) ⊕ (2 , 0))
_ = dot-crossing-rearrange (1 , 2) (3 , 1) (2 , 0)

_ : alt (c (1 , 2) (3 , 1)) ℤ.* alt (c ((1 , 2) ⊕ (3 , 1)) (2 , 0))
    ≡ alt (c (3 , 1) (2 , 0)) ℤ.* alt (c (1 , 2) ((3 , 1) ⊕ (2 , 0)))
_ = dot-sign-reassociate (1 , 2) (3 , 1) (2 , 0)
