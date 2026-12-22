{-# OPTIONS --safe --without-K #-}
-- An executable placed price satisfying the singleton transport, and the
-- singleton-at-end instance for the five legs a, a′, b, b′, O.
--
-- The price `spread ds y` adds up the sites of the legs of `ds` that carry
-- information, that is the legs of dimension other than 1.  It ignores the
-- coefficients, so it is not a price of Eto's paper; it is the smallest
-- function that distinguishes placements and satisfies `splice-price`, which
-- is what makes it a usable test of the interface.
module Arithmetic.SquarePriceTransportExample where

open import Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Data.Nat.Properties using (+-*-commutativeSemiring)
open import Data.List.Base using ([]; _∷_; _++_; length)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Function.Base using (_∘_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; trans)
open import Tensor.Finite +-*-commutativeSemiring using (Tensor; Shape)
open import Arithmetic.SquarePriceTransport +-*-commutativeSemiring
  using (splice; skip; fresh; module Placed)

------------------------------------------------------------------------
-- The price

-- A leg of dimension 1 is free; any other leg costs its site.
charge : ℕ → ℕ → ℕ
charge zero          s = s
charge (suc zero)    s = 0
charge (suc (suc _)) s = s

spread : ∀ ds → (Fin (length ds) → ℕ) → ℕ
spread []       y = 0
spread (d ∷ ds) y = charge d (y zero) + spread ds (y ∘ suc)

price : ∀ {ds} → (Fin (length ds) → ℕ) → Tensor ds → ℕ
price {ds} y T = spread ds y

------------------------------------------------------------------------
-- The splice law holds on the nose

spread-splice : ∀ ds es (y : Fin (length (ds ++ 1 ∷ es)) → ℕ) →
  spread (ds ++ 1 ∷ es) y ≡ spread (ds ++ es) (y ∘ skip ds es)
spread-splice []       es y = refl
spread-splice (d ∷ ds) es y =
  cong (charge d (y zero) +_) (spread-splice ds es (y ∘ suc))

open Placed {P = ℕ} {C = ℕ} _≡_ refl trans price using (Adjoin)

adjoin : Adjoin
adjoin = record { splice-price = λ ds es T i nz y → spread-splice ds es y }

open Adjoin adjoin using (at-front; at-end-4)

------------------------------------------------------------------------
-- The five legs a, a′, b, b′ of a 2-letter weighted square, centre O last

square4 : Shape
square4 = 2 ∷ 2 ∷ 2 ∷ 2 ∷ []

-- All-ones four-leg tensor; only one nonzero entry is needed below.
T : Tensor square4
T _ = 1

-- Sites: the four vertices at 10, 20, 30, 40 and the centre O at 7.
sites : Fin 5 → ℕ
sites zero                            = 10
sites (suc zero)                      = 20
sites (suc (suc zero))                = 30
sites (suc (suc (suc zero)))          = 40
sites (suc (suc (suc (suc zero))))    = 7
sites (suc (suc (suc (suc (suc ())))))

-- The centre is adjoined at position 4, after b′.
centre-position : fresh square4 [] ≡ suc (suc (suc (suc zero)))
centre-position = refl

-- The four vertex sites, read off the five-site assignment.
vertices : Fin 4 → ℕ
vertices zero                   = 10
vertices (suc zero)             = 20
vertices (suc (suc zero))       = 30
vertices (suc (suc (suc zero))) = 40

-- The old legs keep positions 0..3, hence their sites.
placement : ∀ k → sites (skip square4 [] k) ≡ vertices k
placement zero                   = refl
placement (suc zero)             = refl
placement (suc (suc zero))       = refl
placement (suc (suc (suc zero))) = refl

-- The singleton-at-end instance: the centre leg costs nothing, whatever site
-- it is placed at, and the four vertex legs keep their sites.
centre-free : price sites (splice square4 [] T) ≡ price (sites ∘ skip square4 []) T
centre-free = at-end-4 T (zero , zero , zero , zero , tt) (λ ()) sites

-- Both sides evaluate: 10 + 20 + 30 + 40.
value : price sites (splice square4 [] T) ≡ 100
value = refl

-- The same tensor priced without the centre leg.
value-4 : price (sites ∘ skip square4 []) T ≡ 100
value-4 = refl

-- Moving the centre to any other site leaves the price unchanged, because the
-- centre leg has dimension 1.  This is the content of the transport on this
-- instance.
moved : ℕ → Fin 5 → ℕ
moved s zero                         = 10
moved s (suc zero)                   = 20
moved s (suc (suc zero))             = 30
moved s (suc (suc (suc zero)))       = 40
moved s (suc (suc (suc (suc zero)))) = s
moved s (suc (suc (suc (suc (suc ())))))

centre-anywhere : ∀ s → price (moved s) (splice square4 [] T) ≡ 100
centre-anywhere s = refl

------------------------------------------------------------------------
-- The front instance of the same law, for comparison: a singleton centre
-- placed before a, a′, b, b′ has the same price.

front-sites : Fin 5 → ℕ
front-sites zero                         = 7
front-sites (suc k)                      = vertices k

centre-first : price front-sites (splice [] square4 T) ≡ price (front-sites ∘ suc) T
centre-first = at-front square4 T (zero , zero , zero , zero , tt) (λ ()) front-sites

front-value : price front-sites (splice [] square4 T) ≡ 100
front-value = refl
