{-# OPTIONS --safe --without-K #-}
-- Factoring the identity delta on a product alphabet, for the square-of-wires centre of
-- T. Eto, *The Integers We Thought We Knew*, v1, §7, https://hexagonmath.org/pdf/2612.04265v1 .
--
-- `Arithmetic.SquareWireProjection` builds, on an alphabet of size L, the four-wire centre that joins each
-- incoming end to the opposite outgoing one,
--   centre a b c d = δ(a,c) · δ(b,d).
-- Eto's square tensors pair two copies of an alphabet, Q × Q with Q = Fin q (so L = q * q), and index the
-- paired alphabet by `Data.Fin.Base.combine`. Here we show the identity delta on the paired alphabet factors
-- into the two component deltas,
--   δ(combine a a′, combine c c′) ≈ δ(a,c) · δ(a′,c′)                               (`I-combine`),
-- using that `Data.Fin.Properties.combine-injectiveˡ`/`combine-injectiveʳ` make `combine` injective in each
-- argument, so `combine a a′ = combine c c′` iff `a = c` and `a′ = c′`.
--
-- Applying `I-combine` to both factors of the paired centre gives
--   centre {q*q} (combine a a′) (combine b b′) (combine c c′) (combine d d′)
--     ≈ centre {q} a b c d · centre {q} a′ b′ c′ d′                                 (`centre-combine`),
-- i.e. the trivial centre on Q × Q is the tensor of two opposite identity wires, one on each copy of Q. Forming
-- this product swaps the middle two of the four delta factors past each other; that needs no commutativity
-- hypothesis on R, because every delta entry is 0# or 1#, and 0# and 1# commute with every element of a
-- semiring (`central01`, `mid-swap`). Elementary bookkeeping about `combine` and `I`; not a port of a formal
-- source.
open import Algebra.Bundles using (Semiring)
module Arithmetic.SquareWireDelta {c ℓ} (R : Semiring c ℓ) where

open Semiring R using (Carrier; _≈_; _*_; 0#; 1#; refl; sym; trans; *-cong; *-congˡ; *-congʳ; *-assoc
                       ; *-identityˡ; *-identityʳ; zeroˡ; zeroʳ)
open import Data.Fin.Base using (Fin; combine)
open import Data.Fin.Properties using (combine-injectiveˡ; combine-injectiveʳ; _≟_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Nullary using (yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl)
open import Matrix.Base R using (I)
open import Arithmetic.SquareWireProjection R using (centre)
open import Arithmetic.SquareStar R using (I-diag; I-off)

------------------------------------------------------------------------
-- Every delta entry is 0# or 1#, and such entries commute with everything.

I01 : ∀ {n} (i j : Fin n) → I i j ≈ 0# ⊎ I i j ≈ 1#
I01 i j with i ≟ j
... | yes refl = inj₂ (I-diag i)
... | no  neq  = inj₁ (I-off neq)

central01 : ∀ {x} → x ≈ 0# ⊎ x ≈ 1# → ∀ y → x * y ≈ y * x
central01 (inj₁ x≈0) y = trans (*-congʳ x≈0) (trans (zeroˡ y) (sym (trans (*-congˡ x≈0) (zeroʳ y))))
central01 (inj₂ x≈1) y = trans (*-congʳ x≈1) (trans (*-identityˡ y) (sym (trans (*-congˡ x≈1) (*-identityʳ y))))

------------------------------------------------------------------------
-- The identity delta on a paired alphabet factors into the two component deltas.

I-combine : ∀ {q r} (a c : Fin q) (a′ c′ : Fin r) → I (combine a a′) (combine c c′) ≈ I a c * I a′ c′
I-combine a c a′ c′ with a′ ≟ c′
... | no a′≠c′ = trans (I-off (λ eq → a′≠c′ (combine-injectiveʳ a a′ c c′ eq)))
                       (sym (trans (*-congˡ (I-off a′≠c′)) (zeroʳ (I a c))))
... | yes refl with a ≟ c
...   | no a≠c  = trans (I-off (λ eq → a≠c (combine-injectiveˡ a a′ c a′ eq)))
                        (sym (trans (*-congʳ (I-off a≠c)) (zeroˡ (I a′ a′))))
...   | yes refl = trans (I-diag (combine a a′)) (sym (trans (*-cong (I-diag a) (I-diag a′)) (*-identityˡ 1#)))

------------------------------------------------------------------------
-- Interpretation: the trivial centre on Q × Q is the tensor of two opposite identity wires.

centre-combine : ∀ {q} (a b c d a′ b′ c′ d′ : Fin q) →
  centre (combine a a′) (combine b b′) (combine c c′) (combine d d′) ≈ centre a b c d * centre a′ b′ c′ d′
centre-combine a b c d a′ b′ c′ d′ =
  trans (*-cong (I-combine a c a′ c′) (I-combine b d b′ d′))
        (trans (*-assoc (I a c) (I a′ c′) (I b d * I b′ d′))
          (trans (*-congˡ (trans (sym (*-assoc (I a′ c′) (I b d) (I b′ d′)))
                   (trans (*-congʳ (central01 (I01 a′ c′) (I b d))) (*-assoc (I b d) (I a′ c′) (I b′ d′)))))
                 (sym (*-assoc (I a c) (I b d) (I a′ c′ * I b′ d′)))))
