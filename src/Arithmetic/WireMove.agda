{-# OPTIONS --safe --without-K #-}
-- The wire law of Eto, The Integers We Thought We Knew, §2.2 and Lemma A.1(c):
-- contracting a leg at p with the p-end of an identity wire from p to q gives the
-- same coefficients with the leg at q.
-- https://hexagonmath.org/pdf/2612.04265v1#page=43
--
-- As a restriction: group the moved leg (alphabet m) with the near wire end
-- (alphabet m) into one leg of alphabet m × m.  The trace map  (j , a) ↦ [j = a]
-- sends this grouped leg to a one-letter leg, the far wire end now carries the
-- old leg's index, and all other legs are untouched.
open import Algebra.Bundles using (CommutativeSemiring)
module Arithmetic.WireMove {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R
open import Tensor.Finite R
open import Tensor.Restriction R using (Restricts; restricts; witness)
open import Tensor.Product R using (_++ᴹ_)
open import Arithmetic.CrossingRoute R using (slices; lift-maps)
open import Matrix.Base semiring using (delta-right)
open import Matrix.Kronecker R using (sum-combine)
open import Data.Nat.Base using (ℕ) renaming (_*_ to _×ₙ_)
open import Data.Fin.Base using (Fin; combine; remQuot)
open import Data.Fin.Properties using (remQuot-combine)
open import Data.Product.Base using (_,_; uncurry)
open import Data.List.Base using ([]; _∷_)
open import Data.Unit.Base using (tt)
import Relation.Binary.PropositionalEquality as E

private variable m : ℕ

private
  pair : ∀ {n} → (Fin n → Fin m → Carrier) → Fin (n ×ₙ m) → Carrier
  pair {m} {n} f p = uncurry f (remQuot {n} m p)

  unpack : ∀ {n} (F : Fin n → Fin m → Carrier) a b → pair F (combine a b) ≈ F a b
  unpack F a b = reflexive (E.cong (uncurry F) (remQuot-combine a b))

-- Leg u ⊗ identity wire; first leg is (old leg , near end), second the far end.
wire-source : (Fin m → Carrier) → Tensor ((m ×ₙ m) ∷ m ∷ [])
wire-source u (p , b , tt) = pair (λ j a → u j * I a b) p

-- The same coefficients carried by the far end; the grouped leg is now trivial.
wire-target : (Fin m → Carrier) → Tensor (1 ∷ m ∷ [])
wire-target u (_ , b , tt) = u b

private
  wire-maps : ∀ m → Maps (1 ∷ m ∷ []) ((m ×ₙ m) ∷ m ∷ [])
  wire-maps m = (λ _ → pair {m} (I {m})) ∷ I ∷ []

wire-move : (u : Fin m → Carrier) → Restricts (wire-source u) (wire-target u)
wire-move {m} u = restricts (wire-maps m) proof
  where
  F : Fin m → Fin m → Fin m → Carrier
  F b j a = u j * I a b
  proof : act (wire-maps m) (wire-source u) ≈ᵗ wire-target u
  proof (o , b , tt) =
    trans (sum-cong-≋ {m ×ₙ m} (λ p → *-cong refl
      (delta-left b (λ b′ → wire-source u (p , b′ , tt)))))
    (trans (sum-combine m {m} _)
    (trans (sum-cong-≋ {m} (λ j → trans
      (sum-cong-≋ {m} (λ a → *-cong (unpack I j a) (unpack (F b) j a)))
      (delta-left j (F b j))))
    (delta-right b u)))

-- The move inside a larger tensor: the spectator legs ds keep identity maps.
wire-move-tensor : ∀ ds (U : Tensor (m ∷ ds)) →
  Restricts (slices ds (λ x → wire-source (λ j → U (j , x))))
            (slices ds (λ x → wire-target (λ j → U (j , x))))
wire-move-tensor {m} ds U = restricts (idMaps ds ++ᴹ wire-maps m)
  (lift-maps ds (wire-maps m) (λ x → wire-source (λ j → U (j , x)))
    (λ x → wire-target (λ j → U (j , x)))
    (λ x → witness (wire-move (λ j → U (j , x)))))
