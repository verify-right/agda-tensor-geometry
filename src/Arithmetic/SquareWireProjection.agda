{-# OPTIONS --safe --without-K #-}
-- The centre tensor of a square of wires that joins opposite ends.
--
-- In the square-exponent argument of T. Eto, *The Integers We Thought We Knew*, v1, §7,
-- https://hexagonmath.org/pdf/2612.04265v1 , four wire ends of size L meet at a centre node.  The node used there
-- connects each end to the opposite one: with ends labelled a, b (incoming) and c, d (outgoing),
--   P a b c d = δ_ac δ_bd                                             (`centre`).
-- Contracting the outgoing pair of ends against any two-label tensor f copies f to the incoming labels,
--   Σ_c Σ_d P a b c d f(c, d) = f(a, b)                               (`centre-contractˡ`).
-- Attaching an identity matrix to each of the four ends leaves only two free labels (`centre-four-identities`):
--   Σ_{a,b} δ_ia δ_jb Σ_{c,d} P a b c d δ_ck δ_dl = δ_ik δ_jl.
-- Each step is `Matrix.Base.delta-left` applied once per summed label; no new arithmetic is proved here.
open import Algebra.Bundles using (Semiring)
module Arithmetic.SquareWireProjection {c ℓ} (R : Semiring c ℓ) where

open Semiring R hiding (zero)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Matrix.Base R using (I; delta-left; sum; sum-cong-≋; *-distribˡ-sum)

-- The centre: end a is joined to end c, and end b to end d.
centre : ∀ {L : ℕ} → Fin L → Fin L → Fin L → Fin L → Carrier
centre a b c d = I a c * I b d

-- Summing the outgoing pair against f returns f at the incoming pair.
centre-contractˡ : ∀ {L} (f : Fin L → Fin L → Carrier) (a b : Fin L) →
  sum {L} (λ c → sum {L} (λ d → centre a b c d * f c d)) ≈ f a b
centre-contractˡ {L} f a b =
  trans (sum-cong-≋ {L} (λ c →
           trans (sum-cong-≋ {L} (λ d → *-assoc (I a c) (I b d) (f c d)))
                 (trans (sym (*-distribˡ-sum {L} (I a c) (λ d → I b d * f c d)))
                        (*-congˡ (delta-left b (f c))))))
        (delta-left a (λ c → f c b))

-- Identity matrices on all four ends: two free label pairs remain, joined across the square.
centre-four-identities : ∀ {L} (i j k l : Fin L) →
  sum {L} (λ a → sum {L} (λ b →
    (I i a * I j b) * sum {L} (λ c → sum {L} (λ d → centre a b c d * (I c k * I d l))))) ≈ I i k * I j l
centre-four-identities {L} i j k l =
  trans (sum-cong-≋ {L} (λ a → sum-cong-≋ {L} (λ b →
           *-congˡ (centre-contractˡ (λ c d → I c k * I d l) a b))))
        (centre-contractˡ (λ a b → I a k * I b l) i j)
