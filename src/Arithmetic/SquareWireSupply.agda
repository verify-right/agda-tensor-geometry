{-# OPTIONS --safe --without-K #-}
-- The source tensor S of Eto's Theorem 7.8 as a restriction at the centre leg.
--
-- T. Eto, *The Integers We Thought We Knew*, v1, Theorem 7.8 ("The values of T_C"), proof, paragraph
-- "The source", p. 33, https://hexagonmath.org/pdf/2612.04265v1#page=33 .  With Q = Fin q and wires of
-- length L, the source is
--   S = Σ_{h,k ∈ Q} Σ_{ℓ,m ∈ [L]} c_hk e(h,ℓ)(a) ⊗ e(h,ℓ)(a′) ⊗ e(k,m)(b) ⊗ e(k,m)(b′) ⊗ e(ℓ,m)(O).
-- Eto obtains S from T_C ⊗ EPR_L(O,a) ⊗ EPR_L(O,a′) ⊗ EPR_L(O,b) ⊗ EPR_L(O,b′) by a map at O alone that
-- keeps the terms whose wires to a, a′ agree and whose wires to b, b′ agree.  The legs a, a′, b, b′ are
-- untouched, so T_C is a spectator weight.
--
-- Here that map is written with the centre selector P of `Arithmetic.SquareWireProjection`.  The four wire
-- labels at O are (o, o′, p, p′), towards (a, a′, b, b′), and the output label is (ℓ₀, m₀):
--   M (ℓ₀, m₀) (o, o′, p, p′) = P ℓ₀ m₀ o p · P o p o′ p′ = δ(ℓ₀,o) δ(m₀,p) δ(o,o′) δ(p,p′).
-- The sum over the four wire labels is grouped as Σ_{o,p} P ℓ₀ m₀ o p · Σ_{o′,p′} P o p o′ p′ · f(o,o′,p,p′).
--
-- Results.
--   `select`         for any f, this grouped sum equals f(ℓ₀, ℓ₀, m₀, m₀): two applications of
--                    `centre-contractˡ`, the outer one with P ℓ₀ m₀ as the identity pair;
--   `source-entry`   the entry of T_C ⊗ (four wires) at vertex labels (h,ℓ), (h′,ℓ′), (k,m), (k′,m′);
--                    T_C is the four-wire star coefficient `Arithmetic.SquareStar.centre C`;
--   `supply-entry`   the entry of S, T_C(h,h′,k,k′) · δ(ℓ,ℓ₀) δ(ℓ′,ℓ₀) δ(m,m₀) δ(m′,m₀); by `star-sum` it is
--                    C(h,k) when h = h′, k = k′, ℓ = ℓ′ = ℓ₀, m = m′ = m₀ and 0 otherwise;
--   `supply`         applying M at O to the source gives S entrywise: the restriction of Theorem 7.8.
--
-- Scope.  The statement is entrywise: the restriction is the map M on the O leg and identities on the four
-- vertex legs, and these identity maps are applied implicitly by fixing the vertex labels.  The proof works over
-- any semiring and allows zero entries of C; the nonzero hypothesis enters only in the later degeneration.
-- The wire law and the bound F(S) ≤ F(T_C) + 4 log L are not formalized here.  Direct port of the restriction
-- step in Eto's proof.
open import Algebra.Bundles using (Semiring)
module Arithmetic.SquareWireSupply {c ℓ} (R : Semiring c ℓ) where

open Semiring R using (Carrier; _≈_; _*_; trans)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Matrix.Base R using (Matrix; I; sum; sum-cong-≋)
open import Arithmetic.SquareWireProjection R using (centre-contractˡ) renaming (centre to P)
open import Arithmetic.SquareStar R using () renaming (centre to T)

-- Grouped contraction of the four wire labels of f against the selector.
restrictO : ∀ {L : ℕ} → (Fin L → Fin L → Fin L → Fin L → Carrier) → Fin L → Fin L → Carrier
restrictO {L} f ℓ₀ m₀ =
  sum {L} (λ o → sum {L} (λ p → P ℓ₀ m₀ o p * sum {L} (λ o′ → sum {L} (λ p′ → P o p o′ p′ * f o o′ p p′))))

select : ∀ {L} (f : Fin L → Fin L → Fin L → Fin L → Carrier) (ℓ₀ m₀ : Fin L) →
  restrictO f ℓ₀ m₀ ≈ f ℓ₀ ℓ₀ m₀ m₀
select {L} f ℓ₀ m₀ =
  trans (sum-cong-≋ {L} (λ o → sum-cong-≋ {L} (λ p →
           Semiring.*-congˡ R (centre-contractˡ (λ o′ p′ → f o o′ p p′) o p))))
        (centre-contractˡ (λ o p → f o o p p) ℓ₀ m₀)

-- Entry of T_C ⊗ EPR_L(O,a) ⊗ EPR_L(O,a′) ⊗ EPR_L(O,b) ⊗ EPR_L(O,b′); the last four arguments are the O labels.
source-entry : ∀ {q L} (C : Matrix q q) (h h′ k k′ : Fin q) (ℓ₁ ℓ′ m m′ : Fin L) →
  Fin L → Fin L → Fin L → Fin L → Carrier
source-entry C h h′ k k′ ℓ₁ ℓ′ m m′ o o′ p p′ = T C h h′ k k′ * ((I ℓ₁ o * I ℓ′ o′) * (I m p * I m′ p′))

-- Entry of Eto's source S at vertex labels (h,ℓ₁), (h′,ℓ′), (k,m), (k′,m′) and centre label (ℓ₀, m₀).
supply-entry : ∀ {q L} (C : Matrix q q) (h h′ k k′ : Fin q) (ℓ₁ ℓ′ m m′ ℓ₀ m₀ : Fin L) → Carrier
supply-entry C h h′ k k′ ℓ₁ ℓ′ m m′ ℓ₀ m₀ = T C h h′ k k′ * ((I ℓ₁ ℓ₀ * I ℓ′ ℓ₀) * (I m m₀ * I m′ m₀))

-- The restriction of Theorem 7.8: the selector at O carries the source to S.
supply : ∀ {q L} (C : Matrix q q) (h h′ k k′ : Fin q) (ℓ₁ ℓ′ m m′ ℓ₀ m₀ : Fin L) →
  restrictO (source-entry C h h′ k k′ ℓ₁ ℓ′ m m′) ℓ₀ m₀ ≈ supply-entry C h h′ k k′ ℓ₁ ℓ′ m m′ ℓ₀ m₀
supply C h h′ k k′ ℓ₁ ℓ′ m m′ = select (source-entry C h h′ k k′ ℓ₁ ℓ′ m m′)
