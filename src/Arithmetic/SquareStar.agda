{-# OPTIONS --safe --without-K #-}
-- The centre coefficient of Eto's square tensors T_C, as a four-wire star.
--
-- T. Eto, *The Integers We Thought We Knew*, v1, §7.1 and Theorem 7.8 ("The values of T_C"), pp. 31–34,
-- https://hexagonmath.org/pdf/2612.04265v1#page=31 .  On legs a, a′, b, b′ with alphabet Q,
--   T_C(x_a, x_a′, x_b, x_b′) = [x_a = x_a′] · [x_b = x_b′] · C(x_a, x_b),
-- i.e. the two diagonal EPR pairs X_Q weighted by the matrix C.
--
-- Here Q = Fin q.  The centre has four wire ends (i, i′, j, j′) and coefficient
--   centre C i i′ j j′ = δ(i, i′) · (δ(j, j′) · C(i, j)).
-- Joining each leg x to one wire end by an identity entry δ(x, ·) and summing over the four ends gives
--   Σ_{i,i′,j,j′} δ(x_a,i) δ(x_a′,i′) δ(x_b,j) δ(x_b′,j′) · centre C i i′ j j′ = centre C x_a x_a′ x_b x_b′
-- (`star-sum`), by four applications of `Matrix.Base.delta-left`.  The right side is the weighted opposite-pair
-- diagonal: it equals C(x_a, x_b) when x_a = x_a′ and x_b = x_b′ (`star-diagonal`) and 0 otherwise
-- (`star-off-left`, `star-off-right`).  No entry of C is assumed nonzero, so zero weights are included; Eto's
-- nonzero hypothesis is needed only later, to cancel c_{hk} against c⁻¹_{hk}.  The proof works over any semiring.
open import Algebra.Bundles using (Semiring)
module Arithmetic.SquareStar {c ℓ} (R : Semiring c ℓ) where

open Semiring R using (Carrier; _≈_; _*_; 0#; 1#; refl; trans; *-cong; *-identityˡ; zeroˡ; zeroʳ)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin; zero; suc)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; cong) renaming (refl to ≡-refl)
open import Matrix.Base R using (Matrix; I; sum; sum-cong-≋; delta-left)

------------------------------------------------------------------------
-- Values of the identity entry.

I-diag : ∀ {q} (i : Fin q) → I i i ≈ 1#
I-diag zero    = refl
I-diag (suc i) = I-diag i

I-off : ∀ {q} {i j : Fin q} → i ≢ j → I i j ≈ 0#
I-off {i = zero}  {zero}  ne = ⊥-elim (ne ≡-refl) where open import Data.Empty using (⊥-elim)
I-off {i = zero}  {suc j} ne = refl
I-off {i = suc i} {zero}  ne = refl
I-off {i = suc i} {suc j} ne = I-off (λ e → ne (cong suc e))

------------------------------------------------------------------------
-- The centre coefficient map and the four-wire star.

centre : ∀ {q} → Matrix q q → Fin q → Fin q → Fin q → Fin q → Carrier
centre C i i′ j j′ = I i i′ * (I j j′ * C i j)

-- Contraction of a four-index coefficient with one identity entry per wire end.
star : ∀ {q} → (Fin q → Fin q → Fin q → Fin q → Carrier) → Fin q → Fin q → Fin q → Fin q → Carrier
star K xa xa′ xb xb′ =
  sum (λ i → I xa i * sum (λ i′ → I xa′ i′ * sum (λ j → I xb j * sum (λ j′ → I xb′ j′ * K i i′ j j′))))

-- Four delta collapses: the star of any K is K at the leg labels.
star-collapse : ∀ {q} (K : Fin q → Fin q → Fin q → Fin q → Carrier) xa xa′ xb xb′ →
  star K xa xa′ xb xb′ ≈ K xa xa′ xb xb′
star-collapse {q} K xa xa′ xb xb′ =
  trans (sum-cong-≋ {q} (λ i → *-cong refl
          (sum-cong-≋ {q} (λ i′ → *-cong refl
            (sum-cong-≋ {q} (λ j → *-cong refl (delta-left xb′ (K i i′ j))))))))
  (trans (sum-cong-≋ {q} (λ i → *-cong refl
          (sum-cong-≋ {q} (λ i′ → *-cong refl (delta-left xb (λ j → K i i′ j xb′))))))
  (trans (sum-cong-≋ {q} (λ i → *-cong refl (delta-left xa′ (λ i′ → K i i′ xb xb′))))
         (delta-left xa (λ i → K i xa′ xb xb′))))

-- The four-delta sum equals the weighted opposite-pair diagonal.
star-sum : ∀ {q} (C : Matrix q q) xa xa′ xb xb′ →
  star (centre C) xa xa′ xb xb′ ≈ I xa xa′ * (I xb xb′ * C xa xb)
star-sum C = star-collapse (centre C)

star-diagonal : ∀ {q} (C : Matrix q q) {xa xa′ xb xb′ : Fin q} → xa ≡ xa′ → xb ≡ xb′ →
  star (centre C) xa xa′ xb xb′ ≈ C xa xb
star-diagonal C {xa} {_} {xb} ≡-refl ≡-refl =
  trans (star-sum C xa xa xb xb)
    (trans (*-cong (I-diag xa) (trans (*-cong (I-diag xb) refl) (*-identityˡ _))) (*-identityˡ _))

star-off-left : ∀ {q} (C : Matrix q q) {xa xa′ : Fin q} xb xb′ → xa ≢ xa′ →
  star (centre C) xa xa′ xb xb′ ≈ 0#
star-off-left C {xa} {xa′} xb xb′ ne =
  trans (star-sum C xa xa′ xb xb′) (trans (*-cong (I-off ne) refl) (zeroˡ _))

star-off-right : ∀ {q} (C : Matrix q q) xa xa′ {xb xb′ : Fin q} → xb ≢ xb′ →
  star (centre C) xa xa′ xb xb′ ≈ 0#
star-off-right C xa xa′ {xb} {xb′} ne =
  trans (star-sum C xa xa′ xb xb′)
    (trans (*-cong refl (trans (*-cong (I-off ne) refl) (zeroˡ _))) (zeroʳ _))
