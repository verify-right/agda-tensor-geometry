{-# OPTIONS --safe --without-K #-}
-- One-variable pairing factorisation behind the multivariate form of Theorem 5.6 of Camps Moreno et al.,
-- "Duals of multiplicity codes" (Des. Codes Cryptogr. 94:81 (2026), https://doi.org/10.1007/s10623-026-01812-2).
-- Setting of `Arithmetic.MultiplicityOrthogonality`: nodes (Fin s), multiplicity r, weights λ′, Λ P = Σ_a Σ_n λ′ a n · jet_a^n P.
-- Rows ρ = (a, n) are indexed by Fin (s·r) via `combine`; columns are monomials X^e, e < B.
--   J ρ e = jet_a^n X^e,   M ρ ρ′ = δ_{a a′} · λ̄ a (n + n′),   H e e′ = Λ (X^{e+e′}),
-- with λ̄ a m = λ′ a m for m < r and 0 otherwise.  Theorem `pairing-factor`: H = Jᵀ (M J)  (Leibniz rule + anti-diagonal sums).
-- `LinearAlgebra.TensorPairing` then gives the n-variable statements for tensor products and powers:
-- `box-orthogonality` (Theorem 5.6, inclusion half, n variables with the same grid in each variable).
open import Algebra.Bundles using (CommutativeRing)
module Arithmetic.MultiplicityPairing {c ℓ} (R : CommutativeRing c ℓ) where

open import Polynomial.ListRing R using (Poly; coeff; _*ₚ_; at; X; _≈ₚ_; ≈-sym)
import Polynomial.IntegerSolver R as RS
open import Polynomial.ListTaylor R using (taylor; pow; plus; compose-cong)
open import Polynomial.BoundedSum R using (sumN; sumN-cong; sumN-scale)
open import Polynomial.AntiDiagonalSum R using (anti-diagonal)
open import Polynomial.DualFunctional R using (pow-+)
open import Finite.BoundedSumFin R using (sumN-fin)
import Arithmetic.MultiplicityOrthogonality R as MO
open import LinearAlgebra.TensorPairing R using (Factor; power-factor; power-vanishing; Vanishing; form; form-factor; form-vanishing)
open import LinearAlgebra.LevelTriangularPower R using (powerLevel)
open import Polynomial.MonomialExpansion R using (coeff-pow-X; kron-off; kron-neq)
open import Polynomial.UnitNodeVanishing R using (Lt)
open CommutativeRing R using (semiring; commutativeSemiring; Carrier; _*_; _+_; 0#; _≈_; refl; sym; trans; zeroˡ; zeroʳ; +-identityʳ)
  renaming (*-cong to *-cong; +-cong to +-cong′)
open import Matrix.Base semiring using (Matrix; sum; sum-cong-≋; _·_; _ᵀ; I; delta-left; *-distribˡ-sum; *-distribʳ-sum)
open import Matrix.Kronecker commutativeSemiring using (sum-combine; power)
open import Data.Fin.Base using (Fin; toℕ; remQuot; combine; fromℕ<)
import Data.Fin.Base
import Data.Fin.Properties as FP
open import Data.Nat.Base as ℕ using (ℕ; _<_; _∸_)
import Data.Nat.Properties as NP
open import Data.Product.Base using (proj₁; proj₂)
open import Relation.Nullary using (Dec; yes; no)
open import Data.Empty using (⊥-elim)
import Relation.Binary.PropositionalEquality as ≡

module _ (s r : ℕ) (node : Fin s → Carrier) (λ′ : Fin s → Fin r → Carrier) where

  jet = MO.jet s r node λ′
  Λ = MO.Λ s r node λ′
  leibniz = MO.leibniz s r node λ′

  -- λ′ extended by zero.
  lam : Fin s → ℕ → Carrier
  lam a m with m NP.<? r
  ... | yes lt = λ′ a (fromℕ< lt)
  ... | no _ = 0#

  lam-vanish : ∀ a m → r ℕ.≤ m → lam a m ≈ 0#
  lam-vanish a m r≤m with m NP.<? r
  ... | yes lt = ⊥-elim (NP.<⇒≱ lt r≤m)
  ... | no _ = refl

  lam-toℕ : ∀ a (n : Fin r) → lam a (toℕ n) ≈ λ′ a n
  lam-toℕ a n with toℕ n NP.<? r
  ... | yes lt = CommutativeRing.reflexive R (≡.cong (λ′ a) (FP.fromℕ<-toℕ n lt))
  ... | no ¬lt = ⊥-elim (¬lt (FP.toℕ<n n))

  Hk : ∀ B → Matrix B B
  Hk B e e′ = Λ (pow X (toℕ e ℕ.+ toℕ e′))

  Jm : ∀ B → Matrix (s ℕ.* r) B
  Jm B ρ e = jet (proj₁ (remQuot {s} r ρ)) (toℕ (proj₂ (remQuot {s} r ρ))) (pow X (toℕ e))

  Mm : Matrix (s ℕ.* r) (s ℕ.* r)
  Mm ρ ρ′ = I (proj₁ (remQuot {s} r ρ)) (proj₁ (remQuot {s} r ρ′)) * lam (proj₁ (remQuot {s} r ρ)) (toℕ (proj₂ (remQuot {s} r ρ)) ℕ.+ toℕ (proj₂ (remQuot {s} r ρ′)))

  Λ-cong : ∀ {P Q} → P ≈ₚ Q → Λ P ≈ Λ Q
  Λ-cong eq = sum-cong-≋ {s} (λ a → sum-cong-≋ {r} (λ n → *-cong refl (at (compose-cong (plus (node a)) eq) (toℕ n))))

  -- Block a of the pairing:  Λ_a(f g) = Σ_{i,j<r} λ̄(i+j) jet_i f jet_j g.
  block : ∀ a (f g : Poly) →
    sum {r} (λ n → λ′ a n * jet a (toℕ n) (f *ₚ g)) ≈ sumN r (λ i → sumN r (λ j → lam a (i ℕ.+ j) * (jet a i f * jet a j g)))
  block a f g = trans (sum-cong-≋ {r} (λ n → *-cong (sym (lam-toℕ a n)) (leibniz a (toℕ n) f g)))
    (trans (sym (sumN-fin r (λ n → lam a n * sumN (ℕ.suc n) (λ i → jet a i f * jet a (n ∸ i) g))))
      (anti-diagonal r (lam a) (λ i j → jet a i f * jet a j g) (lam-vanish a)))

  -- Right-hand block:  Σ_n jet_n f · Σ_{n′} λ̄(n+n′) jet_{n′} g.
  block′ : ∀ a (f g : Poly) →
    sumN r (λ i → sumN r (λ j → lam a (i ℕ.+ j) * (jet a i f * jet a j g)))
      ≈ sum {r} (λ n → jet a (toℕ n) f * sum {r} (λ n′ → lam a (toℕ n ℕ.+ toℕ n′) * jet a (toℕ n′) g))
  block′ a f g = trans (sumN-cong r (λ i _ → trans (sumN-cong r (λ j _ → sym (RS.solve 3 (λ x l y → x RS.:* (l RS.:* y) RS.:= l RS.:* (x RS.:* y)) refl (jet a i f) (lam a (i ℕ.+ j)) (jet a j g))))
      (sym (sumN-scale r (jet a i f) (λ j → lam a (i ℕ.+ j) * jet a j g)))))
    (trans (sumN-fin r (λ i → jet a i f * sumN r (λ j → lam a (i ℕ.+ j) * jet a j g)))
      (sum-cong-≋ {r} (λ n → *-cong refl (sumN-fin r (λ j → lam a (toℕ n ℕ.+ j) * jet a j g)))))

  Jc : ∀ B a n e → Jm B (combine a n) e ≡.≡ jet a (toℕ n) (pow X (toℕ e))
  Jc B a n e = ≡.cong₂ (λ x y → jet x (toℕ y) (pow X (toℕ e))) (≡.cong proj₁ (FP.remQuot-combine {s} {r} a n)) (≡.cong proj₂ (FP.remQuot-combine {s} {r} a n))

  Mc : ∀ a n a′ n′ → Mm (combine a n) (combine a′ n′) ≡.≡ I a a′ * lam a (toℕ n ℕ.+ toℕ n′)
  Mc a n a′ n′ = ≡.cong₂ (λ x y → I (proj₁ x) (proj₁ y) * lam (proj₁ x) (toℕ (proj₂ x) ℕ.+ toℕ (proj₂ y)))
    (FP.remQuot-combine {s} {r} a n) (FP.remQuot-combine {s} {r} a′ n′)

  -- Inner sum over (a′, n′): the node delta collapses it to node a.
  inner : ∀ B a n e′ → sum {s ℕ.* r} (λ ρ′ → Mm (combine a n) ρ′ * Jm B ρ′ e′)
    ≈ sum {r} (λ n′ → lam a (toℕ n ℕ.+ toℕ n′) * jet a (toℕ n′) (pow X (toℕ e′)))
  inner B a n e′ = trans (sum-combine s {r} (λ ρ′ → Mm (combine a n) ρ′ * Jm B ρ′ e′))
    (trans (sum-cong-≋ {s} (λ a′ → trans (sum-cong-≋ {r} (λ n′ → trans (*-cong (CommutativeRing.reflexive R (Mc a n a′ n′)) (CommutativeRing.reflexive R (Jc B a′ n′ e′)))
          (CommutativeRing.*-assoc R _ _ _)))
        (sym (*-distribˡ-sum {r} (I a a′) (λ n′ → lam a (toℕ n ℕ.+ toℕ n′) * jet a′ (toℕ n′) (pow X (toℕ e′)))))))
      (delta-left a (λ a′ → sum {r} (λ n′ → lam a (toℕ n ℕ.+ toℕ n′) * jet a′ (toℕ n′) (pow X (toℕ e′))))))

  pairing-factor : ∀ B → Factor (Jm B) Mm (Hk B)
  pairing-factor B e e′ = trans (Λ-cong (≈-sym (pow-+ (toℕ e) (toℕ e′))))
    (trans (sum-cong-≋ {s} (λ a → trans (block a (pow X (toℕ e)) (pow X (toℕ e′))) (block′ a (pow X (toℕ e)) (pow X (toℕ e′)))))
      (sym (trans (sum-combine s {r} _) (sum-cong-≋ {s} (λ a → sum-cong-≋ {r} (λ n →
        trans (*-cong (CommutativeRing.reflexive R (Jc B a n e)) refl) (*-cong refl (inner B a n e′))))))))

  -- Top-coefficient functional kills low monomials: Λ X^t = 0 for t < D − 1.
  Λ-low : MO.Top s r node λ′ → ∀ t → t < s ℕ.* r ∸ 1 → Λ (pow X t) ≈ 0#
  Λ-low top t lt = trans (sym (top (pow X t) (λ i D≤i → trans (coeff-pow-X t i) (kron-off t i (NP.<-≤-trans (NP.<-≤-trans lt (NP.m∸n≤m (s ℕ.* r) 1)) D≤i)))))
    (trans (coeff-pow-X t (s ℕ.* r ∸ 1)) (kron-neq t (s ℕ.* r ∸ 1) (NP.<⇒≢ lt)))

  Hk-vanishing : MO.Top s r node λ′ → ∀ B → Vanishing (Hk B) toℕ (s ℕ.* r ∸ 1)
  Hk-vanishing top B e e′ lt = Λ-low top (toℕ e ℕ.+ toℕ e′) lt

  -- Theorem 5.6 (orthogonality half), n variables, equal grids in every variable: polynomials f, g in n variables with
  -- coefficient arrays V, U (index = digits of the exponent vector, each < B), total degree of f below k and of g at most
  -- n(D−1) − k, where D = s·r.  Then  Σ_ρ,ρ′ jet_ρ(f) · M^{⊗n}(ρ, ρ′) · jet_ρ′(g) = 0.
  box-orthogonality : MO.Top s r node λ′ → ∀ B n k (V U : Matrix (B ℕ.^ n) 1) → k ℕ.≤ n ℕ.* (s ℕ.* r ∸ 1) →
    (∀ e → k ℕ.≤ powerLevel toℕ n e → V e Data.Fin.Base.zero ≈ 0#) →
    (∀ e → n ℕ.* (s ℕ.* r ∸ 1) ∸ k < powerLevel toℕ n e → U e Data.Fin.Base.zero ≈ 0#) →
    form (power n Mm) (power n (Jm B) · V) (power n (Jm B) · U) ≈ 0#
  box-orthogonality top B n k V U k≤ vs us = trans (sym (form-factor (power n (Jm B)) (power n Mm) (power n (Hk B)) (power-factor n (pairing-factor B)) V U))
    (form-vanishing (power n (Hk B)) (powerLevel toℕ n) (n ℕ.* (s ℕ.* r ∸ 1)) k k≤ (power-vanishing (Hk-vanishing top B) n) V U vs us)
