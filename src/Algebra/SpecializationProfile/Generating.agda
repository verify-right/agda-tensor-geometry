{-# OPTIONS --safe --without-K #-}
-- Generating sums of the t-orders of a polynomial matrix (RP-3c).
--
-- For a Smith form r of M put P_r(x) = Σ_{j < R r} x^{σ r j} in any commutative semiring, the generating sum of the orders
-- of the invariant factors (for the semiring ℕ[X] and x = X: the generating polynomial). Then
--   `direct-sum-gen`: P_{A ⊕ B} = P_A + P_B;
--   `kron-gen`:       P_{A ⊗ B} = P_A · P_B.
-- Both follow from the descriptions of the orders in `Algebra.SpecializationProfile.DirectSum` and `.Kronecker`: the
-- orders of r are a rearrangement of the concatenation, respectively the pairwise sums, and a generating sum does not
-- depend on the order of its terms (`Algebra.GeneratingSum.gen-sorted`).
-- In particular the rank is additive resp. multiplicative (x = 1) and the total order Σ σ is additive resp.
-- Σσ(A⊗B) = R_B Σσ(A) + R_A Σσ(B) (derivative at x = 1).
open import Algebra.Bundles using (CommutativeSemiring)
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Relation.Binary.Definitions using (DecidableEquality)
module Algebra.SpecializationProfile.Generating {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (_≟_ : DecidableEquality A)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (1≢0 : 𝟙 ≢ 𝟘)
  {c ℓ} (S : CommutativeSemiring c ℓ) (x : CommutativeSemiring.Carrier S)
  where

open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Polynomial.Base isField using (polyRing)
open import Algebra.SpecializationProfile isField _≟_ inverse 1≢0
open import Algebra.SpecializationProfile.Monomial isField _≟_ inverse 1≢0 using (Profile)
open import Algebra.SpecializationProfile.DirectSum isField _≟_ inverse 1≢0 using (direct-sum-profile; merged; ordA; ordB)
open import Algebra.SpecializationProfile.Kronecker isField _≟_ inverse 1≢0 using (kron-profile; pair-sums)
open import Algebra.GeneratingSum S using (_^_; gen; gen-sorted; gen-++; gen-⊗; gen-cong; sumUpTo; sumUpTo-cong; sum-upTo)
open import Algebra.MonomialDirectSum polyRing T using (pair-↑ˡ; pair-↑ʳ)
open import Algebra.MonomialKronecker polyRing T using (index)
open import Algebra.SpecializationProfile.SmithMonomial isField _≟_ inverse 1≢0 using (smith-monomial)
open import Matrix.DirectSum polyRing using (dsum)
open import Matrix.Kronecker (CommutativeRing.commutativeSemiring polyRing) using () renaming (_⊗_ to _⊗ₘ_)
import Algebra.SmithShape polyRing as SS
open SS using (Result)
open import Matrix.Base (CommutativeRing.semiring polyRing) using (Matrix)
open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Fin.Base as Fin using (Fin; toℕ)
import Data.Fin.Properties as FP
open import Data.Product.Base using (proj₁; proj₂)
import Relation.Binary.PropositionalEquality as P
open CommutativeSemiring S using (Carrier; _≈_; _+_; _*_; trans; sym; reflexive; refl; +-cong; *-cong)

-- P_r(x) = Σ_{j<R r} x^{σ r j}.
genOrders : ∀ {m n} {M : Matrix m n} → Result M → Carrier
genOrders r = sumUpTo (R r) (λ j → x ^ ord r j)

profile-gen : ∀ {m n Rk} {M : Matrix m n} {r : Result M} {w : Fin Rk → ℕ} → Profile r Rk w → genOrders r ≈ gen x w
profile-gen {r = r} {w} P = trans (reflexive (P.cong (λ k → sumUpTo k (λ j → x ^ ord r j)) (Profile.rank-eq P)))
  (trans (sumUpTo-cong _ (λ j lt → reflexive (P.cong (x ^_) (Profile.σ-eq P j lt)))) (sym (gen-sorted x w (Profile.S P))))

module _ {m n p q} {A : Matrix m n} {B : Matrix p q} (rA : Result A) (rB : Result B) (r : Result (dsum A B)) where
  private
    F = merged rA rB r
    ordA′ : Fin (R rA) → ℕ
    ordA′ a = ord rA (toℕ a)
    ordB′ : Fin (R rB) → ℕ
    ordB′ b = ord rB (toℕ b)

    left : gen x (λ i → F (Fin._↑ˡ_ i (R rB))) ≈ genOrders rA
    left = trans (gen-cong x {w = λ i → F (Fin._↑ˡ_ i (R rB))} {w′ = ordA′} (pair-↑ˡ ordA′ ordB′)) (sum-upTo (R rA) (λ j → x ^ ord rA j))

    right : gen x (λ j → F (Fin._↑ʳ_ (R rA) j)) ≈ genOrders rB
    right = trans (gen-cong x {w = λ j → F (Fin._↑ʳ_ (R rA) j)} {w′ = ordB′} (pair-↑ʳ ordA′ ordB′)) (sum-upTo (R rB) (λ j → x ^ ord rB j))

  direct-sum-gen : genOrders r ≈ genOrders rA + genOrders rB
  direct-sum-gen = trans (profile-gen (direct-sum-profile rA rB r)) (trans (gen-++ x {R rA} {R rB} F) (+-cong left right))

module _ {m n p q} {A : Matrix m n} {B : Matrix p q} (rA : Result A) (rB : Result B) (r : Result (A ⊗ₘ B)) where
  private
    ordA′ : Fin (R rA) → ℕ
    ordA′ a = ord rA (toℕ a)
    ordB′ : Fin (R rB) → ℕ
    ordB′ b = ord rB (toℕ b)
    MoA = smith-monomial (Result.normal rA)
    MoB = smith-monomial (Result.normal rB)

    pair-sums-combine : ∀ i j → pair-sums rA rB r (Fin.combine i j) ≡ ordA′ i ℕ.+ ordB′ j
    pair-sums-combine i j = P.cong₂ (λ u v → ord rA (toℕ u) ℕ.+ ord rB (toℕ v))
      (P.cong proj₁ (FP.remQuot-combine {R rA} {R rB} i j)) (P.cong proj₂ (FP.remQuot-combine {R rA} {R rB} i j))

    gens : gen x ordA′ * gen x ordB′ ≈ genOrders rA * genOrders rB
    gens = *-cong (sum-upTo (R rA) (λ j → x ^ ord rA j)) (sum-upTo (R rB) (λ j → x ^ ord rB j))

  kron-gen : genOrders r ≈ genOrders rA * genOrders rB
  kron-gen = trans (profile-gen (kron-profile rA rB r)) (trans (gen-⊗ x {R rA} {R rB} ordA′ ordB′ (pair-sums rA rB r) pair-sums-combine) gens)
