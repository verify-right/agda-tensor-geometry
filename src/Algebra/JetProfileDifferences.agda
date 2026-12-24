{-# OPTIONS --safe --without-K #-}
-- Second differences of the jet-rank profile and the Kronecker fibre law.
--
-- Write J_r(L) = jetDim r L = Σ_j (L ∸ σ_j) for the jet rank profile of a Smith form r with orders σ_j
-- (`Algebra.JetProfile.jetDim-ordSum`). Then, with mult_k(r) = #{j : σ_j = k},
--   * `jet-second-difference`:  J(L+2) + J(L) = 2·J(L+1) + mult_{L+1}(r);
--   * `jet-convex`:             2·J(L+1) ≤ J(L+2) + J(L);
--   * `jet-mono`:               J(L) ≤ J(L') for L ≤ L'.
-- So the orders are recovered from the profile: mult_{L+1} is its second difference.
-- For a Kronecker product A ⊗ B (orders σᴬ_i + σᴮ_j):
--   * `jet-kron-fibre`:         J_{A⊗B}(L) = Σ_i J_B(L ∸ σᴬ_i), because L ∸ (a + b) = (L ∸ a) ∸ b;
--   * `jet-kron-≤`:             J_{A⊗B}(L) ≤ R_A · J_B(L).
-- The second is the restriction bound: each fibre of A ⊗ B over an order of A is a restriction of B's profile.
-- Reference: S. Lang, Algebra, rev. 3rd ed., Ch. III §7 (elementary divisors of tensor products).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Relation.Binary.Definitions using (DecidableEquality)
module Algebra.JetProfileDifferences {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (_≟_ : DecidableEquality A)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (1≢0 : 𝟙 ≢ 𝟘)
  where

open import Algebra.JetProfile isField _≟_ inverse 1≢0
open import Algebra.JetImage isField _≟_ inverse 1≢0 using (jetDim)
open import Algebra.SpecializationProfile isField _≟_ inverse 1≢0 using (R; ord)
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Polynomial.Base isField using (polyRing)
open import Algebra.SmithShape polyRing using (Result)
open import Matrix.Base (CommutativeRing.semiring polyRing) using (Matrix)
open import Matrix.Kronecker (CommutativeRing.commutativeSemiring polyRing) using () renaming (_⊗_ to _⊗ₘ_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _*_; _∸_; _≤_; _<_; z≤n; s≤s)
import Data.Nat.Properties as ℕP
open import Algebra.GeneratingSum (ℕP.+-*-commutativeSemiring) using (sumUpTo; sumUpTo-cong)
open import Data.Nat.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:+_; _:*_; _:=_)
open import Relation.Nullary using (yes; no; Dec)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.Definitions using (Tri; tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality as P using (_≡_; _≢_; refl; cong; trans; sym; subst; subst₂)

------------------------------------------------------------------------
-- Indicator of v = k, and the second difference

eqAt : ℕ → ℕ → ℕ
eqAt k v = decide (v ℕP.≟ k)
  where decide : ∀ {P : Set} → Dec P → ℕ
        decide (yes _) = 1
        decide (no _) = 0

private
  pos⇒1∸ : ∀ k → 0 ℕ.< k → 1 ∸ k ≡ 0
  pos⇒1∸ (suc k) _ = ℕP.0∸n≡0 k

  suc∸ : ∀ L → suc L ∸ L ≡ 1
  suc∸ zero = refl
  suc∸ (suc L) = suc∸ L

  eq-no : ∀ {k v} → v ≢ k → eqAt k v ≡ 0
  eq-no {k} {v} ne with v ℕP.≟ k
  ... | yes e = ⊥-elim (ne e)
  ... | no _ = refl

  eqAt-self : ∀ L → eqAt (suc L) (suc L) ≡ 1
  eqAt-self L with suc L ℕP.≟ suc L
  ... | yes _ = refl
  ... | no ne = ⊥-elim (ne refl)

  below-cmp : ∀ L v → Tri (v ℕ.< suc L) (v ≡ suc L) (suc L ℕ.< v) → below (suc L) v ≡ below L v + eqAt (suc L) v
  below-cmp L v (tri< lt _ _) = trans
    (cong (1 ∸_) (ℕP.m≤n⇒m∸n≡0 (ℕP.m≤n⇒m≤1+n (ℕP.≤-pred lt))))
    (trans (cong (1 ∸_) (sym (ℕP.m≤n⇒m∸n≡0 (ℕP.≤-pred lt))))
      (sym (trans (cong (below L v +_) (eq-no (ℕP.<⇒≢ lt))) (ℕP.+-identityʳ _))))
  below-cmp L .(suc L) (tri≈ _ refl _) = trans (cong (1 ∸_) (ℕP.n∸n≡0 L))
    (sym (trans (cong (λ x → (1 ∸ x) + eqAt (suc L) (suc L)) (suc∸ L)) (cong ((1 ∸ 1) +_) (eqAt-self L))))
  below-cmp L v (tri> _ _ gt) = trans
    (pos⇒1∸ (v ∸ suc L) (ℕP.m<n⇒0<n∸m gt))
    (sym (cong₂′ (pos⇒1∸ (v ∸ L) (ℕP.m<n⇒0<n∸m (ℕP.<⇒≤ gt))) (eq-no (λ e → ℕP.<⇒≢ gt (sym e)))))
    where cong₂′ = P.cong₂ _+_

below-suc : ∀ L v → below (suc L) v ≡ below L v + eqAt (suc L) v
below-suc L v = below-cmp L v (ℕP.<-cmp v (suc L))

------------------------------------------------------------------------
-- Differences of the jet profile

sumUpTo-mono : ∀ k {f g : ℕ → ℕ} → (∀ j → f j ≤ g j) → sumUpTo k f ≤ sumUpTo k g
sumUpTo-mono zero h = z≤n
sumUpTo-mono (suc k) h = ℕP.+-mono-≤ (h 0) (sumUpTo-mono k (λ j → h (suc j)))

sumUpTo-bound : ∀ k {f : ℕ → ℕ} {c} → (∀ j → f j ≤ c) → sumUpTo k f ≤ k * c
sumUpTo-bound zero h = z≤n
sumUpTo-bound (suc k) h = ℕP.+-mono-≤ (h 0) (sumUpTo-bound k (λ j → h (suc j)))

module _ {m n} {M : Matrix m n} (r : Result M) where
  private J = λ L → jetDim (Result.normal r) L

  ordSum-cong : ∀ {f g} → (∀ v → f v ≡ g v) → ordSum f r ≡ ordSum g r
  ordSum-cong h = sumUpTo-cong (R r) (λ j _ → h (ord r j))

  ordSum-mono : ∀ {f g} → (∀ v → f v ≤ g v) → ordSum f r ≤ ordSum g r
  ordSum-mono h = sumUpTo-mono (R r) (λ j → h (ord r j))

  ordSum-+ : ∀ f g → ordSum (λ v → f v + g v) r ≡ ordSum f r + ordSum g r
  ordSum-+ f g = sumUpTo-+ (R r) (λ j → f (ord r j)) (λ j → g (ord r j))

  jet-mono : ∀ {L L′} → L ≤ L′ → J L ≤ J L′
  jet-mono le = subst₂ _≤_ (sym (jetDim-ordSum r _)) (sym (jetDim-ordSum r _))
    (ordSum-mono (λ v → ℕP.∸-monoˡ-≤ v le))

  private
    arith : ∀ a b e J1 → J1 ≡ a + b → (J1 + (b + e)) + a ≡ (J1 + J1) + e
    arith a b e .(a + b) refl =
      solve 3 (λ a b e → ((a :+ b) :+ (b :+ e)) :+ a := ((a :+ b) :+ (a :+ b)) :+ e) refl a b e

  -- J(L+2) + J(L) = 2 J(L+1) + #{j : σ_j = L+1}.
  jet-second-difference : ∀ L → J (suc (suc L)) + J L ≡ (J (suc L) + J (suc L)) + ordSum (eqAt (suc L)) r
  jet-second-difference L = trans (cong (_+ J L) (jet-step r (suc L)))
    (trans (cong (λ x → (J (suc L) + x) + J L) (trans (ordSum-cong (below-suc L)) (ordSum-+ (below L) (eqAt (suc L)))))
      (arith (J L) (ordSum (below L) r) (ordSum (eqAt (suc L)) r) (J (suc L)) (jet-step r L)))

  jet-convex : ∀ L → J (suc L) + J (suc L) ≤ J (suc (suc L)) + J L
  jet-convex L = subst (J (suc L) + J (suc L) ≤_) (sym (jet-second-difference L)) (ℕP.m≤m+n _ _)

------------------------------------------------------------------------
-- Kronecker fibre law

module _ {m n p q} {M : Matrix m n} {N : Matrix p q} (rA : Result M) (rB : Result N) (r : Result (M ⊗ₘ N)) (L : ℕ) where

  jet-kron-fibre : jetDim (Result.normal r) L ≡ sumUpTo (R rA) (λ i → jetDim (Result.normal rB) (L ∸ ord rA i))
  jet-kron-fibre = trans (jet-kron rA rB r L) (sumUpTo-cong (R rA) (λ i _ →
    trans (sumUpTo-cong (R rB) (λ j _ → sym (ℕP.∸-+-assoc L (ord rA i) (ord rB j))))
      (sym (jetDim-ordSum rB (L ∸ ord rA i)))))

  jet-kron-≤ : jetDim (Result.normal r) L ≤ R rA * jetDim (Result.normal rB) L
  jet-kron-≤ = subst (_≤ _) (sym jet-kron-fibre)
    (sumUpTo-bound (R rA) (λ i → jet-mono rB (ℕP.m∸n≤m L (ord rA i))))
