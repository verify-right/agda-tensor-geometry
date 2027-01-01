{-# OPTIONS --safe --without-K #-}
-- Column-scored minor profiles are invariant under left frames prime to p.
--
-- Setting. A is an integer m × n matrix with column scores x, L an integer m × m matrix, p = q + 2 a prime,
-- t ≥ 0 a valuation penalty. The profile D_k(A) is the largest Σ_b x(J b) − t·v_p(det A_{I,J}) over nonzero
-- k-minors (`Arithmetic.LocalMinorGrades.Local`, with the greedy grades G of A and G′ of L·A).
-- Results:
--   `down`: every nonzero k-minor of L·A on columns J has a nonzero k-minor of A on the same J with
--     no larger valuation. No hypothesis on L.
--   `up`: if p ∤ det L, every nonzero k-minor of A on columns J has a nonzero k-minor of L·A on the same J
--     with no larger valuation.
--   `profile-invariant`: if p ∤ det L, D_k(A) = D_k(L·A) for k ≤ r. For unimodular L this holds at every prime.
-- Proof. Let d_J be the gcd of the k-minors on J. `Arithmetic.LeftFrameMinors` gives d_J(A) ∣ d_J(L·A) ∣
-- det(L)^k·d_J(A); v_p(det L) = 0 gives v_p d_J(A) = v_p d_J(L·A), and `PrefixValuationBound.least-minor`
-- realizes v_p d_J by a nonzero minor. Scores of column-only type are then the same on both sides.
-- The result fails for row scores and for right frames (examples/python/scored_frame_regressions.py).
module Arithmetic.LeftFrameInvariance where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _^_) renaming (_≤_ to _≤ₙ_)
import Data.Nat.Properties as N
import Data.Nat.Divisibility as ND
open import Data.Nat.Coprimality as C using (Coprime; coprime-divisor)
open import Data.Nat.Primality using (Prime; prime⇒irreducible)
open import Data.Fin.Base using (Fin; funToFin; finToFun)
open import Data.Fin.Properties using (finToFun-funToFin)
open import Data.Integer.Base using (ℤ; +_; -_; _-_; _*_; ∣_∣; 0ℤ; _≤_)
import Data.Integer.Base as Zb
import Data.Integer.Properties as Z
open import Data.Integer.Divisibility.Signed using (_∣_; ∣ᵤ⇒∣; ∣⇒∣ᵤ; 0∣⇒≡0)
import Data.Integer.Divisibility.Signed as DS
open import Data.Product.Base using (∃; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; _≢_; refl; cong; sym; trans; subst)
open import Algebra.Bundles using (CommutativeRing)
open import Finite.SumZ using (sumZ)
open import Matrix.Base (CommutativeRing.semiring Z.+-*-commutativeRing) using (Matrix; _·_)
open import Matrix.Determinant Z.+-*-commutativeRing using (det; det-cong)
open import Arithmetic.TorsionDeterminantalDivisor using (family-gcd; family-gcd-divides; family-gcd-greatest)
open import Arithmetic.PrimeBudget using (base)
open import Arithmetic.PrimeLogLedger using (ord)
open import Arithmetic.PrefixValuationBound using (least-minor; wsum)
open import Arithmetic.GreedyGrades using (Grades)
open import Arithmetic.LocalMinorGrades using (module Local; module Place)
open import Arithmetic.LeftFrameMinors using (transfer; back)

private
  variable m n k : ℕ

  -- The gcd of the k-minors on the columns J.
  cgcd : Matrix m n → (Fin k → Fin n) → ℤ
  cgcd {m} {k = k} A J = + family-gcd {m ℕ.^ k} (λ i → ∣ det (λ a b → A (finToFun i a) (J b)) ∣)

  cgcd-divides : (A : Matrix m n) (J : Fin k → Fin n) (R : Fin k → Fin m) →
    cgcd A J ∣ det (λ a b → A (R a) (J b))
  cgcd-divides A J R = ∣ᵤ⇒∣ (subst (ND._∣_ _) (cong ∣_∣ (det-cong (λ a b → cong (λ c → A c (J b)) (finToFun-funToFin R a))))
    (family-gcd-divides _ (funToFin R)))

  cgcd-greatest : (A : Matrix m n) (J : Fin k → Fin n) (h : ℤ) →
    (∀ (R : Fin k → Fin m) → h ∣ det (λ a b → A (R a) (J b))) → h ∣ cgcd A J
  cgcd-greatest A J h hs = ∣ᵤ⇒∣ (family-gcd-greatest _ (λ i → ∣⇒∣ᵤ (hs (finToFun i))))

module _ (q : ℕ) (p-prime : Prime (base q)) where
  private
    open Place q

    -- p ∤ c gives p^w ∣ c^k·y ⇒ p^w ∣ y.
    coprime : ∀ c → ¬ (+ base q ∣ c) → Coprime ∣ c ∣ (base q)
    coprime c nd (d∣c , d∣p) with prime⇒irreducible p-prime d∣p
    ... | inj₁ e = e
    ... | inj₂ refl = ⊥-elim (nd (∣ᵤ⇒∣ d∣c))

    pow-coprime : ∀ c → Coprime ∣ c ∣ (base q) → ∀ k → Coprime ∣ c Zb.^ k ∣ (base q)
    pow-coprime c cp zero = C.1-coprimeTo _
    pow-coprime c cp (suc k) = subst (λ z → Coprime z (base q)) (sym (Z.∣i*j∣≡∣i∣*∣j∣ c (c Zb.^ k)))
      (Arithmetic.PrimePowerDivisibility.coprime-* cp (pow-coprime c cp k))
      where import Arithmetic.PrimePowerDivisibility

    cancel : ∀ c k y w → ¬ (+ base q ∣ c) → pw w ∣ c Zb.^ k * y → pw w ∣ y
    cancel c k y w nd h = ∣ᵤ⇒∣ (coprime-divisor cop (subst (ND._∣_ _) (Z.∣i*j∣≡∣i∣*∣j∣ (c Zb.^ k) y) (∣⇒∣ᵤ h)))
      where
      cop : Coprime (base q ^ w) ∣ c Zb.^ k ∣
      cop = Arithmetic.PrimePowerDivisibility.coprime-^ w (C.sym (pow-coprime c (coprime c nd) k))
        where import Arithmetic.PrimePowerDivisibility

  -- If every nonzero minor of C is matched on the same columns by a nonzero minor of B of no larger
  -- valuation, the profile of C is at most that of B.
  compare : ∀ {m n r} (B C : Matrix m n) (x : Fin n → ℤ) (GB : Grades B x r) (GC : Grades C x r) (t : ℕ) →
    (∀ {k} (J : Fin k → Fin n) (R : Fin k → Fin m) → det (λ a b → C (R a) (J b)) ≢ 0ℤ →
      ∃ λ (R′ : Fin k → Fin m) → det (λ a b → B (R′ a) (J b)) ≢ 0ℤ ×
        ord q (det (λ a b → B (R′ a) (J b))) ≤ₙ ord q (det (λ a b → C (R a) (J b)))) →
    ∀ k → k ≤ₙ r → sumZ k (Local.grade C x GC q t) ≤ sumZ k (Local.grade B x GB q t)
  compare {m} {n} B C x GB GC t match k le = go (Local.attained C x GC q t k le)
    where
    sub : ∀ {s a b} → a ≤ₙ b → s - + (t ℕ.* b) ≤ s - + (t ℕ.* a)
    sub {s} le′ = Z.+-monoʳ-≤ s (Z.neg-mono-≤ (Zb.+≤+ (N.*-monoʳ-≤ t le′)))
    go : (∃ λ (R : Fin k → Fin m) → ∃ λ (J : Fin k → Fin n) → det (λ a b → C (R a) (J b)) ≢ 0ℤ ×
           wsum (λ b → x (J b)) - + (t ℕ.* ord q (det (λ a b → C (R a) (J b)))) ≡ sumZ k (Local.grade C x GC q t)) →
         sumZ k (Local.grade C x GC q t) ≤ sumZ k (Local.grade B x GB q t)
    go (R , J , ne , e) = step (match J R ne)
      where
      step : (∃ λ (R′ : Fin k → Fin m) → det (λ a b → B (R′ a) (J b)) ≢ 0ℤ ×
               ord q (det (λ a b → B (R′ a) (J b))) ≤ₙ ord q (det (λ a b → C (R a) (J b)))) →
             sumZ k (Local.grade C x GC q t) ≤ sumZ k (Local.grade B x GB q t)
      step (R′ , nz , vle) = Z.≤-trans (Z.≤-reflexive (sym e))
        (Z.≤-trans (sub {wsum (λ b → x (J b))} vle) (Local.dominates B x GB q t k le R′ J nz))

  module _ (L : Matrix m m) (A : Matrix m n) where
    private
      LA = L · A
      mnr : Matrix m n → (Fin k → Fin m) → (Fin k → Fin n) → ℤ
      mnr B R J = det (λ a b → B (R a) (J b))

    private
      realize : (B : Matrix m n) (J : Fin k → Fin n) → cgcd B J ≢ 0ℤ →
        ∃ λ (R′ : Fin k → Fin m) → mnr B R′ J ≢ 0ℤ × ord q (mnr B R′ J) ≤ₙ ord q (cgcd B J)
      realize B J dne = least-minor pw (ord q) mono divides maximal B J (cgcd B J) dne (cgcd-divides B J) (cgcd-greatest B J)

      pow-zero : ∀ c k → c Zb.^ k ≡ 0ℤ → c ≡ 0ℤ
      pow-zero c zero ()
      pow-zero c (suc k) e with Z.i*j≡0⇒i≡0∨j≡0 c e
      ... | inj₁ e₁ = e₁
      ... | inj₂ e₂ = pow-zero c k e₂

      nonzero-det : ¬ (+ base q ∣ det L) → det L ≢ 0ℤ
      nonzero-det nd z = nd (subst (λ c → + base q ∣ c) (sym z) (DS.divides 0ℤ refl))

    down : (J : Fin k → Fin n) (R : Fin k → Fin m) → mnr LA R J ≢ 0ℤ →
      ∃ λ (R′ : Fin k → Fin m) → mnr A R′ J ≢ 0ℤ × ord q (mnr A R′ J) ≤ₙ ord q (mnr LA R J)
    down J R ne = R′ , proj₁ (proj₂ got) , N.≤-trans (proj₂ (proj₂ got))
      (maximal ne (DS.∣-trans (divides (cgcd A J)) (transfer L A J (cgcd A J) (cgcd-divides A J) R)))
      where
      dne : cgcd A J ≢ 0ℤ
      dne z = ne (0∣⇒≡0 (transfer L A J 0ℤ (λ R″ → subst (λ d → d ∣ mnr A R″ J) z (cgcd-divides A J R″)) R))
      got = realize A J dne
      R′ = proj₁ got

    up : ¬ (+ base q ∣ det L) → (J : Fin k → Fin n) (R : Fin k → Fin m) → mnr A R J ≢ 0ℤ →
      ∃ λ (R′ : Fin k → Fin m) → mnr LA R′ J ≢ 0ℤ × ord q (mnr LA R′ J) ≤ₙ ord q (mnr A R J)
    up {k = k} nd J R ne = R′ , proj₁ (proj₂ got) , N.≤-trans (proj₂ (proj₂ got))
      (maximal ne (cancel (det L) k (mnr A R J) (ord q (cgcd LA J)) nd
        (DS.∣-trans (divides (cgcd LA J)) (back L A J (cgcd LA J) (cgcd-divides LA J) R))))
      where
      cancel-zero : det L Zb.^ k * mnr A R J ≡ 0ℤ → mnr A R J ≡ 0ℤ
      cancel-zero e with Z.i*j≡0⇒i≡0∨j≡0 (det L Zb.^ k) e
      ... | inj₂ e′ = e′
      ... | inj₁ e′ = ⊥-elim (nonzero-det nd (pow-zero (det L) k e′))
      dne : cgcd LA J ≢ 0ℤ
      dne z = ne (cancel-zero (0∣⇒≡0 (back L A J 0ℤ (λ R″ → subst (λ d → d ∣ mnr LA R″ J) z (cgcd-divides LA J R″)) R)))
      got = realize LA J dne
      R′ = proj₁ got

    module _ {r : ℕ} (x : Fin n → ℤ) (G : Grades A x r) (G′ : Grades LA x r) (t : ℕ) where
      profile-≥ : ∀ k → k ≤ₙ r → sumZ k (Local.grade LA x G′ q t) ≤ sumZ k (Local.grade A x G q t)
      profile-≥ = compare A LA x G G′ t down

      profile-≤ : ¬ (+ base q ∣ det L) → ∀ k → k ≤ₙ r → sumZ k (Local.grade A x G q t) ≤ sumZ k (Local.grade LA x G′ q t)
      profile-≤ nd = compare LA A x G′ G t (up nd)

      profile-invariant : ¬ (+ base q ∣ det L) → ∀ k → k ≤ₙ r →
        sumZ k (Local.grade A x G q t) ≡ sumZ k (Local.grade LA x G′ q t)
      profile-invariant nd k le = Z.≤-antisym (profile-≤ nd k le) (profile-≥ k le)
