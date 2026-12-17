{-# OPTIONS --safe --without-K #-}
-- Arithmetic Tensor Geometry Done Right, Theorem 13.3, after AM–GM.
-- For an r×r minor M = A[i,j] with injective row and column selections,
--   + (b·b) ≤ ‖M₁‖² ⋯ ‖M_r‖²  implies  r^r · b·b ≤ T^r,
-- where T = ∑_{m,c} A(m,c)² sums the squares of all entries of A. Apply it to the
-- Smith index d (`index-amgm`) or to the finite prime product (`prime-amgm`), whose
-- squared bounds by the selected row norms are `SmithHadamard.Comparison.Selected`.
-- Proof: finite AM–GM (`Algebra.AMGM.amgm`) on the r row norms, then the selected row
-- norms are bounded by full row norms and the selected rows by all rows
-- (`Algebra.SelectedSum.selected-sum`).
module Arithmetic.SmithAMGM where

open import Data.Nat.Base as N using (ℕ; zero; suc)
import Data.Nat.Properties as NP
open import Data.Integer.Base using (ℤ; +_; ∣_∣; _≤_; _*_; _+_)
import Data.Integer.Properties as Z
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Vec.Base using (tabulate)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Function.Base using (_∘_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
open import Arithmetic.IntegerRational using (ordered; square-nonneg)
open import Matrix.Hadamard Z.+-*-commutativeRing ordered square-nonneg using (norms; dot)
open import Matrix.Determinant Z.+-*-commutativeRing using (det)
open import Integer.Smith using (Result)
open import Arithmetic.SmithMinor using (module Certificate)
open import Arithmetic.SmithPrimeBudget using (module For)
open import Arithmetic.PrimeBudget using (Primes; budget)
open import Arithmetic.SmithHadamard using (module Comparison)
open import Algebra.AMGM as AM using (amgm)
open import Algebra.SelectedSum using (Injective; sum-nonneg; selected-sum)
open import Algebra.Properties.CommutativeMonoid.Sum Z.+-0-commutativeMonoid using (sum; sum-cong-≗)

private
  square-sum-nonneg : ∀ {k} (x : Fin k → ℤ) → + 0 ≤ dot x x
  square-sum-nonneg x = sum-nonneg (λ l → x l * x l) (λ l → square-nonneg (x l))

  sum-mono : ∀ {n} (f g : Fin n → ℤ) → (∀ a → f a ≤ g a) → sum f ≤ sum g
  sum-mono {zero} f g le = Z.≤-refl
  sum-mono {suc n} f g le = Z.+-mono-≤ (le zero) (sum-mono (f ∘ suc) (g ∘ suc) (le ∘ suc))

  -- ℕ sums and products embed in ℤ.
  sum-+ : ∀ {n} (x : Fin n → ℕ) → + AM.sum x ≡ sum (+_ ∘ x)
  sum-+ {zero} x = refl
  sum-+ {suc n} x = trans (Z.pos-+ (x zero) _) (cong (_+_ (+ x zero)) (sum-+ (x ∘ suc)))

  norms-prod : ∀ {r k} (M : Fin r → Fin k → ℤ) → norms (tabulate M) ≡ + AM.prod (λ a → ∣ dot (M a) (M a) ∣)
  norms-prod {zero} M = refl
  norms-prod {suc r} M = trans (cong₂ _*_ (sym (Z.0≤i⇒+∣i∣≡i (square-sum-nonneg (M zero)))) (norms-prod (M ∘ suc)))
    (sym (Z.pos-* ∣ dot (M zero) (M zero) ∣ _))

module Bound {m n r} (A : Fin m → Fin n → ℤ) (i : Fin r → Fin m) (j : Fin r → Fin n)
  (inj-i : Injective i) (inj-j : Injective j) where

  M : Fin r → Fin r → ℤ
  M a b = A (i a) (j b)

  -- Sum of the squares of all entries of A.
  T : ℕ
  T = ∣ sum (λ k → dot (A k) (A k)) ∣

  private
    N : Fin r → ℕ
    N a = ∣ dot (M a) (M a) ∣

    rows : sum (λ a → dot (M a) (M a)) ≤ sum (λ k → dot (A k) (A k))
    rows = Z.≤-trans
      (sum-mono _ _ (λ a → selected-sum j inj-j (λ c → A (i a) c * A (i a) c) (λ c → square-nonneg (A (i a) c))))
      (selected-sum i inj-i (λ k → dot (A k) (A k)) (λ k → square-sum-nonneg (A k)))

    sum-N : AM.sum N N.≤ T
    sum-N = Z.drop‿+≤+ (subst₂′ (trans (sum-+ N) (sum-cong′ (λ a → Z.0≤i⇒+∣i∣≡i (square-sum-nonneg (M a)))))
      (sym (Z.0≤i⇒+∣i∣≡i (Z.≤-trans (sum-nonneg _ (λ a → square-sum-nonneg (M a))) rows))) rows)
      where
      sum-cong′ : ∀ {f g : Fin r → ℤ} → (∀ a → f a ≡ g a) → sum f ≡ sum g
      sum-cong′ = sum-cong-≗
      subst₂′ : ∀ {x x′ y y′} → x′ ≡ x → y ≡ y′ → x ≤ y → x′ ≤ y′
      subst₂′ refl refl le = le

  amgm-bound : ∀ b → + (b N.* b) ≤ norms (tabulate M) → r N.^ r N.* (b N.* b) N.≤ T N.^ r
  amgm-bound b le = NP.≤-trans (NP.*-monoʳ-≤ (r N.^ r) (Z.drop‿+≤+ (subst (+ (b N.* b) ≤_) (norms-prod M) le)))
    (NP.≤-trans (amgm r N) (NP.^-monoˡ-≤ r sum-N))

module Smith {m n} {A} (s : Result {m} {n} A) where
  open Certificate s using (r; d)
  open For s using (weight)

  module Selected (i : Fin r → Fin m) (j : Fin r → Fin n) (inj-i : Injective i) (inj-j : Injective j) where
    open Bound A i j inj-i inj-j public using (T)
    private
      module B = Bound A i j inj-i inj-j
      module C = Comparison.Selected s i j

    index-amgm : det B.M ≢ + 0 → r N.^ r N.* (d N.* d) N.≤ T N.^ r
    index-amgm ne = B.amgm-bound d (C.index-bound ne)

    prime-amgm : ∀ {qs} → Primes qs → Unique qs → det B.M ≢ + 0 →
      let b = budget weight qs in r N.^ r N.* (b N.* b) N.≤ T N.^ r
    prime-amgm {qs} ps us ne = B.amgm-bound (budget weight qs) (C.prime-bound ps us ne)
