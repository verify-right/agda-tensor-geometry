{-# OPTIONS --safe --without-K #-}
-- Weighted kernel extraction over ℤ.
--
-- M is an m × n integer matrix with column weights σ and row weights τ, and triangular support
--     M c a ≠ 0  ⇒  τ c ≤ σ a.
-- At a cutoff t with fewer rows than columns of weight ≤ t, restrict M to the rows {τ c ≤ t} and columns
-- {σ a ≤ t}, take a primitive kernel vector of the restricted matrix (`Arithmetic.PrimitiveKernel`) and extend
-- by zero. Every row c with τ c > t has M c a = 0 on the selected columns (a selected a has σ a ≤ t < τ c),
-- so the extended vector is a kernel vector of M, with no common divisor other than ±1.
-- Combined with `Arithmetic.WeightedCutoff.Weighted.cutoff` a scalar inequality Σ_c ω(τ c) < Σ_a ω(σ a)
-- produces the cutoff, the selected coordinates and the vector (`weighted-kernel`).
-- Source: `exists_nonzero_kernel_of_weighted_lt` (RationalAbc/Weights/Kernel.lean, alpoge-lean-deobfuscated,
-- blob 980cd246e612402480a9e1779434d60085be9aec), finite and constructive; the weighted inequality is a
-- sufficient condition, not a characterization of nonzero kernels.
module Arithmetic.WeightedKernel where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; _<_; _≤ᵇ_)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin) renaming (zero to fz; suc to fs)
open import Data.Fin.Properties using (_≟_)
open import Data.Bool.Base using (Bool; true; false; T)
open import Data.Unit.Base using (tt)
open import Data.Integer.Base as ℤ using (ℤ; +_)
import Data.Integer.Properties as ZP
open import Data.Integer.Divisibility.Signed using (_∣_)
open import Data.Product.Base using (∃; _×_; _,_; proj₁; proj₂; Σ)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (yes; no; does)
open import Relation.Binary.PropositionalEquality as E using (_≡_; _≢_; refl; sym; trans; cong)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring ZP.+-*-commutativeRing)
open import Finite.Enum
import Finite.Partition as FP
open import Arithmetic.PrimitiveKernel using (Primitive; primitive-kernel)
open import Arithmetic.DiagonalNecessity using (sum-single)
open import Arithmetic.DeterminantBudget using (sumN; enum-count)
open import Arithmetic.WeightedCutoff using (count; at; module Weighted)

-- c if x = y, else 0.
when≡ : ∀ {n} → Fin n → Fin n → ℤ → ℤ
when≡ x y c with x ≟ y
... | yes _ = c
... | no _ = + 0

when-same : ∀ {n} (x : Fin n) c → when≡ x x c ≡ c
when-same x c with x ≟ x
... | yes _ = refl
... | no ¬e = ⊥-elim (¬e refl)

when-diff : ∀ {n} (x y : Fin n) c → x ≢ y → when≡ x y c ≡ + 0
when-diff x y c ne with x ≟ y
... | yes e = ⊥-elim (ne e)
... | no _ = refl

record Kernel {m n} (M : Matrix m n) (σ : Fin n → ℕ) (τ : Fin m → ℕ) (t : ℕ) : Set where
  field
    vector : Fin n → ℤ
    kernel : ∀ c → sum (λ a → M c a ℤ.* vector a) ≡ + 0
    no-common-divisor : ∀ d → (∀ a → d ∣ vector a) → d ∣ + 1
    supported : ∀ a → vector a ≢ + 0 → σ a ≤ t

module _ {m n} (M : Matrix m n) (σ : Fin n → ℕ) (τ : Fin m → ℕ)
         (support : ∀ c a → M c a ≢ + 0 → τ c ≤ σ a) (t : ℕ) where
  private
    SA : Fin n → Bool
    SA a = σ a ≤ᵇ t
    SR : Fin m → Bool
    SR c = τ c ≤ᵇ t
    EA = enum SA
    ER = enum SR

  -- fewer selected rows than columns
  selected : count τ t < count σ t → Enumeration.n ER < Enumeration.n EA
  selected lt = E.subst₂ _<_ (enum-count SR) (enum-count SA) lt

  extract : count τ t < count σ t → Kernel M σ τ t
  extract lt = record { vector = X ; kernel = ker ; no-common-divisor = prim ; supported = supp }
    where
    open Enumeration EA renaming (n to s; elt to eA; in-S to inA; inj to injA; index to indexA)
    open Enumeration ER renaming (n to r; elt to eR; in-S to inR; index to indexR)
    B : Matrix r s
    B u v = M (eR u) (eA v)
    P = primitive-kernel B (selected lt)
    x = Primitive.vector P

    X : Fin n → ℤ
    X a = sum (λ v → when≡ (eA v) a (x v))

    X-at : ∀ v → X (eA v) ≡ x v
    X-at v = trans (sum-single v (λ w → when≡ (eA w) (eA v) (x w)) (λ w ne → when-diff (eA w) (eA v) (x w) (λ e → ne (injA e))))
                   (when-same (eA v) (x v))

    X-out : ∀ a → SA a ≡ false → X a ≡ + 0
    X-out a h = trans (sum-cong-≋ {s} (λ v → when-diff (eA v) a (x v) (λ e → miss (E.subst (λ z → SA z ≡ true) e (inA v))))) (sum-zero s)
      where miss : SA a ≡ true → Data.Empty.⊥
            miss h′ = case-false (trans (sym h) h′)
              where case-false : ∀ {A : Set} → false ≡ true → A
                    case-false ()

    supp : ∀ a → X a ≢ + 0 → σ a ≤ t
    supp a ne with SA a in eq
    ... | true = NP.≤ᵇ⇒≤ (σ a) t (E.subst T (sym eq) tt)
    ... | false = ⊥-elim (ne (X-out a eq))

    -- Σ_a M c a X a = Σ_v M c (eA v) x v
    reduce : ∀ c → sum (λ a → M c a ℤ.* X a) ≡ sum (λ v → M c (eA v) ℤ.* x v)
    reduce c = trans (sum-cong-≋ {n} (λ a → *-distribˡ-sum {s} (M c a) (λ v → when≡ (eA v) a (x v))))
                 (trans (∑-comm {n} {s} (λ a v → M c a ℤ.* when≡ (eA v) a (x v)))
                   (sum-cong-≋ {s} (λ v →
                     trans (sum-single (eA v) (λ a → M c a ℤ.* when≡ (eA v) a (x v)) (λ a ne → trans (cong (λ z → M c a ℤ.* z) (when-diff (eA v) a (x v) (λ e → ne (sym e)))) (ZP.*-zeroʳ (M c a))))
                           (cong (λ z → M c (eA v) ℤ.* z) (when-same (eA v) (x v))))))

    ker : ∀ c → sum (λ a → M c a ℤ.* X a) ≡ + 0
    ker c = trans (reduce c) (row c (SR c) refl)
      where
      row : ∀ c b → SR c ≡ b → sum (λ v → M c (eA v) ℤ.* x v) ≡ + 0
      row c true h with indexR c h
      ... | w , e = E.subst (λ z → sum (λ v → M z (eA v) ℤ.* x v) ≡ + 0) e (Primitive.kernel P w)
      row c false h = trans (sum-cong-≋ {s} (λ v → trans (cong (λ z → z ℤ.* x v) (zero-entry v)) (ZP.*-zeroˡ (x v)))) (sum-zero s)
        where
        zero-entry : ∀ v → M c (eA v) ≡ + 0
        zero-entry v with M c (eA v) ZP.≟ + 0
        ... | yes z = z
        ... | no nz = ⊥-elim (NP.<⇒≱ (above) (below))
          where
          above : t < τ c
          above = NP.≰⇒> (λ le → E.subst T h (NP.≤⇒≤ᵇ le))
          below : τ c ≤ t
          below = NP.≤-trans (support c (eA v) nz) (NP.≤ᵇ⇒≤ (σ (eA v)) t (E.subst T (sym (inA v)) tt))

    prim : ∀ d → (∀ a → d ∣ X a) → d ∣ + 1
    prim d h = Primitive.common-divisor P d (λ v → E.subst (d ∣_) (X-at v) (h (eA v)))

-- From a scalar inequality to a cutoff, selected coordinates and a primitive kernel vector.
weighted-kernel : ∀ {m n} (M : Matrix m n) (σ : Fin n → ℕ) (τ : Fin m → ℕ)
  (support : ∀ c a → M c a ≢ + 0 → τ c ≤ σ a)
  (ω : ℕ → ℕ) (W : ℕ) (anti : ∀ t → t < W → ω (suc t) ≤ ω t) →
  (∀ a → σ a ≤ W) → (∀ c → τ c ≤ W) →
  sumN (λ c → ω (τ c)) < sumN (λ a → ω (σ a)) →
  ∃ λ t → t ≤ W × Σ (count τ t < count σ t) λ lt → Kernel M σ τ t
weighted-kernel M σ τ support ω W anti σW τW lt with Weighted.cutoff ω W anti σ τ σW τW lt
... | t , tW , cl = t , tW , cl , extract M σ τ support t cl
