{-# OPTIONS --safe --without-K #-}

-- The invariant inner product on rational functions of tabloids.
--
-- For f, g on words r : Fin n → Fin ℓ let ⟨f, g⟩ = Σ_r f(r) g(r), the sum over all ℓⁿ words (`form`).  The tabloids of
-- a shape are the words with prescribed row sizes.  For functions supported on them this is James's form, in which
-- the tabloids are orthonormal.  Results, for functions with equal values on pointwise equal words:
--   * `form-transpose`: ⟨f ∘ σ, g ∘ σ⟩ = ⟨f, g⟩ for a transposition σ of the entries;
--   * `form-adjoint`: ⟨f ∘ σ, g⟩ = ⟨f, g ∘ σ⟩;
--   * `jucysMurphy-selfadjoint`: ⟨X_m f, g⟩ = ⟨f, X_m g⟩ for the Jucys-Murphy elements;
--   * `eigenvectors-orthogonal`: eigenvectors of X_m with different eigenvalues are orthogonal;
--   * `form-nonneg`, `form-definite`: ⟨f, f⟩ ≥ 0, and ⟨f, f⟩ = 0 only for f = 0.
--
-- Reference: G. D. James, The Representation Theory of the Symmetric Groups, LNM 682 (1978), §4.

module Arithmetic.TabloidInnerProduct where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Empty using (⊥-elim)
open import Data.Fin.Base as Fin using (Fin)
import Data.Fin.Permutation.Components as PC
import Data.Fin.Properties as FinP
open import Data.Nat.Base using (ℕ; _^_)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ)
import Data.Rational.Properties as QP
open import Data.Vec.Base using (lookup; tabulate)
open import Data.Vec.Properties using (lookup∘tabulate)
open import Function.Base using (_∘_)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans; cong; cong₂; module ≡-Reasoning)
open import Relation.Nullary using (Dec; yes; no)

import Algebra.Properties.CommutativeMonoid.Sum as Sum
open import Matrix.Base (CommutativeRing.semiring QP.+-*-commutativeRing) using (I; delta-left; *-distribˡ-sum; *-distribʳ-sum)

open import Arithmetic.JucysMurphyAdjacentTransposition using (Extensional)
open import Arithmetic.SeminormalVector using (rationalJucysMurphy)
open import Arithmetic.TabloidDominance using (Tabloid)
open import Arithmetic.TabloidDominanceGeneral using (module Swap)
open import Stuhler.Rational using (self-nonneg; anisotropic)
open import Tensor.WordBasis using (Perm; act; wix; wenum; wenum-wix)
open import Tensor.WordPermutation using (act-perm)

private
  module Q = Sum QP.+-0-commutativeMonoid

  guard : ∀ {A : Set} → Dec A → ℚ → ℚ
  guard (yes _) x = x
  guard (no _)  x = 0ℚ

  guard-* : ∀ {A : Set} (d : Dec A) x y → guard d x ℚ.* y ≡ guard d (x ℚ.* y)
  guard-* (yes _) x y = refl
  guard-* (no _)  x y = QP.*-zeroˡ y

  *-guard : ∀ {A : Set} (d : Dec A) x y → x ℚ.* guard d y ≡ guard d (x ℚ.* y)
  *-guard (yes _) x y = refl
  *-guard (no _)  x y = QP.*-zeroʳ x

  guard-sum : ∀ {A : Set} (d : Dec A) {k} (f : Fin k → ℚ) → Q.sum (λ i → guard d (f i)) ≡ guard d (Q.sum f)
  guard-sum (yes _) f = refl
  guard-sum (no _) {k} f = Q.sum-replicate-zero k

  -- the terms of a sum
  terms : ∀ {k} {f : Fin k → ℚ} (x : ℚ) → x ≡ Q.sum f → Fin k → ℚ
  terms {f = f} _ _ = f

  -- c z = d z and c ≠ d give z = 0
  cancel : ∀ c d z → c ≢ d → c ℚ.* z ≡ d ℚ.* z → z ≡ 0ℚ
  cancel c d z c≢d e = go (z QP.≟ 0ℚ)
    where
    go : Dec (z ≡ 0ℚ) → z ≡ 0ℚ
    go (yes h) = h
    go (no h)  = ⊥-elim (c≢d (trans (sym (undo c)) (trans (cong (ℚ._* z⁻¹) e) (undo d))))
      where
      instance
        nonzero : ℚ.NonZero z
        nonzero = ℚ.≢-nonZero h
      z⁻¹ : ℚ
      z⁻¹ = ℚ.1/ z
      undo : ∀ a → (a ℚ.* z) ℚ.* z⁻¹ ≡ a
      undo a = trans (QP.*-assoc a z z⁻¹) (trans (cong (a ℚ.*_) (QP.*-inverseʳ z)) (QP.*-identityʳ a))

module _ {ℓ n : ℕ} where

  private
    word : Fin (ℓ ^ n) → Tabloid ℓ n
    word k = lookup (wenum n k)

  -- Σ_r f(r) g(r)
  form : (Tabloid ℓ n → ℚ) → (Tabloid ℓ n → ℚ) → ℚ
  form f g = Q.sum (λ k → f (word k) ℚ.* g (word k))

  form-cong : ∀ {f f′ g g′} → (∀ r → f r ≡ f′ r) → (∀ r → g r ≡ g′ r) → form f g ≡ form f′ g′
  form-cong e e′ = Q.sum-cong-≗ (λ k → cong₂ ℚ._*_ (e (word k)) (e′ (word k)))

  form-comm : ∀ f g → form f g ≡ form g f
  form-comm f g = Q.sum-cong-≗ (λ k → QP.*-comm (f (word k)) (g (word k)))

  form-+ : ∀ f f′ g → form (λ r → f r ℚ.+ f′ r) g ≡ form f g ℚ.+ form f′ g
  form-+ f f′ g = trans (Q.sum-cong-≗ (λ k → QP.*-distribʳ-+ (g (word k)) (f (word k)) (f′ (word k))))
    (Q.∑-distrib-+ (λ k → f (word k) ℚ.* g (word k)) (λ k → f′ (word k) ℚ.* g (word k)))

  form-* : ∀ c f g → form (λ r → c ℚ.* f r) g ≡ c ℚ.* form f g
  form-* c f g = trans (Q.sum-cong-≗ (λ k → QP.*-assoc c (f (word k)) (g (word k))))
    (sym (*-distribˡ-sum c (λ k → f (word k) ℚ.* g (word k))))

  form-nonneg : ∀ f → 0ℚ ℚ.≤ form f f
  form-nonneg f = self-nonneg (λ k → f (word k))

  form-definite : ∀ {f} → Extensional f → form f f ≡ 0ℚ → ∀ r → f r ≡ 0ℚ
  form-definite {f} ext z r = trans (ext (λ x → sym (trans
      (cong (λ w → lookup w x) (wenum-wix (tabulate r))) (lookup∘tabulate r x)))) (at-word (wix (tabulate r)))
    where
    at-word : ∀ k → f (word k) ≡ 0ℚ
    at-word k = trans (sym (delta-left k (λ j → f (word j)))) (anisotropic (ℓ ^ n) (λ j → f (word j)) z (I k))

  module _ (x y : Fin n) where
    private
      T : Fin n → Fin n
      T = PC.transpose x y

      TT : ∀ z → T (T z) ≡ z
      TT = Swap.T-invol {n} {n} x y

      p : Perm n
      p = record { π = T ; π⁻¹ = T ; π⁻¹π = TT ; ππ⁻¹ = TT }

    form-transpose : ∀ {f g} → Extensional f → Extensional g →
      form (λ r → f (r ∘ T)) (λ r → g (r ∘ T)) ≡ form f g
    form-transpose {f} {g} ef eg = trans
      (Q.sum-cong-≗ (λ k → cong₂ ℚ._*_ (ef (moved k)) (eg (moved k))))
      (sym (Q.sum-permute {ℓ ^ n} {ℓ ^ n} (λ k → f (word k) ℚ.* g (word k)) (act-perm p)))
      where
      moved : ∀ k z → word k (T z) ≡ lookup (wenum n (wix (act p (wenum n k)))) z
      moved k z = sym (trans (cong (λ w → lookup w z) (wenum-wix (act p (wenum n k))))
        (lookup∘tabulate (λ i → lookup (wenum n k) (T i)) z))

    form-adjoint : ∀ {f g} → Extensional f → Extensional g →
      form (λ r → f (r ∘ T)) g ≡ form f (λ r → g (r ∘ T))
    form-adjoint {f} {g} ef eg = trans
      (form-cong {λ r → f (r ∘ T)} {λ r → f (r ∘ T)} {g} {λ r → g (r ∘ T ∘ T)}
        (λ _ → refl) (λ r → eg (λ z → cong r (sym (TT z)))))
      (form-transpose {f} {λ r → g (r ∘ T)} ef (λ e → eg (e ∘ T)))

  private
    X : Fin n → (Tabloid ℓ n → ℚ) → Tabloid ℓ n → ℚ
    X = rationalJucysMurphy

    expand : ∀ m (f : Tabloid ℓ n → ℚ) r →
      X m f r ≡ Q.sum (λ j → guard (j FinP.<? m) (f (r ∘ PC.transpose j m)))
    expand m f r = Q.sum-cong-≗ term
      where
      term : ∀ j → terms (X m f r) refl j ≡ guard (j FinP.<? m) (f (r ∘ PC.transpose j m))
      term j with j FinP.<? m
      ... | yes _ = refl
      ... | no _  = refl

    -- ⟨X_m f, g⟩ is the sum of the ⟨f ∘ (j m), g⟩ with j < m
    form-expand : ∀ m f g →
      form (X m f) g ≡ Q.sum (λ j → guard (j FinP.<? m) (form (λ r → f (r ∘ PC.transpose j m)) g))
    form-expand m f g = begin
      Q.sum (λ k → X m f (word k) ℚ.* g (word k))
        ≡⟨ Q.sum-cong-≗ (λ k → cong (ℚ._* g (word k)) (expand m f (word k))) ⟩
      Q.sum (λ k → Q.sum (λ j → guard (d j) (f (word k ∘ PC.transpose j m))) ℚ.* g (word k))
        ≡⟨ Q.sum-cong-≗ (λ k → *-distribʳ-sum (g (word k)) (λ j → guard (d j) (f (word k ∘ PC.transpose j m)))) ⟩
      Q.sum (λ k → Q.sum (λ j → guard (d j) (f (word k ∘ PC.transpose j m)) ℚ.* g (word k)))
        ≡⟨ Q.∑-comm (λ k j → guard (d j) (f (word k ∘ PC.transpose j m)) ℚ.* g (word k)) ⟩
      Q.sum (λ j → Q.sum (λ k → guard (d j) (f (word k ∘ PC.transpose j m)) ℚ.* g (word k)))
        ≡⟨ Q.sum-cong-≗ (λ j → trans
             (Q.sum-cong-≗ (λ k → guard-* (d j) (f (word k ∘ PC.transpose j m)) (g (word k))))
             (guard-sum (d j) (λ k → f (word k ∘ PC.transpose j m) ℚ.* g (word k)))) ⟩
      Q.sum (λ j → guard (d j) (form (λ r → f (r ∘ PC.transpose j m)) g)) ∎
      where
      open ≡-Reasoning
      d : ∀ j → Dec (j Fin.< m)
      d j = j FinP.<? m

  jucysMurphy-selfadjoint : ∀ m {f g} → Extensional f → Extensional g →
    form (rationalJucysMurphy m f) g ≡ form f (rationalJucysMurphy m g)
  jucysMurphy-selfadjoint m {f} {g} ef eg = trans (form-expand m f g) (trans
    (Q.sum-cong-≗ (λ j → cong (guard (j FinP.<? m))
      (trans (form-adjoint j m ef eg) (form-comm f (λ r → g (r ∘ PC.transpose j m))))))
    (trans (sym (form-expand m g f)) (form-comm (X m g) f)))

  eigenvectors-orthogonal : ∀ m {f g} c d → Extensional f → Extensional g →
    (∀ r → rationalJucysMurphy m f r ≡ c ℚ.* f r) → (∀ r → rationalJucysMurphy m g r ≡ d ℚ.* g r) →
    c ≢ d → form f g ≡ 0ℚ
  eigenvectors-orthogonal m {f} {g} c d ef eg hf hg c≢d = cancel c d (form f g) c≢d (begin
    c ℚ.* form f g               ≡⟨ sym (form-* c f g) ⟩
    form (λ r → c ℚ.* f r) g     ≡⟨ form-cong {g = g} {g} (λ r → sym (hf r)) (λ _ → refl) ⟩
    form (X m f) g               ≡⟨ jucysMurphy-selfadjoint m ef eg ⟩
    form f (X m g)               ≡⟨ form-cong {f} {f} (λ _ → refl) hg ⟩
    form f (λ r → d ℚ.* g r)     ≡⟨ form-comm f (λ r → d ℚ.* g r) ⟩
    form (λ r → d ℚ.* g r) f     ≡⟨ form-* d g f ⟩
    d ℚ.* form g f               ≡⟨ cong (d ℚ.*_) (form-comm g f) ⟩
    d ℚ.* form f g               ∎)
    where open ≡-Reasoning
