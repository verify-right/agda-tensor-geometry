{-# OPTIONS --safe --without-K #-}
-- Moving a pivot (p, q), p ≠ q, of a differential on Rⁿ to coordinates (0, 1).
--
-- `t = τ(0,p) ∘ τ(1,q₁)`, q₁ = τ(p,0) q, sends 0 ↦ p and 1 ↦ q (`t0`, `t1`); `s = τ(q₁,1) ∘ τ(p,0)` is its inverse
-- (`st`, `ts`), with τ the transpositions of `Data.Fin.Permutation.Components`. Reindexing x ↦ x ∘ t is a linear
-- isomorphism (`Algebra.SpecialContraction.Iso`), and the reindexed differential has the pivot coefficient at
-- (1, 0): `pivot`.
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base using (ℕ; zero; suc)
module Algebra.Reindex {c ℓ} (R : CommutativeRing c ℓ) (k : ℕ) where

open CommutativeRing R
open import Data.Fin.Base using (Fin) renaming (zero to f0; suc to fs)
open import Data.Fin.Properties using (_≟_)
open import Data.Fin.Permutation.Components using (transpose; transpose-inverse; transpose[i,j,i]≡j)
open import Relation.Nullary using (yes; no; ¬_)
open import Data.Empty using (⊥-elim)
import Relation.Binary.PropositionalEquality as P
import Relation.Nullary
open import Matrix.Base semiring using (I)
open import Algebra.SpecialContraction using (AddMap; _⟨$⟩_)
open import Algebra.MatrixContraction R using (V)
open import Data.Integer.Base using (ℤ)

private
  n = suc (suc k)
  f1 : Fin n
  f1 = fs f0

-- τ fixes everything other than its two points.
transpose-other : ∀ {m} {i j x : Fin m} → ¬ x P.≡ i → ¬ x P.≡ j → transpose i j x P.≡ x
transpose-other {i = i} {j} {x} ne₁ ne₂ with x ≟ i
... | yes e = ⊥-elim (ne₁ e)
... | no _ with x ≟ j
...   | yes e = ⊥-elim (ne₂ e)
...   | no _ = P.refl

module Pivot (p q : Fin n) (p≢q : ¬ p P.≡ q) where
  q₁ : Fin n
  q₁ = transpose p f0 q

  private
    q₁≢0 : ¬ q₁ P.≡ f0
    q₁≢0 e = p≢q (P.sym (P.trans (P.sym (transpose-inverse f0 p {q})) (P.trans (P.cong (transpose f0 p) e) (transpose[i,j,i]≡j f0 p))))

  t s : Fin n → Fin n
  t x = transpose f0 p (transpose f1 q₁ x)
  s x = transpose q₁ f1 (transpose p f0 x)

  st : ∀ x → s (t x) P.≡ x
  st x = P.trans (P.cong (transpose q₁ f1) (transpose-inverse p f0 {transpose f1 q₁ x})) (transpose-inverse q₁ f1 {x})

  ts : ∀ x → t (s x) P.≡ x
  ts x = P.trans (P.cong (transpose f0 p) (transpose-inverse f1 q₁ {transpose p f0 x})) (transpose-inverse f0 p {x})

  t0 : t f0 P.≡ p
  t0 = P.trans (P.cong (transpose f0 p) (transpose-other {i = f1} {j = q₁} {x = f0} (λ ()) (λ e → q₁≢0 (P.sym e)))) (transpose[i,j,i]≡j f0 p)

  t1 : t f1 P.≡ q
  t1 = P.trans (P.cong (transpose f0 p) (transpose[i,j,i]≡j f1 q₁)) (transpose-inverse f0 p {q})

  -- Coordinate characterization of the identity matrix.
  private
    I-diag : ∀ {m} (i : Fin m) → I i i ≈ 1#
    I-diag f0 = refl
    I-diag (fs i) = I-diag i
    I-off : ∀ {m} (i j : Fin m) → ¬ i P.≡ j → I i j ≈ 0#
    I-off f0 f0 ne = ⊥-elim (ne P.refl)
    I-off f0 (fs j) ne = refl
    I-off (fs i) f0 ne = refl
    I-off (fs i) (fs j) ne = I-off i j (λ e → ne (P.cong fs e))

    sp : s p P.≡ f0
    sp = P.trans (P.cong s (P.sym t0)) (st f0)

    base : I (s p) f0 ≈ I p p
    base = P.subst (λ z → I (s p) z ≈ I p p) sp (trans (I-diag (s p)) (sym (I-diag p)))

    I-s-dec : ∀ i → Relation.Nullary.Dec (i P.≡ p) → I (s i) f0 ≈ I i p
    I-s-dec i (yes e) = P.subst (λ w → I (s w) f0 ≈ I w p) (P.sym e) base
    I-s-dec i (no ne) = trans (I-off (s i) f0 (λ e → ne (P.trans (P.sym (ts i)) (P.trans (P.cong t e) t0)))) (sym (I-off i p ne))

    I-s : ∀ i → I (s i) f0 ≈ I i p
    I-s i = I-s-dec i (i ≟ p)

  φ ψ : AddMap (V n) (V n)
  φ = record { _⟨$⟩_ = λ y i → y (s i) ; cong = λ e i → e (s i) ; hom = λ _ _ _ → refl }
  ψ = record { _⟨$⟩_ = λ x i → x (t i) ; cong = λ e i → e (t i) ; hom = λ _ _ _ → refl }

  ψφ : ∀ y i → (ψ ⟨$⟩ (φ ⟨$⟩ y)) i ≈ y i
  ψφ y i = P.subst (λ z → y (s (t i)) ≈ y z) (st i) refl

  φψ : ∀ x i → (φ ⟨$⟩ (ψ ⟨$⟩ x)) i ≈ x i
  φψ x i = P.subst (λ z → x (t (s i)) ≈ x z) (ts i) refl

  -- The reindexed differential ψ d φ has the coefficient D(q, p) at (1, 0).
  module _ (d : AddMap (V n) (V n)) where
    open import Algebra.LinearMap R using (e; matrixOf)
    pivot : ((ψ ⟨$⟩ (d ⟨$⟩ (φ ⟨$⟩ e f0))) f1) ≈ matrixOf d q p
    pivot = P.subst (λ z → (d ⟨$⟩ (φ ⟨$⟩ e f0)) (t f1) ≈ (d ⟨$⟩ e p) z) t1 (AddMap.cong d (λ i → I-s i) (t f1))

  -- Grading: with δ on the target, the reindexed coordinates carry δ ∘ t, and φ, ψ preserve degree.
  module _ (δ : Fin n → ℤ) where
    open import Algebra.Graded R using (Homog)
    φ-hom : Homog (λ i → δ (t i)) δ (λ a → a) φ
    φ-hom a y sy i ne = sy (s i) (λ e′ → ne (P.trans (P.sym (P.cong δ (ts i))) e′))

    ψ-hom : Homog δ (λ i → δ (t i)) (λ a → a) ψ
    ψ-hom a x sx i ne = sx (t i) ne
