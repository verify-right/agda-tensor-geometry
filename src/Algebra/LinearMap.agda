{-# OPTIONS --safe --without-K #-}
-- R-linear maps between coordinate modules Rⁿ (n-tuples, pointwise equality), and their matrices.
--
-- `Linear f`: additivity (`Algebra.SpecialContraction.AddMap`) plus f (a·x) = a·f x. Every matrix acts linearly
-- (`act-linear`); composition preserves linearity (`∘-linear`). `matrixOf f` (column j = f eⱼ) recovers a linear
-- map: `act-matrixOf`: act (matrixOf f) x = f x, from x = Σⱼ xⱼ eⱼ. Used to read off the matrix of a reduced
-- differential π d ι during recursive cancellation.
open import Algebra.Bundles using (CommutativeRing)
module Algebra.LinearMap {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R
open import Data.Nat.Base using (ℕ; zero; suc)
open import Level using (_⊔_)
open import Data.Fin.Base using (Fin) renaming (zero to fz; suc to fs)
open import Data.Fin.Properties using (_≟_)
open import Relation.Nullary using (yes; no)
open import Matrix.Base semiring using (Matrix; I; delta-left; delta-right)
open import Algebra.Properties.Semiring.Sum semiring using (sum; sum-cong-≋; *-distribˡ-sum)
open import Algebra.SpecialContraction using (AddMap; _⟨$⟩_; _∘ₐ_; hom-ε)
open import Algebra.MatrixContraction R using (V; act)

_·v_ : ∀ {n} → Carrier → (Fin n → Carrier) → Fin n → Carrier
(a ·v x) i = a * x i

Linear : ∀ {m n} → AddMap (V n) (V m) → Set (c ⊔ ℓ)
Linear {m} {n} f = ∀ a x i → (f ⟨$⟩ (a ·v x)) i ≈ a * (f ⟨$⟩ x) i

act-linear : ∀ {m n} (M : Matrix m n) → Linear (act M)
act-linear {n = n} M a x i = trans (sum-cong-≋ {n} (λ j → trans (sym (*-assoc _ _ _)) (trans (*-congʳ (*-comm _ _)) (*-assoc _ _ _))))
  (sym (*-distribˡ-sum a (λ j → M i j * x j)))

∘-linear : ∀ {k m n} {g : AddMap (V m) (V k)} {f : AddMap (V n) (V m)} → Linear g → Linear f → Linear (g ∘ₐ f)
∘-linear {g = g} {f} lg lf a x i = trans (AddMap.cong g (λ j → lf a x j) i) (lg a (f ⟨$⟩ x) i)

-- Standard basis vector eⱼ = column j of the identity.
e : ∀ {n} → Fin n → Fin n → Carrier
e j i = I i j

matrixOf : ∀ {m n} → AddMap (V n) (V m) → Matrix m n
matrixOf f i j = (f ⟨$⟩ e j) i

-- Finite sums of vectors and additivity over them.
Σv : ∀ {k m} → (Fin k → Fin m → Carrier) → Fin m → Carrier
Σv {zero} vs i = 0#
Σv {suc k} vs i = vs fz i + Σv (λ j → vs (fs j)) i

Σv-at : ∀ {k m} (vs : Fin k → Fin m → Carrier) i → Σv vs i ≈ sum {k} (λ j → vs j i)
Σv-at {zero} vs i = refl
Σv-at {suc k} vs i = +-cong refl (Σv-at (λ j → vs (fs j)) i)

hom-Σv : ∀ {k m n} (f : AddMap (V n) (V m)) (vs : Fin k → Fin n → Carrier) i →
  (f ⟨$⟩ Σv vs) i ≈ sum {k} (λ j → (f ⟨$⟩ vs j) i)
hom-Σv {zero} f vs i = hom-ε {M = V _} {N = V _} f i
hom-Σv {suc k} f vs i = trans (AddMap.hom f (vs fz) (Σv (λ j → vs (fs j))) i) (+-cong refl (hom-Σv f (λ j → vs (fs j)) i))

-- x = Σⱼ xⱼ eⱼ.
expand : ∀ {n} (x : Fin n → Carrier) i → x i ≈ Σv (λ j → x j ·v e j) i
expand {n} x i = sym (trans (Σv-at (λ j → x j ·v e j) i) (trans (sum-cong-≋ {n} (λ j → *-comm (x j) (I i j))) (delta-left i x)))

act-matrixOf : ∀ {m n} (f : AddMap (V n) (V m)) → Linear f → ∀ x i → (act (matrixOf f) ⟨$⟩ x) i ≈ (f ⟨$⟩ x) i
act-matrixOf {n = n} f lf x i = sym (trans (AddMap.cong f (expand x) i)
  (trans (hom-Σv f (λ j → x j ·v e j) i) (sum-cong-≋ {n} (λ j → trans (lf (x j) (e j) i) (*-comm _ _)))))
