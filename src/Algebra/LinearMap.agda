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

-- Contractions with linear inclusion, projection and homotopy (`LinearContraction`): closed under identity,
-- isomorphism and composition (h = h₁ + ι₁ h₂ π₁).
open import Algebra.SpecialContraction using (SpecialContraction; idMap; zeroMap)
import Algebra.SpecialContraction as SC

record LinearContraction {m n} {d : AddMap (V m) (V m)} {dN : AddMap (V n) (V n)}
    (K : SpecialContraction (V m) (V n) d dN) : Set (c ⊔ ℓ) where
  field
    ι-lin : Linear (SpecialContraction.ι K)
    π-lin : Linear (SpecialContraction.π K)
    h-lin : Linear (SpecialContraction.h K)

id-linear : ∀ {n} → Linear (idMap {M = V n})
id-linear a x i = refl

zero-linear : ∀ {n} → Linear (zeroMap {M = V n})
zero-linear a x i = sym (zeroʳ a)

+-linear : ∀ {m n} (f g : AddMap (V n) (V m)) → Linear f → Linear g →
  ∀ a x i → (f ⟨$⟩ (a ·v x)) i + (g ⟨$⟩ (a ·v x)) i ≈ a * ((f ⟨$⟩ x) i + (g ⟨$⟩ x) i)
+-linear f g lf lg a x i = trans (+-cong (lf a x i) (lg a x i)) (sym (distribˡ a _ _))

-- Matrices of composites and of pointwise equal maps.
open import Matrix.Base semiring using (_·_; _≋_)

matrixOf-∘ : ∀ {k m n} (g : AddMap (V m) (V k)) (f : AddMap (V n) (V m)) → Linear g →
  matrixOf (g ∘ₐ f) ≋ (matrixOf g · matrixOf f)
matrixOf-∘ g f lg i j = sym (act-matrixOf g lg (f ⟨$⟩ e j) i)

matrixOf-cong : ∀ {m n} {f g : AddMap (V n) (V m)} → (∀ x i → (f ⟨$⟩ x) i ≈ (g ⟨$⟩ x) i) → matrixOf f ≋ matrixOf g
matrixOf-cong eq i j = eq (e j) i
