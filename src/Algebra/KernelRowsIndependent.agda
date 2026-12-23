{-# OPTIONS --safe --without-K #-}
-- Independence of the kernel rows built from a Smith certificate.
--
-- For U·A·V = D (`Integer.Smith`), the kernel matrix K of `Integer.WeakKernel` keeps the rows of U at
-- the zero rows of D and replaces the other rows by 0. Since U is invertible, the kept rows are linearly
-- independent over ℤ: if c·K = 0, put c′ = c masked to the zero rows of D; then c′·U = c·K = 0, so
-- c′ = c′·U·U⁻¹ = 0. Together with `WeakKernel.ker-fact` (the rows span every left kernel family) the
-- zero rows of D index a basis of the left kernel of A, whose rank is therefore the number of zero rows of D.
-- Reference: Newman, Integral Matrices, Ch. II (Smith form); the weak kernel is `Integer.WeakKernel`.
module Algebra.KernelRowsIndependent where

open import Data.Nat.Base using (ℕ)
open import Data.Integer.Base as ℤ using (ℤ; +_)
import Data.Integer.Properties as ZP
open import Data.Fin.Base as Fin using (Fin)
open import Data.Empty using (⊥-elim)
open import Data.Fin.Properties using (all?)
open import Data.Product.Base using (Σ; _,_; proj₂)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring ZP.+-*-commutativeRing)
open import Matrix.Equivalence ZP.+-*-commutativeRing using (Equivalent; Invertible)
open import Integer.Smith using (smith; D; equivalent)
open import Integer.WeakKernel using (integerWeakKernel)
open import Freyd.Kernel ZP.+-*-commutativeRing using (WeakKernel)

private
  sel : ∀ {P : Set} → Dec P → ℤ → ℤ
  sel (yes _) a = a
  sel (no _) _ = + 0

  sel-zero : ∀ {P : Set} (d : Dec P) → sel d (+ 0) ≡ + 0
  sel-zero (yes _) = refl
  sel-zero (no _) = refl

  sum-zeros : ∀ {n} (f : Fin n → ℤ) → (∀ l → f l ≡ + 0) → sum f ≡ + 0
  sum-zeros {n} f z = trans (sum-cong-≋ {n} z) (sum-zero n)

module _ {m n} (A : Matrix m n) where
  private
    R = smith A
    E = equivalent R
    U = Equivalent.left-factor E
    Ui = Invertible.inverse (Equivalent.left-invertible E)
    zr : ∀ i → Dec (∀ j → D R i j ≡ + 0)
    zr i = all? (λ j → D R i j ZP.≟ + 0)

  -- The kernel matrix of A.
  K : Matrix m m
  K = proj₂ (WeakKernel.ker integerWeakKernel A)

  ZeroRow : Fin m → Set
  ZeroRow i = ∀ j → D R i j ≡ + 0

  K-yes : ∀ i → ZeroRow i → ∀ l → K i l ≡ U i l
  K-yes i z l with zr i
  ... | yes _ = refl
  ... | no ¬z = ⊥-elim (¬z z)

  K-no : ∀ i → ¬ ZeroRow i → ∀ l → K i l ≡ + 0
  K-no i nz l with zr i
  ... | yes z = ⊥-elim (nz z)
  ... | no _ = refl

  -- If c·K = 0 then c vanishes at every zero row of D.
  independent : (c : Fin m → ℤ) → (∀ l → sum (λ i → c i ℤ.* K i l) ≡ + 0) → ∀ i → ZeroRow i → c i ≡ + 0
  independent c cK i z = trans (sym (kept (zr i) z)) (c′≡0 i)
    where
    c′ : Fin m → ℤ
    c′ i = sel (zr i) (c i)

    C : Matrix 1 m
    C _ i = c′ i

    kept : (d : Dec (ZeroRow i)) → ZeroRow i → sel d (c i) ≡ c i
    kept (yes _) _ = refl
    kept (no ¬z) z = ⊥-elim (¬z z)

    term″ : ∀ i l (d : Dec (ZeroRow i)) → sel d (c i) ℤ.* U i l ≡ c i ℤ.* K i l
    term″ i l (yes z) = cong (c i ℤ.*_) (sym (K-yes i z l))
    term″ i l (no nz) = trans (ZP.*-zeroˡ (U i l)) (sym (trans (cong (c i ℤ.*_) (K-no i nz l)) (ZP.*-zeroʳ (c i))))

    term : ∀ i l → c′ i ℤ.* U i l ≡ c i ℤ.* K i l
    term i l = term″ i l (zr i)

    CU : C · U ≋ (λ _ _ → + 0)
    CU r l = trans (sum-cong-≋ {m} (λ i → term i l)) (cK l)

    CUUi : (C · U) · Ui ≋ (λ _ _ → + 0)
    CUUi r l = trans (sum-cong-≋ {m} (λ q → cong (ℤ._* Ui q l) (CU r q))) (sum-zeros _ (λ q → ZP.*-zeroˡ (Ui q l)))

    C≋0 : C ≋ (λ _ _ → + 0)
    C≋0 = ≋-trans (≋-sym (·-identityʳ C))
      (≋-trans (·-cong (≋-refl {A = C}) (≋-sym (Invertible.right (Equivalent.left-invertible E))))
      (≋-trans (≋-sym (·-assoc C U Ui)) CUUi))

    c′≡0 : ∀ i → c′ i ≡ + 0
    c′≡0 i = C≋0 Fin.zero i
