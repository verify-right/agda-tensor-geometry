{-# OPTIONS --safe --without-K #-}
-- From matrix identities to special contractions.
--
-- A matrix M : m × n acts on column vectors, (M ▸ x)ᵢ = Σⱼ Mᵢⱼ xⱼ, as an additive map Rⁿ → Rᵐ (`act`), and
-- `act-·`: A ▸ (B ▸ x) = (A · B) ▸ x. `contraction`: square matrices d, h on Rᵃ and ι : a × p, π : p × a with
--   d d = 0,  π ι = 1,  ι π + (d h + h d) = 1,  h h = 0,  h d h = h
-- give a special contraction of (Rᵃ, d) onto (Rᵖ, π d ι) via `Algebra.SpecialContraction.FromSplitting`.
open import Algebra.Bundles using (CommutativeRing; AbelianGroup)
open import Data.Nat.Base using (ℕ)
module Algebra.MatrixContraction {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R
open import Data.Fin.Base using (Fin)
import Algebra.Construct.Pointwise as PW
open import Matrix.Base semiring using (Matrix; _·_; _≋_; I; delta-left)
open import Matrix.KroneckerRing R using (_⊞_)
open import Algebra.Properties.Semiring.Sum semiring using (sum; sum-cong-≋; *-distribˡ-sum)
open import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid using (∑-distrib-+; ∑-comm)
open import Algebra.SpecialContraction using (AddMap; _⟨$⟩_; SpecialContraction; module FromSplitting)

V : ℕ → AbelianGroup c ℓ
V n = PW.abelianGroup (Fin n) +-abelianGroup

act : ∀ {m n} → Matrix m n → AddMap (V n) (V m)
act {m} {n} M = record
  { _⟨$⟩_ = λ x i → sum {n} (λ j → M i j * x j)
  ; cong = λ e i → sum-cong-≋ {n} (λ j → *-congˡ (e j))
  ; hom = λ x y i → trans (sum-cong-≋ {n} (λ j → distribˡ (M i j) (x j) (y j))) (∑-distrib-+ {n} _ _) }

act-· : ∀ {m k n} (A : Matrix m k) (B : Matrix k n) x i → (act A ⟨$⟩ (act B ⟨$⟩ x)) i ≈ (act (A · B) ⟨$⟩ x) i
act-· {m} {k} {n} A B x i =
  trans (sum-cong-≋ {k} (λ l → *-distribˡ-sum (A i l) (λ j → B l j * x j)))
  (trans (∑-comm {k} {n} (λ l j → A i l * (B l j * x j)))
         (sum-cong-≋ {n} (λ j → trans (sum-cong-≋ {k} (λ l → sym (*-assoc _ _ _))) (sym (*-distribʳ-sum′ j)))))
  where
  open import Algebra.Properties.Semiring.Sum semiring using (*-distribʳ-sum)
  *-distribʳ-sum′ : ∀ j → sum {k} (λ l → A i l * B l j) * x j ≈ sum {k} (λ l → (A i l * B l j) * x j)
  *-distribʳ-sum′ j = *-distribʳ-sum (x j) (λ l → A i l * B l j)

act-cong : ∀ {m n} {A B : Matrix m n} → A ≋ B → ∀ x i → (act A ⟨$⟩ x) i ≈ (act B ⟨$⟩ x) i
act-cong {n = n} e x i = sum-cong-≋ {n} (λ j → *-congʳ (e i j))

act-0 : ∀ {m n} (x : Fin n → Carrier) i → (act {m} {n} (λ _ _ → 0#) ⟨$⟩ x) i ≈ 0#
act-0 {n = n} x i = trans (sum-cong-≋ {n} (λ j → zeroˡ (x j))) (Matrix.Base.sum-zero semiring n)
  where import Matrix.Base

act-I : ∀ {n} (x : Fin n → Carrier) i → (act I ⟨$⟩ x) i ≈ x i
act-I x i = delta-left i x

act-⊞ : ∀ {m n} (A B : Matrix m n) x i → (act (A ⊞ B) ⟨$⟩ x) i ≈ (act A ⟨$⟩ x) i + (act B ⟨$⟩ x) i
act-⊞ {n = n} A B x i = trans (sum-cong-≋ {n} (λ j → distribʳ (x j) (A i j) (B i j))) (∑-distrib-+ {n} _ _)

module _ {a p : ℕ} (d h : Matrix a a) (ι : Matrix a p) (π : Matrix p a)
         (dd : (d · d) ≋ (λ _ _ → 0#)) (πι : (π · ι) ≋ I)
         (split : ((ι · π) ⊞ ((d · h) ⊞ (h · d))) ≋ I)
         (hh : (h · h) ≋ (λ _ _ → 0#)) (hdh : ((h · d) · h) ≋ h) where
  private
    module S = FromSplitting (act d) (act ι) (act π) (act h)
      (λ x i → trans (act-· d d x i) (trans (act-cong {A = d · d} {B = λ _ _ → 0#} dd x i) (act-0 {m = a} x i)))
      (λ y i → trans (act-· π ι y i) (trans (act-cong {A = π · ι} {B = I} πι y i) (act-I y i)))
      (λ x i → trans (+-cong (act-· ι π x i) (+-cong (act-· d h x i) (act-· h d x i)))
                 (trans (sym (trans (act-⊞ (ι · π) ((d · h) ⊞ (h · d)) x i) (+-cong refl (act-⊞ (d · h) (h · d) x i)))) (trans (act-cong {A = (ι · π) ⊞ ((d · h) ⊞ (h · d))} {B = I} split x i) (act-I x i))))
      (λ x i → trans (act-· h h x i) (trans (act-cong {A = h · h} {B = λ _ _ → 0#} hh x i) (act-0 {m = a} x i)))
      (λ x i → trans (act-· h d (act h ⟨$⟩ x) i) (trans (act-· (h · d) h x i) (act-cong {A = (h · d) · h} {B = h} hdh x i)))

  contraction : SpecialContraction (V a) (V p) (act d) S.dN
  contraction = S.contraction
