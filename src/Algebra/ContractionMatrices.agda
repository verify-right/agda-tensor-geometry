{-# OPTIONS --safe --without-K #-}
-- Matrix identities of a linear special contraction between coordinate modules.
--
-- For a special contraction of (Rᵃ, d) onto (Rᵖ, dN) with d, ι, π, h linear, the matrices D, Ι, Π, H
-- (`Algebra.LinearMap.matrixOf`) satisfy D D = 0 (if d² = 0), Π Ι = 1, Ι Π + (D H + H D) = 1, H H = 0 and
-- H D H = H. These are the hypotheses of `Algebra.MatrixContraction` and `Algebra.TensorContraction`.
-- h d h = h follows from the contraction identities: h = h(ιπ + dh + hd) = hι π + h d h + h h d.
open import Algebra.Bundles using (CommutativeRing)
module Algebra.ContractionMatrices {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R
open import Data.Nat.Base using (ℕ)
open import Matrix.Base semiring using (Matrix; I; _·_; _≋_)
open import Matrix.KroneckerRing R using (_⊞_)
open import Algebra.SpecialContraction using (AddMap; _⟨$⟩_; SpecialContraction; _∘ₐ_)
open import Algebra.MatrixContraction R using (V)
open import Algebra.LinearMap R using (Linear; matrixOf; matrixOf-∘; e; LinearContraction)

module Of {a p} {d : AddMap (V a) (V a)} {dN : AddMap (V p) (V p)} (K : SpecialContraction (V a) (V p) d dN)
         (d-lin : Linear d) (L : LinearContraction K) where
  private
    module K = SpecialContraction K
    module L = LinearContraction L

  D H : Matrix a a
  D = matrixOf d
  H = matrixOf K.h
  Ι : Matrix a p
  Ι = matrixOf K.ι
  Π : Matrix p a
  Π = matrixOf K.π

  DD : (∀ x i → (d ⟨$⟩ (d ⟨$⟩ x)) i ≈ 0#) → (D · D) ≋ (λ _ _ → 0#)
  DD z i j = trans (sym (matrixOf-∘ d d d-lin i j)) (z (e j) i)

  ΠΙ : (Π · Ι) ≋ I
  ΠΙ i j = trans (sym (matrixOf-∘ K.π K.ι L.π-lin i j)) (K.πι (e j) i)

  HH : (H · H) ≋ (λ _ _ → 0#)
  HH i j = trans (sym (matrixOf-∘ K.h K.h L.h-lin i j)) (K.hh (e j) i)

  split : ((Ι · Π) ⊞ ((D · H) ⊞ (H · D))) ≋ I
  split i j = trans (+-cong (sym (matrixOf-∘ K.ι K.π L.ι-lin i j)) (+-cong (sym (matrixOf-∘ d K.h d-lin i j)) (sym (matrixOf-∘ K.h d L.h-lin i j))))
    (K.ιπ (e j) i)

  -- If the reduced differential vanishes, so does Π D Ι.
  ΠDΙ : (∀ y i → (dN ⟨$⟩ y) i ≈ 0#) → (Π · (D · Ι)) ≋ (λ _ _ → 0#)
  ΠDΙ z i j = trans (sym (trans (matrixOf-∘ K.π (d ∘ₐ K.ι) L.π-lin i j) (sum-cong-≋ {a} (λ l → *-congˡ (matrixOf-∘ d K.ι d-lin l j)))))
    (trans (AddMap.cong K.π (K.ι-d (e j)) i) (trans (K.πι (dN ⟨$⟩ e j) i) (z (e j) i)))
    where open import Algebra.Properties.Semiring.Sum semiring using (sum-cong-≋)

  -- If the reduced differential vanishes, Π D = 0.
  ΠD : (∀ y i → (dN ⟨$⟩ y) i ≈ 0#) → (Π · D) ≋ (λ _ _ → 0#)
  ΠD z i j = trans (sym (matrixOf-∘ K.π d L.π-lin i j)) (trans (K.π-d (e j) i) (z (K.π ⟨$⟩ e j) i))

  -- h d h = h, pointwise and as matrices.
  hdh-map : ∀ x i → (K.h ⟨$⟩ (d ⟨$⟩ (K.h ⟨$⟩ x))) i ≈ (K.h ⟨$⟩ x) i
  hdh-map x i = sym (trans (AddMap.cong K.h (λ j → sym (K.ιπ x j)) i)
    (trans (AddMap.hom K.h _ _ i)
      (trans (+-cong (K.hι (K.π ⟨$⟩ x) i) (AddMap.hom K.h _ _ i))
        (trans (+-identityˡ _) (trans (+-cong refl (K.hh (d ⟨$⟩ x) i)) (+-identityʳ _))))))

  HDH : ((H · D) · H) ≋ H
  HDH i j = trans (sym (trans (matrixOf-∘ (K.h ∘ₐ d) K.h (λ a x i′ → trans (AddMap.cong K.h (d-lin a x) i′) (L.h-lin a (d ⟨$⟩ x) i′)) i j)
                          (sumcong j)))
              (hdh-map (e j) i)
    where
    open import Algebra.Properties.Semiring.Sum semiring using (sum-cong-≋)
    sumcong : ∀ j → ((matrixOf (K.h ∘ₐ d)) · H) i j ≈ ((H · D) · H) i j
    sumcong j = sum-cong-≋ {a} (λ l → *-congʳ (matrixOf-∘ K.h d L.h-lin i l))
