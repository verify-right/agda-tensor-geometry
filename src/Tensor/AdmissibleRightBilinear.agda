{-# OPTIONS --safe --without-K #-}
-- Words and tensor powers for an admissible functional that is also bilinear on the right.
--
-- `AdmissibleFunctional` gives additivity of ⊗ in the first argument only.  `RightBilinear`
-- adds additivity and congruence in the second argument.  Given these, the n-th tensor power of
-- B = S₁ ⊞ ⋯ ⊞ S_m expands into the sum over all words w ∈ (Fin m)ⁿ of the word products:
--   pow B n ≈ Σw n (wordProd S)         (`pow-expand`).
-- Degrees need no transport: words have fixed length n, `wordProd : Vec (Fin m) n → Pow n`
-- and `Pow (suc n)` is `Pow (1 + n)` by computation.  The sum is over a nonempty alphabet
-- `Fin (suc k)` (a sum over no letters would need a zero tensor, which the interface lacks).
-- Instance: flattening, `Tensor.AdmissibleFlatteningRight.rightBilinear`.
open import Tensor.AdmissibleFunctional using (AdmissibleFunctional)
module Tensor.AdmissibleRightBilinear (A : AdmissibleFunctional) where

open AdmissibleFunctional A
open import Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Relation.Binary.Structures using (IsEquivalence)

private module E {n} = IsEquivalence (≈-equiv {n})

record RightBilinear : Set where
  field
    ⊗-congʳ    : ∀ {n m} (S : Pow n) {U U′ : Pow m} → U ≈ U′ → S ⊗ U ≈ S ⊗ U′
    ⊗-distribʳ : ∀ {n m} (S : Pow n) (T U : Pow m) → S ⊗ (T ⊞ U) ≈ (S ⊗ T) ⊞ (S ⊗ U)

module _ (R : RightBilinear) where
  open RightBilinear R

  -- Nonempty finite sum.
  sumFin : ∀ {d} (k : ℕ) → (Fin (suc k) → Pow d) → Pow d
  sumFin zero f = f zero
  sumFin (suc k) f = f zero ⊞ sumFin k (λ i → f (suc i))

  sumFin-cong : ∀ {d} k {f g : Fin (suc k) → Pow d} → (∀ i → f i ≈ g i) → sumFin k f ≈ sumFin k g
  sumFin-cong zero h = h zero
  sumFin-cong (suc k) h = ⊞-cong (h zero) (sumFin-cong k (λ i → h (suc i)))

  sumFin-distribˡ : ∀ {d e} k (f : Fin (suc k) → Pow d) (U : Pow e) →
    sumFin k f ⊗ U ≈ sumFin k (λ i → f i ⊗ U)
  sumFin-distribˡ zero f U = E.refl
  sumFin-distribˡ (suc k) f U =
    E.trans (⊗-distrib (f zero) (sumFin k (λ i → f (suc i))) U)
            (⊞-cong E.refl (sumFin-distribˡ k (λ i → f (suc i)) U))

  sumFin-distribʳ : ∀ {d e} k (U : Pow d) (f : Fin (suc k) → Pow e) →
    U ⊗ sumFin k f ≈ sumFin k (λ i → U ⊗ f i)
  sumFin-distribʳ zero U f = E.refl
  sumFin-distribʳ (suc k) U f =
    E.trans (⊗-distribʳ U (f zero) (sumFin k (λ i → f (suc i))))
            (⊞-cong E.refl (sumFin-distribʳ k U (λ i → f (suc i))))

  -- Sum of f over all words of length n, a nested sum over the first letter.
  Σw : ∀ {k d} (n : ℕ) → (Vec (Fin (suc k)) n → Pow d) → Pow d
  Σw zero f = f []
  Σw {k} (suc n) f = sumFin k (λ i → Σw n (λ w → f (i ∷ w)))

  Σw-cong : ∀ {k d} n {f g : Vec (Fin (suc k)) n → Pow d} → (∀ w → f w ≈ g w) → Σw n f ≈ Σw n g
  Σw-cong zero h = h []
  Σw-cong {k} (suc n) h = sumFin-cong k (λ i → Σw-cong n (λ w → h (i ∷ w)))

  -- ⊗ distributes over the sum over words.
  Σw-distribʳ : ∀ {k d e} n (U : Pow d) (f : Vec (Fin (suc k)) n → Pow e) →
    U ⊗ Σw n f ≈ Σw n (λ w → U ⊗ f w)
  Σw-distribʳ zero U f = E.refl
  Σw-distribʳ {k} (suc n) U f =
    E.trans (sumFin-distribʳ k U (λ i → Σw n (λ w → f (i ∷ w))))
            (sumFin-cong k (λ i → Σw-distribʳ n U (λ w → f (i ∷ w))))

  module _ {k : ℕ} (S : Fin (suc k) → Pow 1) where
    -- B = S₀ ⊞ ⋯ ⊞ S_k and its n-th tensor power.
    B : Pow 1
    B = sumFin k S

    pow : (n : ℕ) → Pow n
    pow zero = unit
    pow (suc n) = B ⊗ pow n

    wordProd : ∀ {n} → Vec (Fin (suc k)) n → Pow n
    wordProd [] = unit
    wordProd (i ∷ w) = S i ⊗ wordProd w

    -- (S₀ ⊞ ⋯ ⊞ S_k)^⊗n ≈ Σ over words w of S_{w₁} ⊗ ⋯ ⊗ S_{wₙ}.
    pow-expand : ∀ n → pow n ≈ Σw n wordProd
    pow-expand zero = E.refl
    pow-expand (suc n) =
      E.trans (⊗-congʳ B (pow-expand n))
        (E.trans (sumFin-distribˡ k S (Σw n wordProd))
          (sumFin-cong k (λ i → Σw-distribʳ n (S i) wordProd)))
