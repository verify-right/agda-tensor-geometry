{-# OPTIONS --safe --without-K #-}
-- Coefficient extraction for local maps with an arbitrary source.
-- The recurrence follows Tensor.Extraction.split on pure tensors.
-- Related rank case: HasBorderDecomposition.hasDecomposition_multichoose_mul
-- https://github.com/TauCetiProject/TauCeti/blob/3c617657e09/TauCeti/LinearAlgebra/CoordTensor/BorderRank.lean#L368
open import Algebra.Bundles using (CommutativeSemiring)
import Tensor.Coefficients
module Arithmetic.MapCoefficient {c ℓ} (R P : CommutativeSemiring c ℓ)
  (L : Tensor.Coefficients.Laws R P) where

open CommutativeSemiring R hiding (zero)
private module S = CommutativeSemiring P
open Tensor.Coefficients.Laws L
open import Tensor.Finite R
import Tensor.Finite P as F
open import Tensor.Extraction R P L using (slots)
open import Tensor.Amplification R P L using (overhead)
open import Tensor.Restriction R using (Restricts; restricts-congʳ)
open import Arithmetic.CopyRestriction R using (⟨_⟩⊗_)
open import Arithmetic.BinomialGrouping R using (indexed-copy-restricts)
open import Data.Nat.Base as N using (ℕ; zero; suc)
open import Data.Fin.Base as Fin using (Fin; splitAt)
open import Data.Fin.Properties using (splitAt-↑ˡ; splitAt-↑ʳ)
open import Data.List.Base using ([]; _∷_; length)
open import Data.Unit.Base using (tt)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂)
open import Data.Sum.Base using ([_,_]′)
import Data.Nat.Properties
import Relation.Binary.PropositionalEquality as E
open import Freyd.Cokernel semiring using (sum-split)
open import Algebra.Properties.Semiring.Sum semiring using (∑-distrib-+)

private
  variable
    es ds : Shape
    m n : ℕ

  lift : Tensor ds → F.Tensor ds
  lift T i = C (T i)

  coeff-sum : ∀ {d} (f : Fin d → S.Carrier) h →
    sum (λ i → coeff (f i) h) ≈ coeff (F.sum f) h
  coeff-sum {zero} f h = sym (nil h)
  coeff-sum {suc d} f h = trans (+-cong refl (coeff-sum (λ i → f (Fin.suc i)) h))
    (sym (plus (f Fin.zero) (F.sum (λ i → f (Fin.suc i))) h))

  join : (Fin m → Maps es ds) → (Fin n → Maps es ds) → Fin (m N.+ n) → Maps es ds
  join {m} f g j = [ f , g ]′ (splitAt m j)

  join-sum : ∀ (f : Fin m → Maps es ds) (g : Fin n → Maps es ds) (T : Tensor ds) x →
    sum (λ j → act (join f g j) T x) ≈ sum (λ i → act (f i) T x) + sum (λ i → act (g i) T x)
  join-sum {m = m} {n = n} f g T x = trans (sum-split m n (λ j → act (join f g j) T x))
    (+-cong (sum-cong-≋ (λ i → reflexive (E.cong (λ t → act ([ f , g ]′ t) T x) (splitAt-↑ˡ m i n))))
            (sum-cong-≋ (λ i → reflexive (E.cong (λ t → act ([ f , g ]′ t) T x) (splitAt-↑ʳ m n i)))))

  atZero : F.Maps es ds → Maps es ds
  atZero F.[] = []
  atZero (A F.∷ As) = (λ x y → coeff (A x y) 0) ∷ atZero As

  scalar : ∀ a → a ≈ coeff (C a) 0
  scalar a = trans (sym (*-identityʳ a)) (trans (*-cong refl (sym unit))
    (trans (sym (constant a S.1# 0)) (respect (S.*-identityʳ _) 0)))

  zero-law : ∀ (As : F.Maps es ds) (T : Tensor ds) x →
    act (atZero As) T x ≈ coeff (F.act As (lift T) x) 0
  zero-law F.[] T tt = scalar (T tt)
  zero-law (A F.∷ As) T (j , js) = trans (sum-cong-≋ (λ i →
    trans (*-cong refl (zero-law As (tail-at T i) js))
      (sym (start (A j i) (F.act As (lift (tail-at T i)) js)))))
    (coeff-sum (λ i → A j i S.* F.act As (lift (tail-at T i)) js) 0)

  -- The first exponent is zero, or dropping one coefficient of
  -- the first matrix reduces the target by one.
  row-step : ∀ {d} (a b : Fin d → S.Carrier) h →
    sum (λ i → coeff (a i) 0 * coeff (b i) (suc h)) +
      coeff (F.sum (λ i → tail (a i) S.* b i)) h ≈
      coeff (F.sum (λ i → a i S.* b i)) (suc h)
  row-step a b h = trans (+-cong refl (sym (coeff-sum (λ i → tail (a i) S.* b i) h)))
    (trans (sym (∑-distrib-+ (λ i → coeff (a i) 0 * coeff (b i) (suc h))
      (λ i → coeff (tail (a i) S.* b i) h)))
      (trans (sum-cong-≋ (λ i → sym (step (a i) (b i) h)))
        (coeff-sum (λ i → a i S.* b i) (suc h))))

-- The degree-zero family: every leg keeps its constant coefficient.
-- It is the single slot of `expand 0`, named for clients identifying the
-- slots of `expand` with degree profiles.
constants : ∀ {es ds} → F.Maps es ds → Maps es ds
constants = atZero

-- The maps depend only on the polynomial matrices and degree.
-- The same family works for every input tensor T.
expand : ∀ {d ds es} h (As : F.Maps es (d ∷ ds)) →
  Σ (Fin (slots (length ds) h) → Maps es (d ∷ ds)) λ G →
    ∀ T x → sum (λ i → act (G i) T x) ≈ coeff (F.act As (lift T) x) h
expand {ds = []} h (A F.∷ F.[]) = (λ _ → (λ j i → coeff (A j i) h) ∷ []) , proof
  where
  proof : ∀ T x → act ((λ j i → coeff (A j i) h) ∷ []) T x + 0# ≈
    coeff (F.act (A F.∷ F.[]) (lift T) x) h
  proof T (j , tt) = trans (+-identityʳ _) (trans (sum-cong-≋ (λ i →
    trans (*-comm (coeff (A j i) h) (T (i , tt)))
      (trans (sym (constant (T (i , tt)) (A j i) h))
        (respect (S.*-comm (C (T (i , tt))) (A j i)) h))))
    (coeff-sum (λ i → A j i S.* C (T (i , tt))) h))
expand {ds = _ ∷ _} zero As = (λ _ → atZero As) ,
  λ T x → trans (+-identityʳ _) (zero-law As T x)
expand {ds = b ∷ ds} (suc h) (A F.∷ As) = join f g , proof
  where
  left = expand (suc h) As
  right = expand h ((λ j i → tail (A j i)) F.∷ As)
  f = λ t → (λ j i → coeff (A j i) 0) ∷ proj₁ left t
  g = proj₁ right

  proof : ∀ T x → sum (λ t → act (join f g t) T x) ≈
    coeff (F.act (A F.∷ As) (lift T) x) (suc h)
  proof T (j , js) = trans (join-sum f g T (j , js))
    (trans (+-cong (trans (∑-comm (λ t i → coeff (A j i) 0 * act (proj₁ left t) (tail-at T i) js))
      (sum-cong-≋ (λ i → trans (sym (*-distribˡ-sum (coeff (A j i) 0)
        (λ t → act (proj₁ left t) (tail-at T i) js))) (*-cong refl (proj₂ left (tail-at T i) js)))))
      (proj₂ right T (j , js)))
      (row-step (A j) (λ i → F.act As (lift (tail-at T i)) js) h))

extract : ∀ {d ds es} h (As : F.Maps es (d ∷ ds)) (T : Tensor (d ∷ ds)) →
  Restricts (⟨ slots (length ds) h ⟩⊗ T) (λ x → coeff (F.act As (lift T) x) h)
extract h As T = restricts-congʳ (proj₂ (expand h As) T)
  (indexed-copy-restricts (atZero As) (proj₁ (expand h As)) T)

-- A client may supply a simpler upper bound for the copy count.
-- Surplus labels act by zero on the first leg.
private
  mute : ∀ {d ds es} → Maps es (d ∷ ds) → Maps es (d ∷ ds)
  mute (_ ∷ As) = (λ _ _ → 0#) ∷ As

  silent : ∀ {d ds es} (As : Maps es (d ∷ ds)) T x → act (mute As) T x ≈ 0#
  silent {d} (_ ∷ As) T (j , js) =
    trans (sum-cong-≋ {d} (λ i → zeroˡ (act As (tail-at T i) js))) (sum-zero d)

  pad : ∀ {d ds es m} (k : ℕ) (As : Maps es (d ∷ ds)) (G : Fin m → Maps es (d ∷ ds)) T →
    Restricts (⟨ m N.+ k ⟩⊗ T) (λ x → sum (λ i → act (G i) T x))
  pad k As G T = restricts-congʳ (λ x → trans (join-sum G H T x)
    (trans (+-cong refl (trans (sum-cong-≋ {k} (λ _ → silent As T x)) (sum-zero k))) (+-identityʳ _)))
    (indexed-copy-restricts As (join G H) T)
    where
    H : Fin k → Maps _ _
    H _ = mute As

extract-with : ∀ {d ds es} h (As : F.Maps es (d ∷ ds)) (T : Tensor (d ∷ ds)) m →
  slots (length ds) h N.≤ m →
  Restricts (⟨ m ⟩⊗ T) (λ x → coeff (F.act As (lift T) x) h)
extract-with h As T m le with Data.Nat.Properties.m≤n⇒∃[o]m+o≡n le
... | k , E.refl = restricts-congʳ (proj₂ (expand h As) T)
  (pad k (atZero As) (proj₁ (expand h As)) T)

-- With m legs there are m−1 free exponents. Each is at most h.
bounded : ∀ {d ds es} h (As : F.Maps es (d ∷ ds)) (T : Tensor (d ∷ ds)) →
  Restricts (⟨ suc h N.^ length ds ⟩⊗ T) (λ x → coeff (F.act As (lift T) x) h)
bounded {ds = ds} h As T = extract-with h As T _ (overhead (length ds) h)
