{-# OPTIONS --safe --without-K #-}
-- Entropy form of the type-counting bound for slice rank, over any semiring.
--
-- For a count vector m with total N = Σ m, the multinomial coefficient satisfies
--     multinomial m · ∏ mᵢ^mᵢ ≤ N^N                      (`Arithmetic.TypeCounting.type-count-bound`),
-- that is multinomial m ≤ exp(N·H(m/N)) with H the Shannon entropy. Write
--     `EntropyAtMost B m :  N^N ≤ B · ∏ mᵢ^mᵢ`          (exp(N·H(m/N)) ≤ B, an integer comparison).
-- Then EntropyAtMost B m gives multinomial m ≤ B, and the hypothesis of `Tensor.SliceRankTypes.slice-rank-power≤` follows:
--
--   Theorem `slice-rank-power-entropy≤`. If for every count vector c with Σ c = n one marginal m of c satisfies
--   EntropyAtMost B m, then SR(T^{⊗n}) ≤ (n+1)^s · B.
--
-- Taking logarithms, SR(T^{⊗n}) ≤ (n+1)^s · exp(n · max_c min_i H(m_i(c)/n)). No real numbers are used.
-- Source: Csiszár–Körner, Information Theory (2nd ed., 2011), Ch. 2 (size of a type class).
open import Algebra.Bundles using (Semiring)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (_×_)
open import Relation.Binary.PropositionalEquality using (_≡_)
module Tensor.SliceRankTypesEntropy {c ℓ} (R : Semiring c ℓ) {nx ny nz s : ℕ}
  (φ : Fin s → Fin nx × Fin ny × Fin nz) (φ-inj : ∀ {i j} → φ i ≡ φ j → i ≡ j) where

open import Relation.Binary.PropositionalEquality using (_≢_)
open import Data.Product.Base using (_,_)
open import Data.Nat.Base using (zero; suc; _*_; _^_; _≤_; NonZero)
import Data.Nat.Properties as N
open import Data.List.Base using (List; []; _∷_; tabulate)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open Semiring R using (_≈_; 0#)
open import Tensor.SliceRank R using (Tensor; SliceRank≤)
import Tensor.SliceRankTypes R φ φ-inj as ST
open import Arithmetic.MixedRadixGraph using (sum)
open import Arithmetic.Multinomial using (multinomial) renaming (sum to lsum)
open import Arithmetic.TypeCounting using (product-powers; type-count-bound)

-- exp(N·H(m/N)) ≤ B.
EntropyAtMost : ℕ → List ℕ → Set
EntropyAtMost B ms = lsum ms ^ lsum ms ≤ B * product-powers ms

private
  pp-pos : ∀ ms → NonZero (product-powers ms)
  pp-pos [] = _
  pp-pos (zero ∷ ms) = N.m*n≢0 1 (product-powers ms) {{_}} {{pp-pos ms}}
  pp-pos (suc m ∷ ms) = N.m*n≢0 (suc m ^ suc m) (product-powers ms) {{N.m^n≢0 (suc m) (suc m)}} {{pp-pos ms}}

-- Entropy bound implies multinomial bound.
entropy⇒multinomial : ∀ {B} ms → EntropyAtMost B ms → multinomial ms ≤ B
entropy⇒multinomial {B} ms h = N.*-cancelʳ-≤ _ _ (product-powers ms) {{pp-pos ms}}
  (N.≤-trans (type-count-bound ms) h)

module _ (T : Tensor nx ny nz) (supp : ∀ a b c → (∀ j → φ j ≢ (a , b , c)) → T a b c ≈ 0#) (n B : ℕ)
  (H : ∀ c → sum c ≡ n → EntropyAtMost B (tabulate (ST.marg T supp (ST.π₁ T supp) c))
                        ⊎ EntropyAtMost B (tabulate (ST.marg T supp (ST.π₂ T supp) c))
                        ⊎ EntropyAtMost B (tabulate (ST.marg T supp (ST.π₃ T supp) c))) where

  slice-rank-power-entropy≤ : SliceRank≤ (ST.Tpow T supp n) (suc n ^ s * B)
  slice-rank-power-entropy≤ = ST.slice-rank-power≤ T supp n B hyp
    where
    M₁ M₂ M₃ : (Fin s → ℕ) → List ℕ
    M₁ c = tabulate (ST.marg T supp (ST.π₁ T supp) c)
    M₂ c = tabulate (ST.marg T supp (ST.π₂ T supp) c)
    M₃ c = tabulate (ST.marg T supp (ST.π₃ T supp) c)

    hyp : ∀ c → sum c ≡ n → multinomial (M₁ c) ≤ B ⊎ multinomial (M₂ c) ≤ B ⊎ multinomial (M₃ c) ≤ B
    hyp c e with H c e
    ... | inj₁ h = inj₁ (entropy⇒multinomial (M₁ c) h)
    ... | inj₂ (inj₁ h) = inj₂ (inj₁ (entropy⇒multinomial (M₂ c) h))
    ... | inj₂ (inj₂ h) = inj₂ (inj₂ (entropy⇒multinomial (M₃ c) h))
