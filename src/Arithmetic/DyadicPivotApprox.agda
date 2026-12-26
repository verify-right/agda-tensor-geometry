{-# OPTIONS --safe --without-K #-}
-- Approximation of a tensor T by the multiples of one pivot entry of S.
--
-- Let S and T be tensors of the same shape and let s be an index with S s ≠ 0, with inverse `inv`.  Number the
-- indices of the shape by dec : Fin m → Index, enc its inverse.  Round the ratio q_i = T i / S s down to a dyadic
-- rational ρ_i with `Arithmetic.DyadicRound.round`.  The m copies of S then restrict, by the weighted selection
-- of `Arithmetic.DyadicOneCopyRestriction`, to
--     P i = ρ_i · S s ,
-- and T i = P i + 0 + L i with L i = S s · (q_i − ρ_i).  The error ρ_i − q_i is small to 2^(−t), and S s has
-- magnitude ≤ 2^B, so L i is small to 2^(−(t − B)).  The result is an `ApproxK` of T by S with G = 0:
--     pivot-approxK    ApproxK (suc (b + (B + e))) k e n S T
-- for |S s| ≤ 2^B, |q_i| ≤ 2^b and m^(k+1) ≤ 2^n.  This is the one-copy-per-output-index step of Lemma 5.2 of
-- "Arithmetic tensor geometry" (OpenAI, Dec. 2026,
-- https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf).
-- The statement is generic in S and T; instances S = Yʲ, T = Xʲ need the pivot entry of a tensor power
-- and the magnitude bound, which are separate hypotheses here.
module Arithmetic.DyadicPivotApprox where

open import Data.Nat.Base as ℕ using (ℕ; suc; _≤_; _^_) renaming (_+_ to _+ₙ_)
open import Data.List.Base using (_∷_)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Integer.Base as ℤ using (+_)
open import Data.Fin.Base using (Fin)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; 1ℚ)
import Data.Rational.Properties as QP
open import Data.Maybe.Base using (Maybe; nothing; just)
open import Relation.Nullary.Decidable.Core using (yes; no)
open import Relation.Binary.PropositionalEquality as ≡ using (_≡_; refl; sym; trans; cong; cong₂)
open import Tactic.RingSolver.Core.AlmostCommutativeRing using (fromCommutativeRing)

-- the solver cancels terms only when it can recognise 0
zero? : ∀ x → Maybe (0ℚ ≡ x)
zero? x with 0ℚ QP.≟ x
... | yes p = just p
... | no _  = nothing

open import Tactic.RingSolver.NonReflective (fromCommutativeRing QP.+-*-commutativeRing zero?) using (solve; _⊜_; _⊗_; _⊕_; ⊝_)
open import Arithmetic.HeightBoundedRestrictionEntry
open import Arithmetic.HeightBoundedRestriction
open import Arithmetic.DyadicRestriction using (copies; Small)
open import Arithmetic.DyadicRestrictionOtimes3 using (Mag; Small-*Mag)
open import Arithmetic.DyadicRestrictionOtimes6 using (ApproxK)
open import Arithmetic.DyadicRound using (round)
open import Arithmetic.DyadicOneCopyRestriction
open import Tensor.Finite CS
open import Tensor.Restriction CS using (restricts)

pivot-approxK : ∀ {m d ds} {k n B b e} (S T : Tensor (d ∷ ds)) (dec : Fin m → Index (d ∷ ds))
  (enc : Index (d ∷ ds) → Fin m) → (∀ i → dec (enc i) ≡ i) → (∀ c → enc (dec c) ≡ c) →
  (s : Index (d ∷ ds)) (inv : ℚ) → S s ℚ.* inv ≡ 1ℚ → Mag B (S s) → (∀ i → Mag b (T i ℚ.* inv)) →
  m ^ suc k ≤ 2 ^ n → ApproxK (suc (b +ₙ (B +ₙ e))) k e n S T
pivot-approxK {m} {d} {ds} {k = k} {n} {B} {b} {e} S T dec enc dec-enc enc-dec s inv si mS mq mb = record
  { m = m
  ; m-bound = mb
  ; Pₙ = Pₙ
  ; Gₙ = λ _ → 0ℚ
  ; Lₙ = Lₙ
  ; restr = (restricts (oneCopyMaps dec s ρ) (one-copy-restriction dec enc dec-enc enc-dec s ρ S))
            , oneCopyMaps-Ht dec s ρ hρ
  ; high = λ _ → + 0 , sym (QP.*-zeroʳ (P e))
  ; low = λ i → Small-*Mag mS (small i)
  ; split = splitEq
  }
  where
  t : ℕ
  t = B +ₙ e
  rd : ∀ c → _
  rd c = round b t (T (dec c) ℚ.* inv) (mq (dec c))
  ρ : Fin m → ℚ
  ρ c = proj₁ (rd c)
  hρ : ∀ c → Ht (suc (b +ₙ t)) (ρ c)
  hρ c = proj₁ (proj₂ (rd c))
  Pₙ Lₙ : Tensor (d ∷ ds)
  Pₙ i = ρ (enc i) ℚ.* S s
  Lₙ i = S s ℚ.* (T i ℚ.* inv ℚ.- ρ (enc i))
  small : ∀ i → Small t (T i ℚ.* inv ℚ.- ρ (enc i))
  small i = subst′ (λ x → Small t (T x ℚ.* inv ℚ.- ρ (enc i))) (dec-enc i) (proj₂ (proj₂ (rd (enc i))))
    where subst′ = ≡.subst
  splitEq : ∀ i → T i ≡ Pₙ i ℚ.+ (0ℚ ℚ.+ Lₙ i)
  splitEq i = sym (trans (cong (Pₙ i ℚ.+_) (QP.+-identityˡ _))
    (trans (solve 4 (λ r x q v → (r ⊗ x) ⊕ (x ⊗ ((q ⊗ v) ⊕ (⊝ r))) ⊜ ((x ⊗ v) ⊗ q)) refl (ρ (enc i)) (S s) (T i) inv)
      (trans (cong (ℚ._* T i) si) (QP.*-identityˡ (T i)))))
