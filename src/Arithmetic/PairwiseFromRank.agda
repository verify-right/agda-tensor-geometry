{-# OPTIONS --safe --without-K #-}
-- Rank data to restriction witnesses for the two EPR extractions of a three-leg tensor
-- (Chen–Yuan, arXiv:2611.28474v2, Theorem 3.2 as reported, case k = 3, I = {1}; cf. Arithmetic.PairwiseCount).
--
-- Rank data is a *pivot list*: columns each of which lies outside the span of the earlier ones.
--   * `wide-fresh`: columns y₀,…,y_{r−1} of one slice Mᵢ(x,y) = T(x,y,i), with column y_k outside the span of the
--     columns y_l (l < k) and of an arbitrary list W of further vectors (for rᵢ, the columns of the earlier slices).
--     Then T ≳ E₁₂(r); the pivot list witnesses r ≤ rank Mᵢ. No field size is needed.
--   * `tall-fresh`: slices σ₀,…,σ_{n−1} such that some column of slice σ_k lies outside the span of all columns of the
--     slices σ_l (l < k). Then, if the field has n+1 distinct scalars, T ≳ E₁₃(n). The functionals φ_k required by
--     Arithmetic.SingleColumnExtraction are produced by Arithmetic.RankSeparation.
-- Both reduce to `staircase`: functionals φ_k and columns y_k with φ_k vanishing on the earlier columns and φ_k(y_k) ≠ 0
-- give A with A·N·Sᵀ = I (Arithmetic.TriangularLeftInverse).
open import Algebra.Bundles using (CommutativeRing)
open import Level using (0ℓ)
open import Data.Product.Base using (Σ; _×_; _,_; ∃; proj₁; proj₂)
open import Relation.Binary.Definitions using (Decidable)
open import Relation.Nullary.Negation using (¬_)

module Arithmetic.PairwiseFromRank {ℓ} (R : CommutativeRing 0ℓ ℓ)
  (let module K = CommutativeRing R)
  (_≟_ : Decidable K._≈_)
  (inv : ∀ {x} → ¬ (x K.≈ K.0#) → Σ K.Carrier λ y → x K.* y K.≈ K.1#) where

open CommutativeRing R hiding (zero)
open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Nat.Properties using (_<?_)
open import Data.Fin.Base using (Fin; zero; suc; toℕ; _<_)
open import Data.List.Base using (List; []; _∷_; _++_; map; concat; filter; allFin; tabulate)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All.Properties as AllP
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-allFin; ∈-filter⁺)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (tt)
open import Data.Empty using (⊥-elim)
open import Function.Base using (id)
import Relation.Binary.PropositionalEquality as ≡
open import Relation.Binary.Reasoning.Setoid setoid
open import Matrix.Base semiring using (Matrix; _≋_; _·_; I; _ᵀ; sum; sum-cong-≋; delta-left; ·-assoc; ·-cong; ≋-trans)
open import Tensor.Finite commutativeSemiring using (Tensor)
open import Tensor.Restriction commutativeSemiring using (Restricts)
open import Arithmetic.PairwiseWitness commutativeSemiring using (E₁₂; E₁₃; wide)
open import Arithmetic.RankSeparation R _≟_ inv
import Arithmetic.TriangularLeftInverse R inv as TLI
import Arithmetic.ColumnFlush R _≟_ inv as CF
open import Arithmetic.SingleColumnExtraction R _≟_ inv using (tall-extraction)

------------------------------------------------------------------------
-- Earlier blocks

private
  below : ∀ {n} → Fin n → List (Fin n)
  below {n} k = filter (λ l → toℕ l <? toℕ k) (allFin n)

  below-∋ : ∀ {n} {k l : Fin n} → l < k → l ∈ below k
  below-∋ {k = k} {l} lk = ∈-filter⁺ (λ l′ → toℕ l′ <? toℕ k) (∈-allFin l) lk

-- The lists f l for l < k, concatenated.
Earlier : ∀ {n d} → (Fin n → List (Vec d)) → Fin n → List (Vec d)
Earlier {n} f k = concat (map f (below k))

private
  Pk : ∀ {d} → Vec d → Vec d → Set ℓ
  Pk φ c = dot φ c ≈ 0#

  kills-concat : ∀ {n d} (f : Fin n → List (Vec d)) (φ : Vec d) (ls : List (Fin n)) {l} → l ∈ ls →
                 All (Pk φ) (concat (map f ls)) → All (Pk φ) (f l)
  kills-concat f φ (x ∷ xs) (here ≡.refl) a = AllP.++⁻ˡ (f x) a
  kills-concat f φ (x ∷ xs) (there m) a = kills-concat f φ xs m (AllP.++⁻ʳ (f x) a)

  all-tab : ∀ {n d} {φ : Vec d} {g : Fin n → Vec d} → All (Pk φ) (tabulate g) → ∀ i → Pk φ (g i)
  all-tab {ℕ.suc n} (p ∷ ps) zero = p
  all-tab {ℕ.suc n} (p ∷ ps) (suc i) = all-tab ps i

  all-head : ∀ {d} {φ : Vec d} {c : Vec d} → All (Pk φ) (c ∷ []) → Pk φ c
  all-head (p ∷ _) = p

  Comb-++ : ∀ {d} (W : List (Vec d)) {cs v} → Comb cs v → Comb (W ++ cs) v
  Comb-++ [] h = h
  Comb-++ (w ∷ W) h = Comb-ext w (Comb-++ W h)

  -- A pivot yields a functional.
  pick : ∀ {d} (cs : List (Vec d)) v → ¬ Comb cs v → Sep cs v
  pick cs v n with separate cs v
  ... | inj₁ h = ⊥-elim (n h)
  ... | inj₂ s = s

-- Functionals vanishing on the columns of the earlier blocks.
kills-earlier : ∀ {n d} (f : Fin n → List (Vec d)) (φ : Vec d) {k l : Fin n} → l < k →
                All (Pk φ) (Earlier f k) → All (Pk φ) (f l)
kills-earlier f φ lk = kills-concat f φ (below _) (below-∋ lk)

------------------------------------------------------------------------
-- Staircase

-- Selection matrix of the columns ys.
Sel : ∀ {r d} → (Fin r → Fin d) → Matrix r d
Sel ys l y = I (ys l) y

staircase : ∀ {r d₁ d₂} (N : Matrix d₁ d₂) (Φ : Matrix r d₁) (ys : Fin r → Fin d₂) →
            (∀ {k l} → l < k → (Φ · N) k (ys l) ≈ 0#) → (∀ k → ¬ ((Φ · N) k (ys k) ≈ 0#)) →
            Σ (Matrix r d₁) λ A → ((A · N) · Sel ys ᵀ) ≋ I
staircase {r} {d₁} {d₂} N Φ ys tri nz = L · Φ , prf
  where
    Δ : Matrix r r
    Δ = (Φ · N) · Sel ys ᵀ

    entry : ∀ k l → Δ k l ≈ (Φ · N) k (ys l)
    entry k l = trans (sum-cong-≋ {d₂} (λ s → *-comm _ _)) (delta-left (ys l) (λ s → (Φ · N) k s))

    tri-Δ : TLI.Triangular Δ
    tri-Δ = record
      { below = λ {k} {l} lt → trans (entry k l) (tri lt)
      ; diag = λ k e → nz k (trans (sym (entry k k)) e)
      }

    L : Matrix r r
    L = proj₁ (TLI.left-inverse Δ tri-Δ)

    prf : (((L · Φ) · N) · Sel ys ᵀ) ≋ I
    prf = ≋-trans (·-cong (·-assoc L Φ N) (λ _ _ → refl))
          (≋-trans (·-assoc L (Φ · N) (Sel ys ᵀ)) (proj₂ (TLI.left-inverse Δ tri-Δ)))

------------------------------------------------------------------------
-- Columns of a three-leg tensor

col : ∀ {d₁ d₂ d₃} → Tensor (d₁ ∷ d₂ ∷ d₃ ∷ []) → Fin d₃ → Fin d₂ → Vec d₁
col T s y x = T (x , y , s , tt)

cols : ∀ {d₁ d₂ d₃} → Tensor (d₁ ∷ d₂ ∷ d₃ ∷ []) → Fin d₃ → List (Vec d₁)
cols {d₂ = d₂} T s = tabulate {n = d₂} (col T s)

private
  -- (Φ·N)(k,y) is dot(φ_k, column y of N).
  dot-entry : ∀ {d₁ d₂} (φ : Vec d₁) (N : Matrix d₁ d₂) y → sum {d₁} (λ x → φ x * N x y) ≈ dot φ (λ x → N x y)
  dot-entry {d₁} φ N y = sum-cong-≋ {d₁} (λ x → *-comm _ _)

------------------------------------------------------------------------
-- Wide side: pivots of one slice give T ≳ E₁₂(r)

wide-fresh : ∀ {r d₁ d₂ d₃} (T : Tensor (d₁ ∷ d₂ ∷ d₃ ∷ [])) (i : Fin d₃) (ys : Fin r → Fin d₂) (W : List (Vec d₁)) →
             (∀ k → ¬ Comb (W ++ Earlier (λ l → col T i (ys l) ∷ []) k) (col T i (ys k))) →
             Restricts T (E₁₂ r)
wide-fresh {r} {d₁} {d₂} T i ys W fresh = wide T i A (Sel ys) prf
  where
    N : Matrix d₁ d₂
    N x y = T (x , y , i , tt)

    sep : ∀ k → Sep (Earlier (λ l → col T i (ys l) ∷ []) k) (col T i (ys k))
    sep k = pick _ _ (λ h → fresh k (Comb-++ W h))

    Φ : Matrix r d₁
    Φ k = proj₁ (sep k)

    tri : ∀ {k l} → l < k → (Φ · N) k (ys l) ≈ 0#
    tri {k} {l} lk = trans (dot-entry (Φ k) N (ys l))
      (all-head (kills-earlier (λ l′ → col T i (ys l′) ∷ []) (Φ k) lk (proj₁ (proj₂ (sep k)))))

    nz : ∀ k → ¬ ((Φ · N) k (ys k) ≈ 0#)
    nz k e = proj₂ (proj₂ (sep k)) (trans (sym (dot-entry (Φ k) N (ys k))) e)

    st = staircase N Φ ys tri nz
    A = proj₁ st
    prf = proj₂ st

------------------------------------------------------------------------
-- Tall side: pivot slices give T ≳ E₁₃(n)

tall-fresh : ∀ {n d₁ d₂ d₃} (T : Tensor (d₁ ∷ d₂ ∷ d₃ ∷ [])) (σ : Fin n → Fin d₃) →
             (∀ k → ∃ λ y → ¬ Comb (Earlier (λ l → cols T (σ l)) k) (col T (σ k) y)) →
             Σ (Fin (ℕ.suc n) → Carrier) (CF.Distinct {V = Fin d₂ → Carrier} {S = Carrier} id ray) →
             Restricts T (E₁₃ n)
tall-fresh {n} {d₁} {d₂} T σ fresh scalars = tall-extraction T σ φ tri nz scalars
  where
    sep : ∀ k → Sep (Earlier (λ l → cols T (σ l)) k) (col T (σ k) (proj₁ (fresh k)))
    sep k = pick _ _ (proj₂ (fresh k))

    φ : Fin n → Fin d₁ → Carrier
    φ k = proj₁ (sep k)

    tri : ∀ {k l} → l < k → ∀ y → sum {d₁} (λ x → φ k x * T (x , y , σ l , tt)) ≈ 0#
    tri {k} {l} lk y = trans (dot-entry (φ k) (λ x y′ → T (x , y′ , σ l , tt)) y)
      (all-tab {g = col T (σ l)} (kills-earlier (λ l′ → cols T (σ l′)) (φ k) lk (proj₁ (proj₂ (sep k)))) y)

    nz : ∀ k → ∃ λ y → ¬ (sum {d₁} (λ x → φ k x * T (x , y , σ k , tt)) ≈ 0#)
    nz k = proj₁ (fresh k) , λ e → proj₂ (proj₂ (sep k)) (trans (sym (dot-entry (φ k) (λ x y′ → T (x , y′ , σ k , tt)) _)) e)
