{-# OPTIONS --safe --without-K #-}
-- The product of the three single-leg flattening ranks of a three-leg tensor over a field is a
-- `Spectrum` into (ℕ, ≤, ·, 1) for the restriction algebra `tensorAlgebra 2`, and it is leg-symmetric.
--
--   F (T) = r₀ T · r₁ T · r₂ T,   rᵢ T = rank of the matrix T with leg i against the other two legs.
--
-- Laws (each rᵢ separately, hence F):
--   * restriction-monotone: `rank-flatten-mono` after rewriting a legwise restriction as a cut restriction;
--   * multiplicative on the legwise Kronecker product: `rank-flatten-kronCut-≡` (Kronecker rank of matrices);
--   * F ⟨1⟩ = 1;
--   * F is invariant under the leg permutations `swap₀₁`, `rot` of `Tensor.LegPermutation`, because they
--     permute (r₀,r₁,r₂) and ℕ-multiplication is commutative (`F-swap`, `F-rot`).
-- It is not additive and need not be: `Spectrum` requires only monotonicity, multiplicativity and F⟨1⟩ = 1
-- (`AdditiveSpectrum` is a separate record).  The minimum of the three ranks is not multiplicative, see
-- `Tensor.SymmetricSpectrum` and `Tensor.CutSpectrumExample`.
-- Source: Strassen, "The asymptotic spectrum of tensors" (1988), doi:10.1515/crll.1988.384.102 (flattening
-- ranks); matrix rank: Horn and Johnson, Topics in Matrix Analysis, Theorem 4.2.15.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Tensor.FlatteningRankProduct {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → _⊗_ x y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base as N using (_≤_; _*_)
import Data.Nat.Properties as NP
open import Data.Fin.Properties using (_≟_)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.Vec.Base as V using (Vec; toList)
open import Data.Product.Base using (Σ; _,_)
open import Data.Fin.Base using (zero)
open import Relation.Nullary.Negation using (¬_)
import Data.Nat.Solver as NS
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; Field; module Solve)
open import LinearAlgebra.RankPreimage isField inverse nontrivial using (rank-cong)
open import LinearAlgebra.RankTranspose isField inverse nontrivial using (Id; rank-identity)
open import Tensor.IndexFin using (size)
open import Tensor.Legwise using (Zip; leg; end)
open import Tensor.CutFlatten isField inverse nontrivial using (flatten; rank-flatten-≤; factor-flatten)
open import Tensor.CutFlattenMono isField inverse nontrivial using (rank-flatten-mono)
open import Tensor.CutFlattenEquality isField inverse nontrivial using (rank-flatten-kronCut-≡)

-- The semiring is written out in each import: with a local name for it, comparing `tensorAlgebra` here with the
-- one in `Tensor.SymmetricSpectrum` takes minutes.
open import Tensor.Finite (CommutativeRing.commutativeSemiring Field) using (Tensor; Maps; _∷_; [])
open import Tensor.Product (CommutativeRing.commutativeSemiring Field) using (_++ᴹ_)
open import Tensor.Restriction (CommutativeRing.commutativeSemiring Field) using (Restricts; restricts)
open import Tensor.CutRank (CommutativeRing.commutativeSemiring Field) using (CutRestricts; cutRestricts; Factor; factor; left; right; equal)
open import Tensor.CutRankProduct (CommutativeRing.commutativeSemiring Field) using (kronCut; cat)
open import Tensor.LegPermutation (CommutativeRing.commutativeSemiring Field) using (swap₀₁; rot; restricts-swap; restricts-rot)
open import Tensor.RestrictionAlgebraConcrete (CommutativeRing.commutativeSemiring Field) using (tensorAlgebra; Obj; Δ)
open import Tensor.RestrictionSpectrum using (RestrictionAlgebra; Spectrum)
open import Tensor.SpectrumComposition using (AlgebraMap; pullback; module Product)
open import Tensor.LegPermutationMap (CommutativeRing.commutativeSemiring Field) using (swapᴬ; rotᴬ)
open import Tensor.CutRestrictionSemiring isField inverse nontrivial using (Mat; ρ; _⊠_; ρ-*; ρ-≲; ≈ρ)
open import Tensor.MatrixRankSpectrum isField inverse nontrivial public using (ℕ-monoid)
open import Tensor.MatrixRankSpectrum isField inverse nontrivial using (matrixAlgebra; rankSpectrum; identity)
open import Arithmetic.TensorKronLaws (CommutativeRing.commutativeSemiring Field) using (K)

------------------------------------------------------------------------
-- The three single-leg flattening ranks

-- Rank of the flattening of a three-leg tensor with its first leg against the others.
r₀ : ∀ {d₁ d₂ d₃} → Tensor (d₁ ∷ d₂ ∷ d₃ ∷ []) → ℕ
r₀ {d₁} {d₂} {d₃} t = Solve.rank (flatten {d₁ ∷ []} {d₂ ∷ d₃ ∷ []} t)

-- Second leg against the others, as the first leg of `swap₀₁ t`; third leg, as the first leg of `rot t`.
r₁ : ∀ {d₁ d₂ d₃} → Tensor (d₁ ∷ d₂ ∷ d₃ ∷ []) → ℕ
r₁ t = r₀ (swap₀₁ t)

r₂ : ∀ {d₁ d₂ d₃} → Tensor (d₁ ∷ d₂ ∷ d₃ ∷ []) → ℕ
r₂ t = r₀ (rot t)

-- The restricted-monotone functional on objects (shape, tensor).
F₃ : ∀ {d₁ d₂ d₃} → Tensor (d₁ ∷ d₂ ∷ d₃ ∷ []) → ℕ
F₃ t = r₀ t * (r₁ t * r₂ t)

------------------------------------------------------------------------
-- Monotonicity

-- A legwise restriction is a cut restriction for the cut {0} | {1,2}.
cut-of : ∀ {d₁ d₂ d₃ e₁ e₂ e₃} {s : Tensor (d₁ ∷ d₂ ∷ d₃ ∷ [])} {t : Tensor (e₁ ∷ e₂ ∷ e₃ ∷ [])} →
         Restricts s t → CutRestricts {d₁ ∷ []} {d₂ ∷ d₃ ∷ []} {e₁ ∷ []} {e₂ ∷ e₃ ∷ []} s t
cut-of (restricts (A ∷ B ∷ C ∷ []) w) = cutRestricts (A ∷ []) (B ∷ C ∷ []) w

r₀-mono : ∀ {d₁ d₂ d₃ e₁ e₂ e₃} {s : Tensor (d₁ ∷ d₂ ∷ d₃ ∷ [])} {t : Tensor (e₁ ∷ e₂ ∷ e₃ ∷ [])} →
          Restricts s t → r₀ t ≤ r₀ s
r₀-mono r = rank-flatten-mono (cut-of r)

r₁-mono : ∀ {d₁ d₂ d₃ e₁ e₂ e₃} {s : Tensor (d₁ ∷ d₂ ∷ d₃ ∷ [])} {t : Tensor (e₁ ∷ e₂ ∷ e₃ ∷ [])} →
          Restricts s t → r₁ t ≤ r₁ s
r₁-mono r = r₀-mono (restricts-swap r)

r₂-mono : ∀ {d₁ d₂ d₃ e₁ e₂ e₃} {s : Tensor (d₁ ∷ d₂ ∷ d₃ ∷ [])} {t : Tensor (e₁ ∷ e₂ ∷ e₃ ∷ [])} →
          Restricts s t → r₂ t ≤ r₂ s
r₂-mono r = r₀-mono (restricts-rot r)

F₃-mono : ∀ {d₁ d₂ d₃ e₁ e₂ e₃} {s : Tensor (d₁ ∷ d₂ ∷ d₃ ∷ [])} {t : Tensor (e₁ ∷ e₂ ∷ e₃ ∷ [])} →
          Restricts s t → F₃ t ≤ F₃ s
F₃-mono r = NP.*-mono-≤ (r₀-mono r) (NP.*-mono-≤ (r₁-mono r) (r₂-mono r))

------------------------------------------------------------------------
-- Rank depends only on the entries.

r₀-cong : ∀ {d₁ d₂ d₃} {u v : Tensor (d₁ ∷ d₂ ∷ d₃ ∷ [])} → (∀ x → u x ≡ v x) → r₀ u ≡ r₀ v
r₀-cong {d₁} {d₂} {d₃} {u} {v} p = rank-cong {X = flatten {d₁ ∷ []} {d₂ ∷ d₃ ∷ []} u} {Y = flatten {d₁ ∷ []} {d₂ ∷ d₃ ∷ []} v} (λ i j → p _)

------------------------------------------------------------------------
-- Symmetry: the leg permutations permute the three ranks.

-- Exchanging the legs inside the right side of the cut does not change the rank.
swap₁₂ : ∀ {d₁ d₂ d₃} → Tensor (d₁ ∷ d₂ ∷ d₃ ∷ []) → Tensor (d₁ ∷ d₃ ∷ d₂ ∷ [])
swap₁₂ t (a , c , b , tt) = t (a , b , c , tt)

private
  factor-swap₁₂ : ∀ {d₁ d₂ d₃ r} {u : Tensor (d₁ ∷ d₂ ∷ d₃ ∷ [])} → Factor {d₁ ∷ []} {d₂ ∷ d₃ ∷ []} r u →
                  Factor {d₁ ∷ []} {d₃ ∷ d₂ ∷ []} r (swap₁₂ u)
  factor-swap₁₂ F = factor (left F) (λ k (c , b , tt) → right F k (b , c , tt)) (λ { (a , c , b , tt) → equal F (a , b , c , tt) })

r₀-swap₁₂≤ : ∀ {d₁ d₂ d₃} (u : Tensor (d₁ ∷ d₂ ∷ d₃ ∷ [])) → r₀ (swap₁₂ u) ≤ r₀ u
r₀-swap₁₂≤ {d₁} {d₂} {d₃} u = rank-flatten-≤ {d₁ ∷ []} {d₃ ∷ d₂ ∷ []} (factor-swap₁₂ (factor-flatten {d₁ ∷ []} {d₂ ∷ d₃ ∷ []} u))

r₀-swap₁₂ : ∀ {d₁ d₂ d₃} (u : Tensor (d₁ ∷ d₂ ∷ d₃ ∷ [])) → r₀ (swap₁₂ u) ≡ r₀ u
r₀-swap₁₂ {d₁} {d₂} {d₃} u = NP.≤-antisym (r₀-swap₁₂≤ u)
  (NP.≤-trans (NP.≤-reflexive (sym (r₀-cong {u = swap₁₂ (swap₁₂ u)} {v = u} (λ x → refl)))) (r₀-swap₁₂≤ (swap₁₂ u)))

private
  module Ring = NS.+-*-Solver

F₃-swap : ∀ {d₁ d₂ d₃} (t : Tensor (d₁ ∷ d₂ ∷ d₃ ∷ [])) → F₃ (swap₀₁ t) ≡ F₃ t
F₃-swap t = trans (cong₂ (λ y z → r₁ t * (y * z)) (r₀-cong {u = swap₀₁ (swap₀₁ t)} {v = t} (λ x → refl))
                           (trans (r₀-cong {u = rot (swap₀₁ t)} {v = swap₁₂ (rot t)} (λ x → refl)) (r₀-swap₁₂ (rot t))))
                  (Ring.solve 3 (λ a b c → a Ring.:* (b Ring.:* c) Ring.:= b Ring.:* (a Ring.:* c)) refl (r₁ t) (r₀ t) (r₂ t))

F₃-rot : ∀ {d₁ d₂ d₃} (t : Tensor (d₁ ∷ d₂ ∷ d₃ ∷ [])) → F₃ (rot t) ≡ F₃ t
F₃-rot t = trans (cong₂ (λ y z → r₂ t * (y * z))
                        (trans (r₀-cong {u = swap₀₁ (rot t)} {v = swap₁₂ t} (λ x → refl)) (r₀-swap₁₂ t))
                        (trans (r₀-cong {u = rot (rot t)} {v = swap₁₂ (swap₀₁ t)} (λ x → refl)) (r₀-swap₁₂ (swap₀₁ t))))
                 (Ring.solve 3 (λ a b c → a Ring.:* (b Ring.:* c) Ring.:= b Ring.:* (c Ring.:* a)) refl (r₂ t) (r₀ t) (r₁ t))

------------------------------------------------------------------------
-- Multiplicativity on the legwise Kronecker product

private
  zl : ∀ {d e} → Zip N._*_ (d ∷ []) (e ∷ []) (d * e ∷ [])
  zl = leg end

  zr : ∀ {d₂ d₃ e₂ e₃} → Zip N._*_ (d₂ ∷ d₃ ∷ []) (e₂ ∷ e₃ ∷ []) (d₂ * e₂ ∷ d₃ * e₃ ∷ [])
  zr = leg (leg end)

r₀-K : ∀ {d₁ d₂ d₃ e₁ e₂ e₃} (s : Tensor (d₁ ∷ d₂ ∷ d₃ ∷ [])) (t : Tensor (e₁ ∷ e₂ ∷ e₃ ∷ [])) →
       r₀ (K (d₁ V.∷ d₂ V.∷ d₃ V.∷ V.[]) (e₁ V.∷ e₂ V.∷ e₃ V.∷ V.[]) s t) ≡ r₀ s * r₀ t
r₀-K {d₁} {d₂} {d₃} {e₁} {e₂} {e₃} s t =
  trans (r₀-cong {u = K (d₁ V.∷ d₂ V.∷ d₃ V.∷ V.[]) (e₁ V.∷ e₂ V.∷ e₃ V.∷ V.[]) s t}
                 {v = kronCut {d₁ ∷ []} {d₂ ∷ d₃ ∷ []} {e₁ ∷ []} {e₂ ∷ e₃ ∷ []} zl zr s t} (λ x → refl))
        (rank-flatten-kronCut-≡ {d₁ ∷ []} {d₂ ∷ d₃ ∷ []} {e₁ ∷ []} {e₂ ∷ e₃ ∷ []} zl zr s t)

------------------------------------------------------------------------
-- Normalization

-- A 1×1×1 tensor with entry 1 has all flattening ranks 1.
r₀-one : ∀ (t : Tensor (1 ∷ 1 ∷ 1 ∷ [])) → t (zero , zero , zero , tt) ≡ 𝟙 → r₀ t ≡ 1
r₀-one t h = trans (rank-cong {X = flatten {1 ∷ []} {1 ∷ 1 ∷ []} t} {Y = Id 1} (λ { zero zero → h })) (rank-identity 1)

F₃-one : ∀ (t : Tensor (1 ∷ 1 ∷ 1 ∷ [])) → t (zero , zero , zero , tt) ≡ 𝟙 → F₃ t ≡ 1
F₃-one t h = trans (cong₂ _*_ (r₀-one t h) (cong₂ _*_ (r₀-one (swap₀₁ t) h) (r₀-one (rot t) h))) refl

Δ-one : Δ 2 1 (zero , zero , zero , tt) ≡ 𝟙
Δ-one = trans (CommutativeRing.+-identityʳ Field _) (trans (CommutativeRing.*-identityˡ Field _) (trans (CommutativeRing.*-identityˡ Field _) (CommutativeRing.*-identityˡ Field _)))

------------------------------------------------------------------------
-- The spectrum and its symmetry

-- Each spectrum below is a pullback of matrix rank, or a product of such pullbacks.

-- The flattening of the first leg against the others is a map to matrices.
matrix : Obj 3 → Mat
matrix (d₁ V.∷ d₂ V.∷ d₃ V.∷ V.[] , t) = size (d₁ ∷ []) , size (d₂ ∷ d₃ ∷ []) , flatten {d₁ ∷ []} {d₂ ∷ d₃ ∷ []} t

private
  module T = RestrictionAlgebra (tensorAlgebra 2)

  matrix-mono : ∀ x y → x T.≲ y → ρ (matrix x) ≤ ρ (matrix y)
  matrix-mono (_ V.∷ _ V.∷ _ V.∷ V.[] , _) (_ V.∷ _ V.∷ _ V.∷ V.[] , _) r = r₀-mono r

  matrix-⊠ : ∀ x y → ρ (matrix (x T.⊠ y)) ≡ ρ (matrix x ⊠ matrix y)
  matrix-⊠ x@(_ V.∷ _ V.∷ _ V.∷ V.[] , s) y@(_ V.∷ _ V.∷ _ V.∷ V.[] , t) = trans (r₀-K s t) (sym (ρ-* (matrix x) (matrix y)))

  matrix-one : ρ (matrix T.⟨ 1 ⟩) ≡ ρ (identity 1)
  matrix-one = trans (r₀-one (Δ 2 1) Δ-one) (sym (rank-identity 1))

flattenᴬ : AlgebraMap (tensorAlgebra 2) matrixAlgebra
flattenᴬ = record
  { φ      = matrix
  ; φ-mono = λ {x} {y} r → ρ-≲ (matrix x) (matrix y) (matrix-mono x y r)
  ; φ-⊠    = record
    { φ-ε = ≈ρ {matrix T.⟨ 1 ⟩} {identity 1} matrix-one
    ; φ-∙ = λ x y → ≈ρ {matrix (x T.⊠ y)} {matrix x ⊠ matrix y} (matrix-⊠ x y)
    }
  }

-- The rank of one leg against the others: r₀, r₁ and r₂ on objects (leg dimensions, tensor).
rank₀ rank₁ rank₂ : Spectrum (tensorAlgebra 2) ℕ-monoid
rank₀ = pullback flattenᴬ rankSpectrum
rank₁ = pullback swapᴬ rank₀
rank₂ = pullback rotᴬ rank₀

open Product {ℕ-monoid} NP.[m*n]*[o*p]≡[m*o]*[n*p] using (_⊗ˢ_)

flatteningRankProduct : Spectrum (tensorAlgebra 2) ℕ-monoid
flatteningRankProduct = rank₀ ⊗ˢ (rank₁ ⊗ˢ rank₂)

-- F₃ on objects.
F-obj : Σ (Vec ℕ 3) (λ v → Tensor (toList v)) → ℕ
F-obj = Spectrum.F flatteningRankProduct

r₁-K : ∀ {d₁ d₂ d₃ e₁ e₂ e₃} (s : Tensor (d₁ ∷ d₂ ∷ d₃ ∷ [])) (t : Tensor (e₁ ∷ e₂ ∷ e₃ ∷ [])) →
       r₁ (K (d₁ V.∷ d₂ V.∷ d₃ V.∷ V.[]) (e₁ V.∷ e₂ V.∷ e₃ V.∷ V.[]) s t) ≡ r₁ s * r₁ t
r₁-K {d₁} {d₂} {d₃} {e₁} {e₂} {e₃} s t = Spectrum.F-mul rank₁ (d₁ V.∷ d₂ V.∷ d₃ V.∷ V.[] , s) (e₁ V.∷ e₂ V.∷ e₃ V.∷ V.[] , t)

r₂-K : ∀ {d₁ d₂ d₃ e₁ e₂ e₃} (s : Tensor (d₁ ∷ d₂ ∷ d₃ ∷ [])) (t : Tensor (e₁ ∷ e₂ ∷ e₃ ∷ [])) →
       r₂ (K (d₁ V.∷ d₂ V.∷ d₃ V.∷ V.[]) (e₁ V.∷ e₂ V.∷ e₃ V.∷ V.[]) s t) ≡ r₂ s * r₂ t
r₂-K {d₁} {d₂} {d₃} {e₁} {e₂} {e₃} s t = Spectrum.F-mul rank₂ (d₁ V.∷ d₂ V.∷ d₃ V.∷ V.[] , s) (e₁ V.∷ e₂ V.∷ e₃ V.∷ V.[] , t)

F₃-K : ∀ {d₁ d₂ d₃ e₁ e₂ e₃} (s : Tensor (d₁ ∷ d₂ ∷ d₃ ∷ [])) (t : Tensor (e₁ ∷ e₂ ∷ e₃ ∷ [])) →
       F₃ (K (d₁ V.∷ d₂ V.∷ d₃ V.∷ V.[]) (e₁ V.∷ e₂ V.∷ e₃ V.∷ V.[]) s t) ≡ F₃ s * F₃ t
F₃-K {d₁} {d₂} {d₃} {e₁} {e₂} {e₃} s t = Spectrum.F-mul flatteningRankProduct (d₁ V.∷ d₂ V.∷ d₃ V.∷ V.[] , s) (e₁ V.∷ e₂ V.∷ e₃ V.∷ V.[] , t)

private
  inv′ : ∀ {x} → ¬ (x ≡ 𝟘) → Σ (Fin q) (λ y → x ⊗ y ≡ 𝟙)
  inv′ {x} h = inverse x h

open import Tensor.SymmetricSpectrum Field _≟_ inv′ using (SymmetricSpectrum)

flatteningRankProduct-symmetric : SymmetricSpectrum flatteningRankProduct
flatteningRankProduct-symmetric = record
  { swap-≤ = λ t → NP.≤-reflexive (F₃-swap t)
  ; rot-≤  = λ t → NP.≤-reflexive (F₃-rot t)
  }
