{-# OPTIONS --safe --without-K #-}
-- Block-wise spans of the greedy flush.
--
-- Setting (Chen–Yuan, arXiv:2611.28474v2, Lemma 3.4, as reported; cf. Arithmetic.RelativeFactorization). Linear maps
-- Mᵢ : V → A, i : Fin n, with rows (qᵢₛ, zᵢₛ, Pᵢₛ), s < rᵢ, and a relative factorization
--     Mᵢ v = Σₛ qᵢₛ(v)·Pᵢₛ + e(v),   e(v) ∈ Span{ M_j x : j < i }.
-- The greedy run (Arithmetic.GreedyIterate) ends with a biorthogonal system (qᵢₛ, wᵢₛ) for each block, with wᵢₛ in the span of
-- the first rᵢ columns u₀,…,u_{rᵢ−1}.
--
-- Result (`flushed-spans`). Every Mᵢ v lies in the span of the flushed columns { Mⱼ u_t : t < rⱼ }.
-- Proof, by strong induction on i. Evaluating the factorization at the dual vector wᵢₛ gives Mᵢ wᵢₛ = Pᵢₛ + e (`col-at`,
-- because qᵢₛ′(wᵢₛ) = δ). So Pᵢₛ = Mᵢ wᵢₛ − e. Here Mᵢ wᵢₛ ∈ Span{ Mᵢ u_t : t < rᵢ } by linearity, and e is in the
-- span of the flushed columns of earlier blocks by induction. Hence every Pᵢₛ is in the span, and so is Mᵢ v.
-- No rank count and no counting of field elements is used here: the size hypothesis enters only in the greedy run.
--
-- Invertibility (`columns-complete`). If the functionals of a block separate points (for the b coordinate functionals
-- of K^b, qₛ x = qₛ y for all s implies x = y) and the block has rᵢ rows, the b columns it used span V.
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Module.Bundles using (LeftModule)
open import Level using (0ℓ; _⊔_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.Definitions using (Decidable)
open import Relation.Nullary.Negation using (¬_)

module Arithmetic.GreedyFlushSpan {c ℓ ℓm ℓa} (R : CommutativeRing c ℓ)
  (V : LeftModule (CommutativeRing.ring R) 0ℓ ℓm)
  (A : LeftModule (CommutativeRing.ring R) 0ℓ ℓa)
  (let module K = CommutativeRing R)
  (_≟_ : Decidable K._≈_)
  (inv : ∀ {x} → ¬ (x K.≈ K.0#) → Σ K.Carrier λ y → x K.* y K.≈ K.1#)
  (1≢0 : ¬ (K.1# K.≈ K.0#))
  (S : Set) (ι : S → K.Carrier) where

open CommutativeRing R renaming (setoid to Ksetoid)
open LeftModule V renaming (Carrierᴹ to Vec)
private module Am = LeftModule A
open import Data.Nat.Base using (ℕ; _<_)
open import Data.Fin.Base using (Fin; toℕ)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All as All
open import Relation.Binary.PropositionalEquality as ≡ using (_≡_)
open import Arithmetic.BiorthogonalExtension R V inv
import Arithmetic.FlushState R V inv as FV
import Arithmetic.FlushState R A inv as FA
import Arithmetic.FlushSpan R V inv as FS
import Arithmetic.GreedyIterate R V _≟_ inv 1≢0 S ι Am.Carrierᴹ as GI
open GI using (Row; fn; shape; Blocks; Mem; canon)

-- Σ qₛ(v)·Pₛ over the rows of a list of pairs (q, P).
sumC : List (Fun × Am.Carrierᴹ) → Vec → Am.Carrierᴹ
sumC [] v = Am.0ᴹ
sumC ((q , P) ∷ L) v = q v Am.*ₗ P Am.+ᴹ sumC L v

-- The same over rows (q, w, P).
sumR : List Row → Vec → Am.Carrierᴹ
sumR [] v = Am.0ᴹ
sumR ((q , _ , P) ∷ T) v = q v Am.*ₗ P Am.+ᴹ sumR T v

sumR-shape : ∀ T v → sumR T v ≡ sumC (shape T) v
sumR-shape [] v = ≡.refl
sumR-shape ((q , _ , P) ∷ T) v = ≡.cong (q v Am.*ₗ P Am.+ᴹ_) (sumR-shape T v)

-- The functionals of a list of rows against the pairs of `fn`.
fn-All : ∀ {a} {Q : Fun → Vec → Set a} T → All (λ p → Q (proj₁ p) (proj₂ p)) (fn T) →
         All (λ t → Q (proj₁ t) (proj₁ (proj₂ t))) T
fn-All [] [] = []
fn-All (_ ∷ T) (e ∷ es) = e ∷ fn-All T es

sumR-vanish : ∀ {w} T → All (λ t → proj₁ t w ≈ 0#) T → sumR T w Am.≈ᴹ Am.0ᴹ
sumR-vanish [] [] = Am.≈ᴹ-refl
sumR-vanish ((q , _ , P) ∷ T) (e ∷ es) =
  Am.≈ᴹ-trans (Am.+ᴹ-cong (Am.≈ᴹ-trans (Am.*ₗ-cong e Am.≈ᴹ-refl) (Am.*ₗ-zeroˡ P)) (sumR-vanish T es))
              (Am.+ᴹ-identityˡ Am.0ᴹ)

-- Adding a row whose functional vanishes on the dual vectors of T keeps the identities sumR T w = P.
shift-col : ∀ {q w P} (T₀ T : List Row) → All (λ t → q (proj₁ (proj₂ t)) ≈ 0#) T →
            All (λ t → sumR T₀ (proj₁ (proj₂ t)) Am.≈ᴹ proj₂ (proj₂ t)) T →
            All (λ t → sumR ((q , w , P) ∷ T₀) (proj₁ (proj₂ t)) Am.≈ᴹ proj₂ (proj₂ t)) T
shift-col T₀ [] [] [] = []
shift-col {q} {w} {P} T₀ ((_ , z , _) ∷ T) (e ∷ es) (h ∷ hs) =
  Am.≈ᴹ-trans (Am.+ᴹ-cong (Am.≈ᴹ-trans (Am.*ₗ-cong e Am.≈ᴹ-refl) (Am.*ₗ-zeroˡ P)) h) (Am.+ᴹ-identityˡ _) ∷
  shift-col {q} {w} {P} T₀ T es hs

-- Evaluating Σ q_t(·) P_t at the dual vector of any row returns its payload.
col-at : ∀ T → Bio (fn T) → All (λ t → sumR T (proj₁ (proj₂ t)) Am.≈ᴹ proj₂ (proj₂ t)) T
col-at [] nil = []
col-at ((q , w , P) ∷ T) (cons b qw cross) = head ∷ shift-col {q} {w} {P} T T (All.map proj₁ cross′) (col-at T b)
  where
    cross′ : All (λ t → q (proj₁ (proj₂ t)) ≈ 0# × proj₁ t w ≈ 0#) T
    cross′ = fn-All {Q = λ f v → q v ≈ 0# × f w ≈ 0#} T cross
    head : q w Am.*ₗ P Am.+ᴹ sumR T w Am.≈ᴹ P
    head = Am.≈ᴹ-trans (Am.+ᴹ-cong (Am.≈ᴹ-trans (Am.*ₗ-cong qw Am.≈ᴹ-refl) (Am.*ₗ-identityˡ P))
                                    (sumR-vanish T (All.map proj₂ cross′)))
                       (Am.+ᴹ-identityʳ P)
