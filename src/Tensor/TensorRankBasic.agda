{-# OPTIONS --safe --without-K #-}
-- Elementary laws of tensor rank (the minimal number of rank-one terms).
--
-- `Tensor.Decomposition.Exact T r` says that T is a sum of r pure tensors u₁ ⊗ … ⊗ uₙ.
-- Rank ≤ r is this statement; rank = r adds minimality (`RankIs`).  Over a commutative
-- semiring the following laws hold.  They are the axioms (i)–(v) that make rank an
-- admissible observation in the sense of Strassen's asymptotic spectrum, except that
-- (ii) uses the legwise Kronecker product and (iii) is given for the swap of the
-- first two legs, which generates all leg permutations.
--
--   (i)   `add-rank`    rank (S + T) ≤ rank S + rank T      (same shape, pointwise sum)
--   (ii)  `kron-rank`   rank (S ⊠ T) ≤ rank S · rank T      (Kronecker product, leg by leg)
--   (iii) `swap-rank`   rank (swap₁₂ T) ≤ rank T            (hence equal, `swap-rank-⇔`)
--   (iv)  `scale-rank`  rank (α·T) ≤ rank T                 (equal when α is invertible)
--   (v)   `bound-rank`  rank T ≤ ∏ ds for T of shape d ∷ ds (≤ ∏ of the other legs)
--
-- Proofs.  (i) concatenate the decompositions (`Tensor.Decomposition.append-law`).
-- (ii) pair the terms leg by leg (`Tensor.Legwise.Ops.product-law`).  (iii) swapping the
-- first two vectors of each term and commutativity of *.  (iv) scale the first vector of
-- each term and distribute * over the sum.  (v) induction on the shape: decompose each
-- slice T(·,k,·) by induction and tag its terms with the unit vector e_k on the second
-- leg; summing over k recovers T by `delta-left`.
--
-- Zero has rank 0 (`zero-rank`).  Examples ⟨2⟩ and W (upper bounds): `Tensor.TensorRankBasicExample`.
-- Reference: V. Strassen, The asymptotic spectrum of tensors, J. reine angew. Math. 384
-- (1988), 102–152, https://doi.org/10.1515/crll.1988.384.102 ; definition of tensor rank
-- as in J. M. Landsberg, Tensors: Geometry and Applications, AMS 2012, §2.4.
-- Lower bounds (rank ≥ r) are not proved here.
open import Algebra.Bundles using (CommutativeSemiring)
module Tensor.TensorRankBasic {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R hiding (zero)
open import Tensor.Finite R
open import Tensor.Decomposition R
open Exact
open import Tensor.Legwise using (Zip; module Ops)
open Ops R using (kron; pair; product-law)
open import Data.Nat.Base as N using (ℕ; _≤_)
open import Data.List.Base using (List; []; _∷_)
open import Data.Fin.Base using (Fin) renaming (zero to fz)
open import Data.Product.Base using (_×_; _,_)
open import Data.Unit.Base using (tt)
open import Level using (_⊔_)
open import Algebra.Properties.CommutativeSemigroup *-commutativeSemigroup using (x∙yz≈y∙xz)
open import Relation.Binary.Reasoning.Setoid setoid

-- Rank is exactly r.
RankIs : ∀ {ds} → Tensor ds → ℕ → Set (c ⊔ ℓ)
RankIs T r = Exact T r × (∀ s → Exact T s → r ≤ s)

-- Exactness respects equality of tensors.
exact-cong : ∀ {ds r} {S T : Tensor ds} → S ≈ᵗ T → Exact S r → Exact T r
exact-cong e (exact f p) = exact f (λ i → trans (p i) (e i))

zero-rank : ∀ ds → Exact (λ (_ : Index ds) → 0#) 0
zero-rank ds = exact (λ ()) (λ i → sum-zero 0)

------------------------------------------------------------------------
-- (i) addition

infixl 6 _+ᵗ_
_+ᵗ_ : ∀ {ds} → Tensor ds → Tensor ds → Tensor ds
(S +ᵗ T) i = S i + T i

add-rank : ∀ {ds r s} {S T : Tensor ds} → Exact S r → Exact T s → Exact (S +ᵗ T) (r N.+ s)
add-rank (exact f p) (exact g q) = exact (append f g) λ i →
  trans (append-law f g i) (+-cong (p i) (q i))

------------------------------------------------------------------------
-- (ii) Kronecker product

kron-rank : ∀ {ds es fs r s} {S : Tensor ds} {T : Tensor es} (z : Zip N._*_ ds es fs) →
  Exact S r → Exact T s → Exact (kron z S T) (r N.* s)
kron-rank z (exact f p) (exact g q) = exact (flatten λ i j → pair z (f i) (g j)) λ x →
  trans (product-law z f g x) (*-cong (p _) (q _))

------------------------------------------------------------------------
-- (iii) swapping the first two legs

swap₁₂ : ∀ {d e ds} → Tensor (d ∷ e ∷ ds) → Tensor (e ∷ d ∷ ds)
swap₁₂ T (j , i , is) = T (i , j , is)

private
  swapP : ∀ {d e ds} → Pure (d ∷ e ∷ ds) → Pure (e ∷ d ∷ ds)
  swapP (u ∷ v ∷ us) = v ∷ u ∷ us

  swapP-value : ∀ {d e ds} (p : Pure (d ∷ e ∷ ds)) j i is →
    value (swapP p) (j , i , is) ≈ value p (i , j , is)
  swapP-value (u ∷ v ∷ us) j i is = x∙yz≈y∙xz _ _ _

swap-rank : ∀ {d e ds r} {T : Tensor (d ∷ e ∷ ds)} → Exact T r → Exact (swap₁₂ T) r
swap-rank (exact f p) = exact (λ m → swapP (f m)) λ { (j , i , is) →
  trans (sum-cong-≋ λ m → swapP-value (f m) j i is) (p (i , j , is)) }

swap-rank-⇔ : ∀ {d e ds r} {T : Tensor (d ∷ e ∷ ds)} → Exact (swap₁₂ T) r → Exact T r
swap-rank-⇔ {T = T} s = exact-cong (λ _ → refl) (swap-rank s)

------------------------------------------------------------------------
-- (iv) scaling

infixr 7 _•_
_•_ : ∀ {ds} → Carrier → Tensor ds → Tensor ds
(α • T) i = α * T i

private
  scaleP : ∀ {d ds} → Carrier → Pure (d ∷ ds) → Pure (d ∷ ds)
  scaleP α (u ∷ us) = (λ i → α * u i) ∷ us

  scaleP-value : ∀ {d ds} α (p : Pure (d ∷ ds)) i is →
    value (scaleP α p) (i , is) ≈ α * value p (i , is)
  scaleP-value α (u ∷ us) i is = *-assoc _ _ _

scale-rank : ∀ {d ds r} α {T : Tensor (d ∷ ds)} → Exact T r → Exact (α • T) r
scale-rank {d} α (exact f p) = exact (λ m → scaleP α (f m)) λ { (i , is) →
  trans (sum-cong-≋ λ m → scaleP-value α (f m) i is)
    (trans (sym (*-distribˡ-sum {_} α (λ m → value (f m) (i , is)))) (*-cong refl (p (i , is)))) }

-- An invertible scalar does not change the rank.
scale-inv-rank : ∀ {d ds r} α β {T : Tensor (d ∷ ds)} → β * α ≈ 1# →
  Exact (α • T) r → Exact T r
scale-inv-rank α β e s = exact-cong (λ i → trans (sym (*-assoc β α _)) (trans (*-cong e refl) (*-identityˡ _)))
  (scale-rank β s)

------------------------------------------------------------------------
-- (v) the rank is at most the number of entries of a slice

size : Shape → ℕ
size []       = 1
size (e ∷ ds) = e N.* size ds

private
  -- Tag a term on the leg after the first by the unit vector e_k.
  tag : ∀ {d e ds} → Fin e → Pure (d ∷ ds) → Pure (d ∷ e ∷ ds)
  tag k (u ∷ us) = u ∷ (λ l → I l k) ∷ us

  tag-value : ∀ {d e ds} (k : Fin e) (p : Pure (d ∷ ds)) i l is →
    value (tag k p) (i , l , is) ≈ I l k * value p (i , is)
  tag-value k (u ∷ us) i l is = x∙yz≈y∙xz _ _ _

bound-rank : ∀ {d} ds (T : Tensor (d ∷ ds)) → Exact T (size ds)
bound-rank [] T = exact (λ _ → (λ i → T (i , tt)) ∷ []) λ { (i , tt) →
  trans (+-identityʳ _) (*-identityʳ _) }
bound-rank {d} (e ∷ ds) T = exact (flatten g) λ { (i , l , is) →
  begin
    eval (flatten g) (i , l , is)
      ≈⟨ flatten-law g (i , l , is) ⟩
    sum (λ k → eval (g k) (i , l , is))
      ≈⟨ sum-cong-≋ (λ k → trans (sum-cong-≋ λ m → tag-value k (f k m) i l is)
           (trans (sym (*-distribˡ-sum (I l k) (λ m → value (f k m) (i , is))))
             (*-cong refl (sound (ih k) (i , is))))) ⟩
    sum (λ k → I l k * T (i , k , is))
      ≈⟨ delta-left l (λ k → T (i , k , is)) ⟩
    T (i , l , is) ∎ }
  where
  ih : ∀ k → Exact (λ { (i , is) → T (i , k , is) }) (size ds)
  ih k = bound-rank ds (λ { (i , is) → T (i , k , is) })
  f : ∀ k → Fin (size ds) → Pure (d ∷ ds)
  f k = terms (ih k)
  g : Fin e → Fin (size ds) → Pure (d ∷ e ∷ ds)
  g k m = tag k (f k m)
