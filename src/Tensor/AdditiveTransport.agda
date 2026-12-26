{-# OPTIONS --safe --without-K #-}
-- Additivity of an additive spectrum is inherited along the appended-leg map φ.
--
-- Setting.  φ appends a leg of dimension 1 (`Tensor.FreeWireGroupingConcrete.φ`), ⊕ is the
-- block-diagonal direct sum (`Tensor.RestrictionAdditive`), and ⟨2⟩ is the diagonal tensor of
-- dimension 2.  For tensors S, T with k+1 legs, in the restriction preorder x ≲ y
-- (x is a restriction of y):
--   `φ-⊕ᵃ`   φ(S ⊕ T) ≲ φS ⊕ φT       the matrix [1 1] on the new leg, the identity on the others;
--   `⊕-double`  X ⊕ X ≲ X ⊠ ⟨2⟩       X ⊠ ⟨2⟩ restricts to Σ_{c<2} act(A_c) X with A_0 = left,
--                                      A_1 = right (`Arithmetic.CopyRestriction.copy-restricts`);
--   `φ-⊕ᵇ`   φS ⊕ φT ≲ φ(S ⊕ T) ⊠ ⟨2⟩  from S ≲ S ⊕ T and T ≲ S ⊕ T (`Tensor.DirectSumProjection`),
--                                      monotonicity of φ and ⊕, and `⊕-double`.
-- Consequence (`Transport.φ-additive`).  Let F be an `AdditiveSpectrum` on tensors with k+2 legs
-- with F⟨2⟩ = 1.  Then
--   F(φ(S ⊕ T)) = F(φS) +ᵥ F(φT).
-- Proof: F(φ(S⊕T)) ≤ F(φS ⊕ φT) = F(φS) +ᵥ F(φT) by `φ-⊕ᵃ`, and
-- F(φS) +ᵥ F(φT) = F(φS ⊕ φT) ≤ F(φ(S⊕T) ⊠ ⟨2⟩) = F(φ(S⊕T))·F⟨2⟩ = F(φ(S⊕T)) by `φ-⊕ᵇ`.
-- The proof uses antisymmetry of ≤ᵥ and F⟨2⟩ = 1 only.  No law relating +ᵥ to the order or to
-- · is needed, so the statement holds for every additive spectrum, in particular for values in ℕ
-- with +ᵥ = + (a point with F⟨m+1⟩ = m+1, cf. `F-unit-count`).
-- Not covered: the same statement for the grouping map γ (merging the last two legs).  It is not
-- needed to pull F back along φ.  By `Tensor.FreeWireGroupingConcrete.F-grouping`, F = (F∘φ)∘γ.
-- Source: the additivity step of Lemma 3.8 in Chen–Yuan, arXiv:2611.28474v2 (statement numbers
-- not re-verified); direct sums and spectral points: Strassen, J. reine angew. Math. 384 (1988),
-- doi:10.1515/crll.1988.384.102.
open import Algebra.Bundles using (CommutativeSemiring)
open import Level using () renaming (zero to lzero)
module Tensor.AdditiveTransport (R : CommutativeSemiring lzero lzero) where

open CommutativeSemiring R hiding (zero)
open import Data.Nat.Base as N using (ℕ; zero; suc) renaming (_+_ to _+ₙ_; _*_ to _×ₙ_)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Vec.Base using (Vec; []; _∷_; toList; replicate; zipWith)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality as E using (_≡_; cong; subst)
open import Relation.Binary.Reasoning.Setoid setoid
open import Tensor.Finite R
open import Matrix.Base semiring using (·-identityˡ)
open import Tensor.Legwise using (Zip; end; leg)
open Tensor.Legwise.Ops R using (direct; left; right)
open import Tensor.Restriction R using (Restricts; restricts; restricts-trans; restricts-refl; restricts-congʳ)
open import Arithmetic.CopyRestriction R using (Family; []; _∷_; at; copies; copy-restricts)
open import Arithmetic.LegZip using (zipV)
open import Arithmetic.TensorKronLaws R using (K; restricts-K-comm)
open import Arithmetic.KroneckerMaps R using (restricts-kron)
open import Tensor.RestrictionSpectrum using (OrderedMonoid)
open import Tensor.RestrictionAlgebraConcrete R using (Obj; Δ)
open import Tensor.RestrictionAdditive R using (_⊕_; ⊕-mono; AdditiveSpectrum; tensorAdditiveAlgebra; AdditiveRestrictionAlgebra)
open import Tensor.DirectSumRestriction R using (hd; act-+ᵗ)
open import Tensor.DirectSumProjection R using (restricts-⊕-left; restricts-⊕-right)
open import Tensor.FreeWireGroupingConcrete R using (φ; φT; snoc1; ix; φT-ix; φ-restricts; bridge)

------------------------------------------------------------------------
-- (a) φ(S ⊕ T) ≲ φS ⊕ φT

private
  -- `Tensor.FreeWireGroupingConcrete.snocM`, `act-snoc` (private there): the maps of φ.
  snocM : ∀ {n} (v w : Vec ℕ n) → Maps (toList w) (toList v) → Maps (toList (snoc1 w)) (toList (snoc1 v))
  snocM []      []      []       = I {1} ∷ []
  snocM (d ∷ v) (e ∷ w) (A ∷ As) = A ∷ snocM v w As

  act-snoc : ∀ {n} (v w : Vec ℕ n) (As : Maps (toList w) (toList v)) (X : Tensor (toList v)) x →
    act (snocM v w As) (φT v X) x ≈ act As X (ix w x)
  act-snoc []      []      []        X (j , _)  = delta-left j (λ _ → X _)
  act-snoc (d ∷ v) (e ∷ w) (A ∷ As) X (j , js) =
    sum-cong-≋ (λ i → *-cong refl (act-snoc v w As (tail-at X i) js))

  -- The row vector [1 1].
  one2 : Matrix 1 2
  one2 _ _ = 1#

  one2-left : (one2 · hd (left (leg {d = 1} {e = 1} end))) ≋ I {1}
  one2-left zero zero = trans (+-cong (*-identityˡ 1#) (trans (+-identityʳ _) (*-identityˡ 0#))) (+-identityʳ 1#)

  one2-right : (one2 · hd (right (leg {d = 1} {e = 1} end))) ≋ I {1}
  one2-right zero zero = trans (+-cong (*-identityˡ 0#) (trans (+-identityʳ _) (*-identityˡ 1#))) (+-identityˡ 1#)

-- [1 1] on the new leg and the identity on the others.
Asum : ∀ {n} (v w : Vec ℕ n) →
  Maps (toList (snoc1 (zipWith _+ₙ_ v w))) (toList (zipWith _+ₙ_ (snoc1 v) (snoc1 w)))
Asum []      []      = one2 ∷ []
Asum (d ∷ v) (e ∷ w) = I ∷ Asum v w

private
  Asum-left : ∀ {n} (v w : Vec ℕ n) →
    (Asum v w ⊙ left (zipV _+ₙ_ (snoc1 v) (snoc1 w))) ≋ᵐ snocM v (zipWith _+ₙ_ v w) (left (zipV _+ₙ_ v w))
  Asum-left []      []      = one2-left ∷ []
  Asum-left (d ∷ v) (e ∷ w) = ·-identityˡ _ ∷ Asum-left v w

  Asum-right : ∀ {n} (v w : Vec ℕ n) →
    (Asum v w ⊙ right (zipV _+ₙ_ (snoc1 v) (snoc1 w))) ≋ᵐ snocM w (zipWith _+ₙ_ v w) (right (zipV _+ₙ_ v w))
  Asum-right []      []      = one2-right ∷ []
  Asum-right (d ∷ v) (e ∷ w) = ·-identityˡ _ ∷ Asum-right v w

-- φ(S ⊕ T) ≲ φS ⊕ φT.
φ-⊕ᵃ : ∀ k (X Y : Obj (suc k)) → Restricts (proj₂ (φ k X ⊕ φ k Y)) (proj₂ (φ k (X ⊕ Y)))
φ-⊕ᵃ k (v , S) (w , T) = restricts (Asum v w) λ x → begin
  act A (direct z′ P Q) x
    ≈⟨ act-+ᵗ A (act (left z′) P) (act (right z′) Q) x ⟩
  act A (act (left z′) P) x + act A (act (right z′) Q) x
    ≈⟨ +-cong (sym (act-comp A (left z′) P x)) (sym (act-comp A (right z′) Q x)) ⟩
  act (A ⊙ left z′) P x + act (A ⊙ right z′) Q x
    ≈⟨ +-cong (act-cong {As = A ⊙ left z′} (Asum-left v w) (λ _ → refl) x)
              (act-cong {As = A ⊙ right z′} (Asum-right v w) (λ _ → refl) x) ⟩
  act (snocM v u (left zv)) P x + act (snocM w u (right zv)) Q x
    ≈⟨ +-cong (act-snoc v u (left zv) S x) (act-snoc w u (right zv) T x) ⟩
  direct zv S T (ix u x)
    ≈⟨ reflexive (E.sym (φT-ix u (direct zv S T) x)) ⟩
  φT u (direct zv S T) x ∎
  where
  u = zipWith _+ₙ_ v w
  zv = zipV _+ₙ_ v w
  z′ = zipV _+ₙ_ (snoc1 v) (snoc1 w)
  A = Asum v w
  P = φT v S
  Q = φT w T

------------------------------------------------------------------------
-- X ⊕ X ≲ X ⊠ ⟨2⟩

-- The two embeddings of X into X ⊕ X as a family indexed by Fin 2.
famLR : ∀ {ds fs} → Zip _+ₙ_ ds ds fs → Family 2 fs ds
famLR end = []
famLR (leg {d = d} z) =
  (λ { zero → hd (left (leg {d = d} {e = d} z)) ; (suc _) → hd (right (leg {d = d} {e = d} z)) }) ∷ famLR z

at-left : ∀ {ds fs} (z : Zip _+ₙ_ ds ds fs) → at (famLR z) zero ≡ left z
at-left end = E.refl
at-left (leg {d = d} z) = cong (λ (M : Maps _ _) → hd (left (leg {d = d} {e = d} z)) ∷ M) (at-left z)

at-right : ∀ {ds fs} (z : Zip _+ₙ_ ds ds fs) → at (famLR z) (suc zero) ≡ right z
at-right end = E.refl
at-right (leg {d = d} z) = cong (λ (M : Maps _ _) → hd (right (leg {d = d} {e = d} z)) ∷ M) (at-right z)

⊕-double : ∀ k (X : Obj (suc k)) →
  Restricts (K (proj₁ X) (replicate (suc k) 2) (proj₂ X) (Δ k 2)) (proj₂ (X ⊕ X))
⊕-double k (v , T) =
  restricts-trans (restricts-K-comm v rep T (Δ k 2))
    (restricts-trans (restricts-kron (zipV _×ₙ_ rep v) (copies 2 (toList v)) (bridge k 2 v) (restricts-refl T))
      (restricts-congʳ sum2 (copy-restricts (famLR (zipV _+ₙ_ v v)) T)))
  where
  rep = replicate (suc k) 2
  z = zipV _+ₙ_ v v
  sum2 : ∀ x → sum {2} (λ c → act (at (famLR z) c) T x) ≈ direct z T T x
  sum2 x = trans (+-cong refl (+-identityʳ _))
    (+-cong (reflexive (cong (λ M → act M T x) (at-left z))) (reflexive (cong (λ M → act M T x) (at-right z))))

------------------------------------------------------------------------
-- (b) φS ⊕ φT ≲ φ(S ⊕ T) ⊠ ⟨2⟩

φ-⊕ᵇ : ∀ k (X Y : Obj (suc k)) →
  Restricts (K (proj₁ (φ k (X ⊕ Y))) (replicate (suc (suc k)) 2) (proj₂ (φ k (X ⊕ Y))) (Δ (suc k) 2))
            (proj₂ (φ k X ⊕ φ k Y))
φ-⊕ᵇ k (d ∷ v , S) (e ∷ w , T) =
  restricts-trans (⊕-double (suc k) (φ k ((d ∷ v , S) ⊕ (e ∷ w , T))))
    (⊕-mono {x = φ k (d ∷ v , S)} {x′ = φ k ((d ∷ v , S) ⊕ (e ∷ w , T))}
            {y = φ k (e ∷ w , T)} {y′ = φ k ((d ∷ v , S) ⊕ (e ∷ w , T))}
      (φ-restricts (zipWith _+ₙ_ (d ∷ v) (e ∷ w)) (d ∷ v) (restricts-⊕-left (zipV _+ₙ_ v w) S T))
      (φ-restricts (zipWith _+ₙ_ (d ∷ v) (e ∷ w)) (e ∷ w) (restricts-⊕-right (zipV _+ₙ_ v w) S T)))

------------------------------------------------------------------------
-- Additivity of F∘φ

module Transport (k : ℕ) (M : OrderedMonoid) (A : AdditiveSpectrum (tensorAdditiveAlgebra (suc k)) M) where
  open OrderedMonoid M renaming (_·_ to _∙_)
  open AdditiveSpectrum A
  open AdditiveRestrictionAlgebra (tensorAdditiveAlgebra (suc k)) using (⟨_⟩; _⊠_)

  -- F∘φ is additive when F⟨2⟩ = 1.
  φ-additive : F ⟨ 2 ⟩ ≡ 𝟏 → ∀ (X Y : Obj (suc k)) →
    F (φ k (X ⊕ Y)) ≡ F (φ k X) +ᵥ F (φ k Y)
  φ-additive h X Y = ≤-antisym lower upper
    where
    P = φ k (X ⊕ Y)
    lower : F P ≤ᵥ F (φ k X) +ᵥ F (φ k Y)
    lower = subst (F P ≤ᵥ_) (F-⊕ (φ k X) (φ k Y)) (F-mono (φ-⊕ᵃ k X Y))
    absorb : F (P ⊠ ⟨ 2 ⟩) ≡ F P
    absorb = E.trans (F-mul P ⟨ 2 ⟩) (E.trans (cong (F P ∙_) h) (identityʳ (F P)))
    upper : F (φ k X) +ᵥ F (φ k Y) ≤ᵥ F P
    upper = subst (F (φ k X) +ᵥ F (φ k Y) ≤ᵥ_) absorb
              (subst (_≤ᵥ F (P ⊠ ⟨ 2 ⟩)) (F-⊕ (φ k X) (φ k Y)) (F-mono (φ-⊕ᵇ k X Y)))
