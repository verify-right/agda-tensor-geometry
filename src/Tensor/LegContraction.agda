{-# OPTIONS --safe --without-K #-}
-- Contraction of a subset of the legs of a tensor with one covector per leg.
--
-- For a set L of legs (a `Mask`), `contract L φs T` contracts every leg of L with its covector from `φs`
-- (`Cov L`) and leaves a tensor on `Unsel ds L`:
--   contract L φs T (j) = Σ_{i on the legs of L} (Π_ℓ φ_ℓ(i_ℓ)) · T(i, j).
-- The covectors may be arbitrary.  Two cases matter for cut extraction (`Tensor.LegSlice`):
--   * a coordinate slice P^(L)_ι: every covector is a unit row;
--   * a single-vector contraction: L is one leg and its covector is u.
--
-- Results, over a commutative semiring:
--   `contract-restricts`  T restricts to the contraction, embedded with dimension-1 legs in place of L; the
--                         witness is one matrix per leg: the 1 × d row φ on a leg of L, the identity elsewhere;
--   `contract-merge`      for a cut N disjoint from L, the entries of the contraction at a split index equal
--                         the contraction `cOut` of the unselected side alone; this controls the flattening
--                         rank (`Tensor.LegContractionRank`);
--   `cOut-cong`, `cOut-sum-scale`  `cOut` respects equality and linear combinations.
-- Source: slices and `Restricts` as in `Tensor.Restriction`, `Tensor.SliceRank`; the contraction of one leg is
-- the mode-k product with a row vector (Kolda–Bader, "Tensor decompositions and applications", SIAM Rev. 2009,
-- Section 2.5, doi:10.1137/07070111X).
open import Algebra.Bundles using (CommutativeSemiring)
module Tensor.LegContraction {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R hiding (zero)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Bool.Base using (true; false)
open import Data.List.Base using ([]; _∷_)
open import Data.Product.Base using (_×_; _,_)
open import Data.Unit.Base using (tt)
open import Data.Unit.Polymorphic using () renaming (⊤ to ⊤ᶜ)
open import Relation.Binary.Reasoning.Setoid setoid
open import Tensor.Finite R
open import Tensor.Restriction R using (Restricts; restricts)
open import Tensor.PartitionMask using (Mask)
open import Tensor.MaskShape

-- One covector for each leg of L.
Cov : ∀ {ds} → Mask ds → Set c
Cov {[]}     _            = ⊤ᶜ
Cov {d ∷ ds} (true  , L)  = (Fin d → Carrier) × Cov L
Cov {d ∷ ds} (false , L)  = Cov L

contract : ∀ {ds} (L : Mask ds) → Cov L → Tensor ds → Tensor (Unsel ds L)
contract {[]}     _            _        T tt       = T tt
contract {d ∷ ds} (true  , L)  (φ , φs) T is       = sum {d} (λ i → φ i * contract L φs (tail-at T i) is)
contract {d ∷ ds} (false , L)  φs       T (i , is) = contract L φs (tail-at T i) is

-- The same contraction applied to a function of the unselected legs of a cut N disjoint from L.
cOut : ∀ {ds} (N L : Mask ds) → Disj N L → Cov L → Tensor (Unsel ds N) →
  Tensor (Unsel (Unsel ds L) (keptMask N L))
cOut {[]}     _            _            _ _        G tt       = G tt
cOut {d ∷ ds} (true  , N)  (true  , L)  ()
cOut {d ∷ ds} (true  , N)  (false , L)  δ φs       G js       = cOut N L δ φs G js
cOut {d ∷ ds} (false , N)  (true  , L)  δ (φ , φs) G js       = sum {d} (λ i → φ i * cOut N L δ φs (tail-at G i) js)
cOut {d ∷ ds} (false , N)  (false , L)  δ φs       G (j , js) = cOut N L δ φs (tail-at G j) js

-- The contraction at a split index is the contraction of the unselected side.
contract-merge : ∀ {ds} (N L : Mask ds) (δ : Disj N L) (φs : Cov L) (T : Tensor ds)
  (a : Index (Sel (Unsel ds L) (keptMask N L))) (e : Index (Unsel (Unsel ds L) (keptMask N L))) →
  contract L φs T (mergeT (keptMask N L) a e)
    ≈ cOut N L δ φs (λ b → T (mergeT N (rowsUp N L δ a) b)) e
contract-merge {[]}     _            _            _ _        T a e = refl
contract-merge {d ∷ ds} (true  , N)  (true  , L)  ()
contract-merge {d ∷ ds} (true  , N)  (false , L)  δ φs       T (i , a) e = contract-merge N L δ φs (tail-at T i) a e
contract-merge {d ∷ ds} (false , N)  (true  , L)  δ (φ , φs) T a e =
  sum-cong-≋ {d} (λ i → *-cong refl (contract-merge N L δ φs (tail-at T i) a e))
contract-merge {d ∷ ds} (false , N)  (false , L)  δ φs       T a (j , e) = contract-merge N L δ φs (tail-at T j) a e

cOut-cong : ∀ {ds} (N L : Mask ds) (δ : Disj N L) (φs : Cov L) {G G′ : Tensor (Unsel ds N)} →
  G ≈ᵗ G′ → cOut N L δ φs G ≈ᵗ cOut N L δ φs G′
cOut-cong {[]}     _            _            _ _        g tt       = g tt
cOut-cong {d ∷ ds} (true  , N)  (true  , L)  ()
cOut-cong {d ∷ ds} (true  , N)  (false , L)  δ φs       g js       = cOut-cong N L δ φs g js
cOut-cong {d ∷ ds} (false , N)  (true  , L)  δ (φ , φs) g js       =
  sum-cong-≋ {d} (λ i → *-cong refl (cOut-cong N L δ φs (λ b → g (i , b)) js))
cOut-cong {d ∷ ds} (false , N)  (false , L)  δ φs       g (j , js) = cOut-cong N L δ φs (λ b → g (j , b)) js

-- `cOut` is linear.
cOut-sum-scale : ∀ {ds} (N L : Mask ds) (δ : Disj N L) (φs : Cov L) {n} (a : Fin n → Carrier)
  (U : Fin n → Tensor (Unsel ds N)) →
  cOut N L δ φs (λ b → sum {n} (λ k → a k * U k b)) ≈ᵗ λ e → sum {n} (λ k → a k * cOut N L δ φs (U k) e)
cOut-sum-scale {[]}     _            _            _ _        a U tt       = refl
cOut-sum-scale {d ∷ ds} (true  , N)  (true  , L)  ()
cOut-sum-scale {d ∷ ds} (true  , N)  (false , L)  δ φs       a U js       = cOut-sum-scale N L δ φs a U js
cOut-sum-scale {d ∷ ds} (false , N)  (false , L)  δ φs       a U (j , js) =
  cOut-sum-scale N L δ φs a (λ k → tail-at (U k) j) js
cOut-sum-scale {d ∷ ds} (false , N)  (true  , L)  δ (φ , φs) {n} a U js = begin
  sum {d} (λ i → φ i * cOut N L δ φs (λ b → sum {n} (λ k → a k * U k (i , b))) js)
    ≈⟨ sum-cong-≋ {d} (λ i → *-cong refl (cOut-sum-scale N L δ φs a (λ k → tail-at (U k) i) js)) ⟩
  sum {d} (λ i → φ i * sum {n} (λ k → a k * X i k))
    ≈⟨ sum-cong-≋ {d} (λ i → *-distribˡ-sum {n} (φ i) (λ k → a k * X i k)) ⟩
  sum {d} (λ i → sum {n} (λ k → φ i * (a k * X i k)))
    ≈⟨ sum-cong-≋ {d} (λ i → sum-cong-≋ {n} (λ k → swap (φ i) (a k) (X i k))) ⟩
  sum {d} (λ i → sum {n} (λ k → a k * (φ i * X i k)))
    ≈⟨ ∑-comm {d} {n} (λ i k → a k * (φ i * X i k)) ⟩
  sum {n} (λ k → sum {d} (λ i → a k * (φ i * X i k)))
    ≈⟨ sum-cong-≋ {n} (λ k → sym (*-distribˡ-sum {d} (a k) (λ i → φ i * X i k))) ⟩
  sum {n} (λ k → a k * sum {d} (λ i → φ i * X i k)) ∎
  where
  X : Fin d → Fin n → Carrier
  X i k = cOut N L δ φs (tail-at (U k) i) js
  swap : ∀ x y z → x * (y * z) ≈ y * (x * z)
  swap x y z = trans (sym (*-assoc x y z)) (trans (*-cong (*-comm x y) refl) (*-assoc y x z))

------------------------------------------------------------------------
-- Restriction

-- The legwise maps: the row φ on a leg of L, the identity elsewhere.
contractMaps : ∀ {ds} (L : Mask ds) → Cov L → Maps (Collapse ds L) ds
contractMaps {[]}     _            _        = []
contractMaps {d ∷ ds} (true  , L)  (φ , φs) = (λ _ i → φ i) ∷ contractMaps L φs
contractMaps {d ∷ ds} (false , L)  φs       = I {d} ∷ contractMaps L φs

contractMaps-law : ∀ {ds} (L : Mask ds) (φs : Cov L) (T : Tensor ds) (x : Index (Collapse ds L)) →
  act (contractMaps L φs) T x ≈ contract L φs T (dropIx L x)
contractMaps-law {[]}     _            _        T tt       = refl
contractMaps-law {d ∷ ds} (true  , L)  (φ , φs) T (j , js) =
  sum-cong-≋ {d} (λ i → *-cong refl (contractMaps-law L φs (tail-at T i) js))
contractMaps-law {d ∷ ds} (false , L)  φs       T (j , js) = begin
  sum {d} (λ i → I j i * act (contractMaps L φs) (tail-at T i) js)
    ≈⟨ sum-cong-≋ {d} (λ i → *-cong refl (contractMaps-law L φs (tail-at T i) js)) ⟩
  sum {d} (λ i → I j i * contract L φs (tail-at T i) (dropIx L js))
    ≈⟨ delta-left j (λ i → contract L φs (tail-at T i) (dropIx L js)) ⟩
  contract L φs (tail-at T j) (dropIx L js) ∎

-- T restricts to its contraction, embedded with dimension-1 legs.
contract-restricts : ∀ {ds} (L : Mask ds) (φs : Cov L) (T : Tensor ds) →
  Restricts T (λ x → contract L φs T (dropIx L x))
contract-restricts L φs T = restricts (contractMaps L φs) (contractMaps-law L φs T)
