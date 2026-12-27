{-# OPTIONS --safe --without-K #-}
-- Contraction of a subset of the legs of a tensor with one covector per leg.
--
-- Let `rs` assign a role to each leg (`Tensor.CutRoles`).  `contract rs φ T` contracts every `ctr` leg of T
-- with its covector from `φ` (`Cov rs`), leaving a tensor on `Kept ds rs`:
--   contract T (j) = Σ_{i on the ctr legs} (Π_ℓ φ_ℓ(i_ℓ)) · T(i, j).
-- The covectors may be arbitrary.  Two cases matter for cut extraction:
--   * a coordinate slice P^(L)_ι: the `ctr` legs are L and every covector is a unit row (`Tensor.LegSlice`);
--   * a single-vector contraction: one `ctr` leg with a covector u (`Tensor.LegSlice`).
--
-- Results, over a commutative semiring:
--   `contract-restricts`  T restricts to the contraction (with the `ctr` legs of dimension 1); the witness is
--                         one matrix per leg: the 1 × d row φ on a `ctr` leg and the identity elsewhere;
--   `contract-merge`      the entries of the contraction at a split index equal the contraction `cOut` of the
--                         non-row side alone, which is how the flattening rank is controlled
--                         (`Tensor.LegContractionRank`);
--   `cOut-cong`, `cOut-sum-scale`  `cOut` respects equality and linear combinations.
-- Source: slices and `Restricts` as in `Tensor.Restriction`, `Tensor.SliceRank`; the contraction of one leg is
-- the mode-k product with a row vector (Kolda–Bader, "Tensor decompositions and applications", SIAM Rev. 2009,
-- Section 2.5, doi:10.1137/07070111X).
open import Algebra.Bundles using (CommutativeSemiring)
module Tensor.LegContraction {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R hiding (zero)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.List.Base using ([]; _∷_)
open import Data.Product.Base using (_×_; _,_)
open import Data.Unit.Base using (tt)
open import Data.Unit.Polymorphic using () renaming (⊤ to ⊤ᶜ)
open import Relation.Binary.Reasoning.Setoid setoid
open import Tensor.Finite R
open import Tensor.Restriction R using (Restricts; restricts)
open import Tensor.CutRoles

-- One covector for each `ctr` leg.
Cov : ∀ {ds} → Roles ds → Set c
Cov {[]}     _          = ⊤ᶜ
Cov {d ∷ ds} (row , rs) = Cov rs
Cov {d ∷ ds} (col , rs) = Cov rs
Cov {d ∷ ds} (ctr , rs) = (Fin d → Carrier) × Cov rs

contract : ∀ {ds} (rs : Roles ds) → Cov rs → Tensor ds → Tensor (Kept ds rs)
contract {[]}     _          _        T tt       = T tt
contract {d ∷ ds} (row , rs) φs       T (i , is) = contract rs φs (tail-at T i) is
contract {d ∷ ds} (col , rs) φs       T (i , is) = contract rs φs (tail-at T i) is
contract {d ∷ ds} (ctr , rs) (φ , φs) T is       = sum {d} (λ i → φ i * contract rs φs (tail-at T i) is)

-- The same contraction applied to a function of the non-row part only.
cOut : ∀ {ds} (rs : Roles ds) → Cov rs → Tensor (Outs ds rs) →
  Tensor (Outs (Kept ds rs) (keptRoles ds rs))
cOut {[]}     _          _        G tt       = G tt
cOut {d ∷ ds} (row , rs) φs       G js       = cOut rs φs G js
cOut {d ∷ ds} (col , rs) φs       G (j , js) = cOut rs φs (tail-at G j) js
cOut {d ∷ ds} (ctr , rs) (φ , φs) G js       = sum {d} (λ i → φ i * cOut rs φs (tail-at G i) js)

-- The contraction at a split index is the contraction of the non-row side.
contract-merge : ∀ {ds} (rs : Roles ds) (φs : Cov rs) (T : Tensor ds)
  (a : Index (Rows (Kept ds rs) (keptRoles ds rs))) (e : Index (Outs (Kept ds rs) (keptRoles ds rs))) →
  contract rs φs T (mergeT (keptRoles ds rs) a e)
    ≈ cOut rs φs (λ b → T (mergeT rs (rowsUp rs a) b)) e
contract-merge {[]}     _          _        T a e = refl
contract-merge {d ∷ ds} (row , rs) φs       T (i , a) e = contract-merge rs φs (tail-at T i) a e
contract-merge {d ∷ ds} (col , rs) φs       T a (j , e) = contract-merge rs φs (tail-at T j) a e
contract-merge {d ∷ ds} (ctr , rs) (φ , φs) T a e =
  sum-cong-≋ {d} (λ i → *-cong refl (contract-merge rs φs (tail-at T i) a e))

cOut-cong : ∀ {ds} (rs : Roles ds) (φs : Cov rs) {G G′ : Tensor (Outs ds rs)} →
  G ≈ᵗ G′ → cOut rs φs G ≈ᵗ cOut rs φs G′
cOut-cong {[]}     _          _        g tt       = g tt
cOut-cong {d ∷ ds} (row , rs) φs       g js       = cOut-cong rs φs g js
cOut-cong {d ∷ ds} (col , rs) φs       g (j , js) = cOut-cong rs φs (λ b → g (j , b)) js
cOut-cong {d ∷ ds} (ctr , rs) (φ , φs) g js       =
  sum-cong-≋ {d} (λ i → *-cong refl (cOut-cong rs φs (λ b → g (i , b)) js))

-- `cOut` is linear.
cOut-sum-scale : ∀ {ds} (rs : Roles ds) (φs : Cov rs) {n} (a : Fin n → Carrier) (U : Fin n → Tensor (Outs ds rs)) →
  cOut rs φs (λ b → sum {n} (λ k → a k * U k b)) ≈ᵗ λ e → sum {n} (λ k → a k * cOut rs φs (U k) e)
cOut-sum-scale {[]}     _          _        a U tt       = refl
cOut-sum-scale {d ∷ ds} (row , rs) φs       a U js       = cOut-sum-scale rs φs a U js
cOut-sum-scale {d ∷ ds} (col , rs) φs       a U (j , js) =
  cOut-sum-scale rs φs a (λ k → tail-at (U k) j) js
cOut-sum-scale {d ∷ ds} (ctr , rs) (φ , φs) {n} a U js = begin
  sum {d} (λ i → φ i * cOut rs φs (λ b → sum {n} (λ k → a k * U k (i , b))) js)
    ≈⟨ sum-cong-≋ {d} (λ i → *-cong refl (cOut-sum-scale rs φs a (λ k → tail-at (U k) i) js)) ⟩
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
  X i k = cOut rs φs (tail-at (U k) i) js
  swap : ∀ x y z → x * (y * z) ≈ y * (x * z)
  swap x y z = trans (sym (*-assoc x y z)) (trans (*-cong (*-comm x y) refl) (*-assoc y x z))

------------------------------------------------------------------------
-- Restriction

-- The legwise maps: the row φ on a `ctr` leg, the identity elsewhere.
contractMaps : ∀ {ds} (rs : Roles ds) → Cov rs → Maps (Collapse ds rs) ds
contractMaps {[]}     _          _        = []
contractMaps {d ∷ ds} (row , rs) φs       = I {d} ∷ contractMaps rs φs
contractMaps {d ∷ ds} (col , rs) φs       = I {d} ∷ contractMaps rs φs
contractMaps {d ∷ ds} (ctr , rs) (φ , φs) = (λ _ i → φ i) ∷ contractMaps rs φs

contractMaps-law : ∀ {ds} (rs : Roles ds) (φs : Cov rs) (T : Tensor ds) (x : Index (Collapse ds rs)) →
  act (contractMaps rs φs) T x ≈ contract rs φs T (dropIx rs x)
contractMaps-law {[]}     _          _        T tt       = refl
contractMaps-law {d ∷ ds} (row , rs) φs       T (j , js) = begin
  sum {d} (λ i → I j i * act (contractMaps rs φs) (tail-at T i) js)
    ≈⟨ sum-cong-≋ {d} (λ i → *-cong refl (contractMaps-law rs φs (tail-at T i) js)) ⟩
  sum {d} (λ i → I j i * contract rs φs (tail-at T i) (dropIx rs js))
    ≈⟨ delta-left j (λ i → contract rs φs (tail-at T i) (dropIx rs js)) ⟩
  contract rs φs (tail-at T j) (dropIx rs js) ∎
contractMaps-law {d ∷ ds} (col , rs) φs       T (j , js) = begin
  sum {d} (λ i → I j i * act (contractMaps rs φs) (tail-at T i) js)
    ≈⟨ sum-cong-≋ {d} (λ i → *-cong refl (contractMaps-law rs φs (tail-at T i) js)) ⟩
  sum {d} (λ i → I j i * contract rs φs (tail-at T i) (dropIx rs js))
    ≈⟨ delta-left j (λ i → contract rs φs (tail-at T i) (dropIx rs js)) ⟩
  contract rs φs (tail-at T j) (dropIx rs js) ∎
contractMaps-law {d ∷ ds} (ctr , rs) (φ , φs) T (j , js) =
  sum-cong-≋ {d} (λ i → *-cong refl (contractMaps-law rs φs (tail-at T i) js))

-- T restricts to its contraction, embedded with dimension-1 legs.
contract-restricts : ∀ {ds} (rs : Roles ds) (φs : Cov rs) (T : Tensor ds) →
  Restricts T (λ x → contract rs φs T (dropIx rs x))
contract-restricts rs φs T = restricts (contractMaps rs φs) (contractMaps-law rs φs T)
