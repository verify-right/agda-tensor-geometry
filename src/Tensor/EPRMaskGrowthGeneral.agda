{-# OPTIONS --safe --without-K #-}
-- Growth bound for an arbitrary cut, from `Arithmetic.CutExtractionGeneralLength.cor-3-3-general-length`.
--
-- `Tensor.EPRMaskGrowth.PairFamily.cut-growth-mask` covers prefix cuts with 2 ≤ R_I(T).  Here the cut is any mask N of the legs `fs = toList v`
-- with a selected and an unselected leg.  Hypotheses:
--   * `Scalars 0 R_I(T)`           the field contains 0 .. R_I(T) (as in `cor-3-3-general`);
--   * θ ≤ F (E i j 2)              only for crossing pairs (N i = true, N j = false), the only pairs extraction can return;
--   * 2^(a·|I|·|Iᶜ|) ≤ R_I(T)     the floor condition.
-- The condition 2 ≤ R_I(T) of the prefix version is not needed: `cor-3-3-general` has none, and
-- 2^(a·p) ≤ R ≤ m^p with p ≥ 1 gives 2^a ≤ m for every R (`floor-rootP`), also for a = 0.
-- The growth law for the chosen pair is `epr-growth` for `eprFamilyMask v (pairF fs i j)`; the link is `link-f`.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ; suc)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Tensor.EPRMaskGrowthGeneral {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → _⊗_ x y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Base using (_≤_; _*_; _^_; s≤s; z≤n)
open import Data.Bool.Base using (true; false)
open import Data.List.Base using (List; _∷_; []; length)
open import Data.Vec.Base using (Vec; toList)
open import Data.Product.Base using (Σ; _,_)
open import Algebra.Bundles using (CommutativeRing)
open import Data.Fin.Properties using (_≟_)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (refl; _≡_)
import Data.Nat.Properties as ℕP
open import Tensor.RestrictionSpectrum
open import Tensor.EPRGrowth using (epr-growth)
open import Tensor.PartitionMask using (Mask)
open import Tensor.MaskShape using (Sel; Unsel; maskAt)

private
  inv′ : ∀ {x} → ¬ (x ≡ 𝟘) → Σ (Fin q) λ y → _⊗_ x y ≡ 𝟙
  inv′ {x} nz = inverse x nz

open import LinearAlgebra.Elimination isField _≟_ inverse using (Field)
open import Tensor.Finite (CommutativeRing.commutativeSemiring Field) using () renaming (Tensor to Tn)
open import Tensor.EPRPairF (CommutativeRing.commutativeSemiring Field) using (pairF)
open import Tensor.RestrictionAlgebraConcrete (CommutativeRing.commutativeSemiring Field) using (tensorAlgebra; Obj)
open import Tensor.EPRMaskFamily (CommutativeRing.commutativeSemiring Field)
open import Tensor.EPRMaskGrowth isField inverse nontrivial using (module PairFamily)
open import Tensor.CutGrowthPrefix isField inverse nontrivial using (floor-rootP)
open import Tensor.LegContractionRank isField inverse nontrivial using (rankCut)
open import Arithmetic.PairwiseFill Field _≟_ inv′ using (Scalars)
open import Arithmetic.CutExtractionGeneral isField inverse nontrivial using (Ne)
open import Arithmetic.CutExtractionGeneralLength isField inverse nontrivial using (cor-3-3-general-length)

private
  pos : ∀ {ds} → Ne ds → 1 ≤ length ds
  pos {[]}    ()
  pos {_ ∷ _} _ = s≤s z≤n

module GeneralFamily {k : ℕ} (v : Vec ℕ (suc k)) {M : OrderedMonoid} (Sp : Spectrum (tensorAlgebra k) M) where
  open OrderedMonoid M
  open Spectrum Sp

  private
    -- Only the members used here: `open PairFamily v Sp` copies the whole module and is slow to check.
    Ef = PairFamily.Ef v Sp
    Tf = PairFamily.Tf v Sp
    link-f = PairFamily.link-f v Sp

  -- Growth law for one pair.
  grow-1 : ∀ fs (eq : toList v ≡ fs) {θ} i j → θ ≤ᵥ F (Ef fs eq i j 2) → ∀ c n → 2 ^ c ≤ n → θ ^ᵥ c ≤ᵥ F (Ef fs eq i j n)
  grow-1 .(toList v) refl i j h c n le = epr-growth Sp (eprFamilyMask v (pairF (toList v) i j)) h {c} {n} le

  cut-growth-mask-general : ∀ fs (N : Mask fs) (eq : toList v ≡ fs) (T : Tn fs) {θ a}
    → Ne (Sel fs N) → Ne (Unsel fs N)
    → (∀ i j → maskAt fs N i ≡ true → maskAt fs N j ≡ false → θ ≤ᵥ F (Ef fs eq i j 2))
    → Scalars 0 (rankCut N T)
    → 2 ^ (a * (length (Sel fs N) * length (Unsel fs N))) ≤ rankCut N T
    → θ ^ᵥ a ≤ᵥ F (Tf fs eq T)
  cut-growth-mask-general fs N eq T {θ} {a} ne₁ ne₂ h sc fl =
    let (i , j , m , mi , mj , w , le) = cor-3-3-general-length fs N ne₁ ne₂ T sc in
    ≤-trans (grow-1 fs eq i j (h i j mi mj) a m
      (floor-rootP a (length (Sel fs N) * length (Unsel fs N)) (rankCut N T) m
        (ℕP.*-mono-≤ (pos ne₁) (pos ne₂)) fl le))
      (F-mono (link-f fs eq T i j m w))
