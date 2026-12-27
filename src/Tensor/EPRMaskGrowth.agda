{-# OPTIONS --safe --without-K #-}
-- Growth law and the link for EPR tensors on a mask, discharging the two hypotheses of `Tensor.CutGrowthPrefix.Growth.cut-growth-cor`.
--
-- Fix a vector v of leg dimensions and a mask P.  `Tensor.EPRMaskFamily.eprFamilyMask v P` is an `EPRFamily` (E m ⊠ E n ≈ E (m·n),
-- m ≤ n ⇒ E m ≲ E n, E 1 ≈ ⟨1⟩) in the algebra of tensors with k+1 legs.
--   * `mask-growth`   for a spectrum F of that algebra: θ ≤ F (E 2) gives θ^c ≤ F (E n) whenever 2^c ≤ n.
--                     It uses F-mono, F-mul and F⟨1⟩ = 1 (through `Tensor.EPRGrowth.epr-growth`); nothing else about F.
--   * `link`          Restricts T (EprM P m) → E m ≲ T, by `restricts-EV`.
-- With P = pairF (toList v) i j this is the family E i j m of the cut bound `Growth.cut-growth-cor`.
-- `cut-growth-mask` is that theorem with both hypotheses discharged; the shape of T may be given by any v with toList v = fs.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ; suc)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Tensor.EPRMaskGrowth {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → _⊗_ x y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Base using (_≤_; _*_; _^_)
open import Data.List.Base using (List; _∷_; _++_; []; length)
open import Data.Vec.Base using (Vec; toList)
open import Data.Product.Base using (Σ; _,_)
open import Algebra.Bundles using (CommutativeRing)
open import Data.Fin.Properties using (_≟_)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (refl; _≡_)
open import Tensor.RestrictionSpectrum
open import Tensor.EPRGrowth using (epr-growth)

private
  inv′ : ∀ {x} → ¬ (x ≡ 𝟘) → Σ (Fin q) λ y → _⊗_ x y ≡ 𝟙
  inv′ {x} nz = inverse x nz

open import LinearAlgebra.Elimination isField _≟_ inverse using (Field)
open import Tensor.Finite (CommutativeRing.commutativeSemiring Field) using () renaming (Tensor to Tn)
open import Tensor.Restriction (CommutativeRing.commutativeSemiring Field) using (Restricts)
open import Tensor.EPRMask (CommutativeRing.commutativeSemiring Field) using (EprM)
open import Tensor.EPRPairF (CommutativeRing.commutativeSemiring Field) using (pairF)
open import Tensor.RestrictionAlgebraConcrete (CommutativeRing.commutativeSemiring Field) using (tensorAlgebra; Obj)
open import Tensor.EPRMaskFamily (CommutativeRing.commutativeSemiring Field)
open import Tensor.PartitionMask using (Mask)
open import Tensor.CutGrowthPrefix isField inverse nontrivial using (module Growth)
open import Tensor.LegContractionRank isField inverse nontrivial using (rankCut)
open import Arithmetic.PairwiseFill Field _≟_ inv′ using (Scalars)
open import Arithmetic.GeneralCutStep isField inverse nontrivial using (pm)

module MaskFamily {k : ℕ} (v : Vec ℕ (suc k)) (P : Mask (toList v)) {M : OrderedMonoid}
  (Sp : Spectrum (tensorAlgebra k) M) where
  open OrderedMonoid M
  open Spectrum Sp

  mask-growth : ∀ {θ} → θ ≤ᵥ F (Eo v P 2) → ∀ {c n} → 2 ^ c ≤ n → θ ^ᵥ c ≤ᵥ F (Eo v P n)
  mask-growth h {c} {n} le = epr-growth Sp (eprFamilyMask v P) h {c} {n} le



module PairFamily {k : ℕ} (v : Vec ℕ (suc k)) {M : OrderedMonoid} (Sp : Spectrum (tensorAlgebra k) M) where
  open OrderedMonoid M
  open Spectrum Sp
  open RestrictionAlgebra (tensorAlgebra k) using (_≲_)

  -- E i j m = EprM (pairF fs i j) m on the shape fs = toList v, and the tensor T on fs as an object.
  Ef : ∀ fs → toList v ≡ fs → Fin (length fs) → Fin (length fs) → ℕ → Obj (suc k)
  Ef .(toList v) refl i j m = Eo v (pairF (toList v) i j) m

  Tf : ∀ fs → toList v ≡ fs → Tn fs → Obj (suc k)
  Tf .(toList v) refl T = v , T

  link-f : ∀ fs (eq : toList v ≡ fs) (T : Tn fs) i j m →
    Restricts T (EprM (pairF fs i j) m) → Ef fs eq i j m ≲ Tf fs eq T
  link-f .(toList v) refl T i j m w = restricts-EV v (pairF (toList v) i j) w

  grow-f : ∀ fs (eq : toList v ≡ fs) {θ} → (∀ i j → θ ≤ᵥ F (Ef fs eq i j 2)) →
    ∀ i j c n → 2 ^ c ≤ n → θ ^ᵥ c ≤ᵥ F (Ef fs eq i j n)
  grow-f .(toList v) refl h i j c n le = epr-growth Sp (eprFamilyMask v (pairF (toList v) i j)) (h i j) {c} {n} le

  -- Growth bound for a prefix cut, with the extraction link and the growth law proved.
  cut-growth-mask : ∀ d ds′ ls b (eq : toList v ≡ (d ∷ ds′) ++ (ls ++ (b ∷ []))) (T : Tn ((d ∷ ds′) ++ (ls ++ (b ∷ [])))) {θ a}
    → (∀ i j → θ ≤ᵥ F (Ef _ eq i j 2))
    → Scalars 0 (rankCut (pm (d ∷ ds′) (ls ++ (b ∷ []))) T)
    → 2 ≤ rankCut (pm (d ∷ ds′) (ls ++ (b ∷ []))) T
    → 2 ^ (a * (length (d ∷ ds′) * length (ls ++ (b ∷ [])))) ≤ rankCut (pm (d ∷ ds′) (ls ++ (b ∷ []))) T
    → θ ^ᵥ a ≤ᵥ F (Tf _ eq T)
  cut-growth-mask d ds′ ls b eq T {θ} {a} h sc 2≤ fl =
    Growth.cut-growth-cor Sp d ds′ ls b T (Tf _ eq) {θ} {a} (Ef _ eq) (link-f _ eq T) (grow-f _ eq h) sc 2≤ fl
