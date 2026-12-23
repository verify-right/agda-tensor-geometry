{-# OPTIONS --safe --without-K #-}
-- Descent of partition-rank certificates along a free extension of coefficients.
--
-- Let F → E be a ring map such that E is spanned by n elements β₁…β_n with F-valued coordinates,
-- and λ : E → F an F-linear map with λ(ι 1) = 1 (a "trace-like" retraction of F → E).
-- Then
--   `extend`   : PR_F r T → PR_E r (ι T)           (map each term through ι),
--   `descend`  : PR_E r U → PR_F (r·n) (λ U)       (n terms per E-term, same mask),
--   `descendι` : PR_E r (ι T) → PR_F (r·n) T.
-- Hence pr_E(ι T) ≤ pr_F(T) ≤ n · pr_E(ι T) in certificate form. No finiteness, field
-- or division is assumed: only ι(x)·β-expansion and F-linearity of λ.
-- Proof of `descend`: write a = Σ_l ι(a_l) β_l, so λ(a·b) = Σ_l a_l · λ(β_l b) (`λ-product`).
-- This is the descent step of Lovett, "The analytic rank of tensors and its applications",
-- Lemma 7.2 (stated there for partition and analytic rank over F_q ⊂ F_{q^c}); here only the
-- constructive partition-rank half is proved. The analytic-rank half is not formalised.
open import Algebra.Bundles using (CommutativeSemiring)
open import Level using (_⊔_)
module Tensor.PartitionRankExtension {c ℓ c′ ℓ′} (RF : CommutativeSemiring c ℓ) (RE : CommutativeSemiring c′ ℓ′) where

open import Data.Nat.Base using (ℕ; _*_; _+_) renaming (suc to nsuc; zero to nzero)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Product.Base using (_,_)
open import Tensor.Index using (Shape; Index)
import Relation.Binary.Reasoning.Setoid as SR

private
  module F = CommutativeSemiring RF
  module E = CommutativeSemiring RE

import Tensor.PartitionRank RF as PF
import Tensor.PartitionRank RE as PE
open import Tensor.Finite RF using () renaming (Tensor to TensorF; _≈ᵗ_ to _≈ᶠ_)
open import Tensor.Finite RE using () renaming (Tensor to TensorE; _≈ᵗ_ to _≈ᵉ_)
open import Matrix.Base F.semiring using () renaming (sum to sumF; sum-cong-≋ to sumF-cong; sum-zero to sumF-zero)
open import Matrix.Base E.semiring using () renaming (sum to sumE; sum-cong-≋ to sumE-cong; sum-zero to sumE-zero; *-distribʳ-sum to distribʳ-sumE)

module ReasonF = SR F.setoid
module ReasonE = SR E.setoid

record Setup (n : ℕ) : Set (c ⊔ ℓ ⊔ c′ ⊔ ℓ′) where
  field
    ι       : F.Carrier → E.Carrier
    ι-cong  : ∀ {x y} → x F.≈ y → ι x E.≈ ι y
    ι-0     : ι F.0# E.≈ E.0#
    ι-+     : ∀ x y → ι (x F.+ y) E.≈ ι x E.+ ι y
    ι-*     : ∀ x y → ι (x F.* y) E.≈ ι x E.* ι y
    β       : Fin n → E.Carrier
    coord   : E.Carrier → Fin n → F.Carrier
    expand  : ∀ x → x E.≈ sumE {n} (λ l → ι (coord x l) E.* β l)
    λ′      : E.Carrier → F.Carrier
    λ-cong  : ∀ {x y} → x E.≈ y → λ′ x F.≈ λ′ y
    λ-+     : ∀ x y → λ′ (x E.+ y) F.≈ λ′ x F.+ λ′ y
    λ-scale : ∀ f e → λ′ (ι f E.* e) F.≈ f F.* λ′ e
    λ-1     : λ′ (ι F.1#) F.≈ F.1#

module _ {n} (S : Setup n) where
  open Setup S

  λ-0 : λ′ E.0# F.≈ F.0#
  λ-0 = F.trans (λ-cong (E.sym (E.zeroʳ (ι F.0#)))) (F.trans (λ-scale F.0# E.0#) (F.zeroˡ _))

  λ-sum : ∀ m (f : Fin m → E.Carrier) → λ′ (sumE {m} f) F.≈ sumF {m} (λ l → λ′ (f l))
  λ-sum nzero    f = λ-0
  λ-sum (nsuc m) f = F.trans (λ-+ (f zero) (sumE {m} (λ l → f (suc l)))) (F.+-cong F.refl (λ-sum m (λ l → f (suc l))))

  -- λ(x·y) = Σ_l x_l · λ(β_l y), where x_l are the coordinates of x.
  λ-product : ∀ x y → λ′ (x E.* y) F.≈ sumF {n} (λ l → coord x l F.* λ′ (β l E.* y))
  λ-product x y = F.trans (λ-cong (E.*-cong (expand x) E.refl))
    (F.trans (λ-cong (distribʳ-sumE {n} y (λ l → ι (coord x l) E.* β l)))
    (F.trans (λ-cong (sumE-cong {n} (λ l → E.*-assoc _ _ _)))
    (F.trans (λ-sum n (λ l → ι (coord x l) E.* (β l E.* y)))
             (sumF-cong {n} (λ l → λ-scale (coord x l) (β l E.* y))))))

  λ-ι : ∀ x → λ′ (ι x) F.≈ x
  λ-ι x = F.trans (λ-cong (E.sym ι-by-1))
          (F.trans (λ-scale x (ι F.1#)) (F.trans (F.*-cong F.refl λ-1) (F.*-identityʳ x)))
    where ι-by-1 : ι x E.* ι F.1# E.≈ ι x
          ι-by-1 = E.trans (E.sym (ι-* x F.1#)) (ι-cong (F.*-identityʳ x))

  ----------------------------------------------------------------------
  -- Extension: map each term through ι

  mapTerm : ∀ {ds} → PF.Term ds → PE.Term ds
  mapTerm t = record { mask = mask ; nonempty = nonempty ; a = λ x → ι (a x) ; b = λ y → ι (b y) }
    where open PF.Term t

  mapTerm-val : ∀ {ds} (t : PF.Term ds) i → PE.termVal (mapTerm t) i E.≈ ι (PF.termVal t i)
  mapTerm-val t i = E.sym (ι-* _ _)

  extend : ∀ {ds r} {T : TensorF ds} → PF.PR r T → PE.PR r (λ i → ι (T i))
  extend (PF.nil z) = PE.nil (λ i → E.trans (ι-cong (z i)) ι-0)
  extend (PF.cons t p f) = PE.cons (mapTerm t) (extend p)
    (λ i → E.trans (ι-cong (f i)) (E.trans (ι-+ _ _) (E.+-cong (E.sym (mapTerm-val t i)) E.refl)))

  ----------------------------------------------------------------------
  -- Descent: n terms per term

  splitTerm : ∀ {ds} → PE.Term ds → Fin n → PF.Term ds
  splitTerm t l = record { mask = mask ; nonempty = nonempty ; a = λ x → coord (a x) l ; b = λ y → λ′ (β l E.* b y) }
    where open PE.Term t

  splitVal : ∀ {ds} (t : PE.Term ds) i → λ′ (PE.termVal t i) F.≈ sumF {n} (λ l → PF.termVal (splitTerm t l) i)
  splitVal t i = λ-product _ _

  PR-sum : ∀ {ds} m (f : Fin m → PF.Term ds) → PF.PR m (λ i → sumF {m} (λ l → PF.termVal (f l) i))
  PR-sum nzero    f = PF.nil (λ _ → F.refl)
  PR-sum (nsuc m) f = PF.cons (f zero) (PR-sum m (λ l → f (suc l))) (λ _ → F.refl)

  descend : ∀ {ds r} {U : TensorE ds} → PE.PR r U → PF.PR (r * n) (λ i → λ′ (U i))
  descend (PE.nil z) = PF.nil (λ i → F.trans (λ-cong (z i)) λ-0)
  descend (PE.cons t p f) = PF.PR-cong (PF.PR-+ (PR-sum n (splitTerm t)) (descend p))
    (λ i → F.sym (F.trans (λ-cong (f i)) (F.trans (λ-+ _ _) (F.+-cong (splitVal t i) F.refl))))

  descendι : ∀ {ds r} {T : TensorF ds} → PE.PR r (λ i → ι (T i)) → PF.PR (r * n) T
  descendι p = PF.PR-cong (descend p) λ i → λ-ι _
