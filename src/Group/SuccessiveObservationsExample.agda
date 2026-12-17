{-# OPTIONS --safe --without-K #-}
-- G = H = K = ℤ/2 (XOR on Bool). Two pairs of homomorphisms, with the sizes computed.
--   f = id,    g = id:  im f = ℤ/2, g(ker f) = 0,   im (f,g) = diagonal;   2 = 2·1.
--   f = const, g = id:  im f = 0,   g(ker f) = ℤ/2, im (f,g) = {0}×ℤ/2;    2 = 1·2.
module Group.SuccessiveObservationsExample where

open import Data.Nat.Base using (_*_)
open import Data.Bool.Base using (Bool; false; true)
open import Data.Bool.Properties using (xor-∧-commutativeRing)
open import Algebra.Bundles using (CommutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Probability.Finite using (bool)
open import Group.SuccessiveObservations

private
  Z2 = CommutativeRing.+-group xor-∧-commutativeRing

module IdId = Observe Z2 Z2 Z2 bool bool bool (λ x → x) (λ e → e) (λ _ _ → refl) (λ x → x) (λ e → e) (λ _ _ → refl)
module ConstId = Observe Z2 Z2 Z2 bool bool bool (λ _ → false) (λ _ → refl) (λ _ _ → refl) (λ x → x) (λ e → e) (λ _ _ → refl)

idid : IdId.|im-fg| ≡ IdId.|im-f| * IdId.|g-ker-f|
idid = IdId.successive

sizes-idid : IdId.|im-f| ≡ 2
sizes-idid = refl

kernel-idid : IdId.|g-ker-f| ≡ 1
kernel-idid = refl

sizes-constid : ConstId.|im-f| ≡ 1
sizes-constid = refl

kernel-constid : ConstId.|g-ker-f| ≡ 2
kernel-constid = refl

pairs-constid : ConstId.|im-fg| ≡ 2
pairs-constid = refl

open import Data.Nat.Base using (_≤_)
open import Group.ImageInequality using (module Composition)

private
  module ConstantComposite = Composition Z2 Z2 Z2 bool bool bool
    (λ _ → false) (λ _ → refl) (λ _ _ → refl)
    (λ _ → false) (λ _ → refl) (λ _ _ → refl)
  module SurjectiveFirst = Composition Z2 Z2 Z2 bool bool bool
    (λ x → x) (λ e → e) (λ _ _ → refl)
    (λ _ → false) (λ _ → refl) (λ _ _ → refl)

strict-image-bound : 1 ≤ 2
strict-image-bound = ConstantComposite.image-inequality

surjective-image-bound : 2 ≤ 2
surjective-image-bound = SurjectiveFirst.image-inequality
