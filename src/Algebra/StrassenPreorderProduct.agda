{-# OPTIONS --safe --without-K #-}
-- A non-degenerate Strassen preorder: the product order on ℕ × ℕ.
--
-- The semiring ℕ × ℕ (componentwise operations) with the componentwise order is a Strassen
-- preorder.  It is the image of a tensor class under the pair of its flattening ranks across two
-- cuts (Strassen 1988, §2: each flattening rank is a spectral point).  Unlike the matrix instance
-- `Tensor.CutRestrictionSemiring.isStrassenPreorder`, whose classes collapse to ℕ, the classes
-- (1,0) and (0,1) are incomparable, `incomparable`.  Both are bounded by natCast 1.
-- This is the algebraic target of two flattening ranks, not a restriction order on tensors: that
-- the restriction preorder on 3-tensors refines it is not proved here.
module Algebra.StrassenPreorderProduct where

open import Algebra.Bundles using (CommutativeSemiring)
open import Algebra.Construct.DirectProduct using (commutativeSemiring)
open import Algebra.StrassenPreorder using (IsStrassenPreorder; natCast)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; z≤n; s≤s)
import Data.Nat.Properties as NP
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥)
open import Relation.Binary.Core using (Rel)
open import Relation.Binary.Structures using (IsPreorder)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong)

ℕ² : CommutativeSemiring _ _
ℕ² = commutativeSemiring NP.+-*-commutativeSemiring NP.+-*-commutativeSemiring

open CommutativeSemiring ℕ² using (Carrier; _≈_; _+_; _*_)

infix 4 _≲_
_≲_ : Rel Carrier _
(a , b) ≲ (c , d) = a ≤ c × b ≤ d

cast : ∀ n → natCast ℕ² n ≈ (n , n)
cast zero = refl , refl
cast (suc n) = cong suc (proj₁ (cast n)) , cong suc (proj₂ (cast n))

≲-cast : ∀ {n m} → natCast ℕ² n ≲ natCast ℕ² m → n ≤ m
≲-cast {n} {m} (p , _) = ≡-≤ (proj₁ (cast n)) (proj₁ (cast m)) p
  where ≡-≤ : ∀ {x y u v} → x ≡ u → y ≡ v → x ≤ y → u ≤ v
        ≡-≤ refl refl q = q

cast-≲ : ∀ {n m} → n ≤ m → natCast ℕ² n ≲ natCast ℕ² m
cast-≲ {n} {m} q = ≡-≤ (sym (proj₁ (cast n))) (sym (proj₁ (cast m))) q , ≡-≤ (sym (proj₂ (cast n))) (sym (proj₂ (cast m))) q
  where ≡-≤ : ∀ {x y u v} → x ≡ u → y ≡ v → x ≤ y → u ≤ v
        ≡-≤ refl refl r = r

isStrassenPreorder : IsStrassenPreorder ℕ² _≲_
isStrassenPreorder = record
  { isPreorder = record
      { isEquivalence = CommutativeSemiring.isEquivalence ℕ²
      ; reflexive = λ { (p , q) → NP.≤-reflexive p , NP.≤-reflexive q }
      ; trans = λ { (p , q) (p′ , q′) → NP.≤-trans p p′ , NP.≤-trans q q′ }
      }
  ; natCast-reflects = ≲-cast
  ; natCast-monotone = cast-≲
  ; add-mono = λ { (p , q) (p′ , q′) → NP.+-mono-≤ p p′ , NP.+-mono-≤ q q′ }
  ; mul-mono = λ { (p , q) (p′ , q′) → NP.*-mono-≤ p p′ , NP.*-mono-≤ q q′ }
  ; bounded = λ { (a , b) → (a ℕ.⊔ b) , bnd (NP.m≤m⊔n a b) (NP.m≤n⊔m a b) }
  }
  where
  bnd : ∀ {a b n} → a ≤ n → b ≤ n → (a , b) ≲ natCast ℕ² n
  bnd {n = n} p q = ≡-≤ (sym (proj₁ (cast n))) p , ≡-≤ (sym (proj₂ (cast n))) q
    where ≡-≤ : ∀ {x u v} → u ≡ v → x ≤ u → x ≤ v
          ≡-≤ refl r = r

-- Distinct classes stay incomparable: (1,0) ≰ (0,1) and (0,1) ≰ (1,0).
incomparable : (((1 , 0) ≲ (0 , 1)) → ⊥) × (((0 , 1) ≲ (1 , 0)) → ⊥)
incomparable = (λ { (() , _) }) , (λ { (_ , ()) })
