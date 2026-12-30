{-# OPTIONS --safe --without-K #-}
-- A decidable integer test at a corner. A failed test uses the
-- corresponding signed row to refute the cell in its own cone.
module Algebra.PolyCertDecide where

open import Algebra.Bundles using (CommutativeRing)
open import Algebra.StrassenPreorder using (natCast)
open import Algebra.AsymptoticComparison using (natCast-+)
open import Algebra.PolyCertCone using (Cone; Ref; resp)
open import Algebra.PolyCertInterval using (Expr; den; num)
open import Algebra.PolyCertCompile using (val)
open import Algebra.PolyCertCorner using (Row; Fits; budget; corner)
open import Algebra.PolyCertMixed using (signed-gap)
open import Data.Nat.Base using (ℕ; suc; _≤_; _<_; _∸_) renaming (_+_ to _+ₙ_; _*_ to _*ₙ_)
import Data.Nat.Properties as N
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Product.Base using (_,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Nullary using (yes; no)
open import Relation.Binary.PropositionalEquality.Core as P using (_≡_)
open import Level using (_⊔_)

module _ {c ℓ} (K : CommutativeRing c ℓ) {I : Set} (x : I → CommutativeRing.Carrier K) where
  open CommutativeRing K
  open import Algebra.Properties.Ring ring using (-‿anti-homo-+)
  private
    nat = natCast commutativeSemiring
    v = val commutativeSemiring x
    cast : ∀ {i j} → i ≡ j → nat i ≈ nat j
    cast P.refl = refl

    neg : ∀ i j w → w +ₙ i ≡ j → nat i - nat j ≈ - nat w
    neg i j w eq = trans (+-congˡ (-‿cong (trans (sym (cast eq)) (natCast-+ commutativeSemiring w i))))
      (trans (+-congˡ (-‿anti-homo-+ (nat w) (nat i)))
        (trans (sym (+-assoc (nat i) (- nat i) (- nat w)))
          (trans (+-congʳ (-‿inverseʳ (nat i))) (+-identityˡ (- nat w)))))

    fail : ∀ {Γ} i j → i < j → Cone K x Γ (nat i - nat j) → Ref K x Γ
    fail i j lt gap = w , resp (neg i j (suc w) eq) gap
      where
      w = j ∸ suc i
      eq : suc w +ₙ i ≡ j
      eq = P.trans (P.cong suc (N.+-comm w i)) (N.m+[n∸m]≡n lt)

  diff : Row I → Carrier
  diff (p , q) = v p - v q

  module _ {Γ : Carrier → Set (c ⊔ ℓ)} (N b M h : ℕ) (bp : 1 ≤ b) (t : I → ℕ)
    (top : ∀ i → t i +ₙ h ≤ b *ₙ M)
    (lo : ∀ i → Cone K x Γ (nat b * x i - nat (t i)))
    (hi : ∀ i → Cone K x Γ (nat (t i +ₙ h) - nat b * x i)) where

    decide : (rs : List (Row I)) → budget N M h rs ≤ b →
      All (λ r → Cone K x Γ (diff r)) rs → All (Fits N b t) rs ⊎ Ref K x Γ
    decide [] _ [] = inj₁ []
    decide ((p , q) ∷ rs) size (g ∷ gs)
      with (den b p *ₙ num b t q) N.≤? (den b q *ₙ num b (λ i → t i +ₙ h) p)
    ... | no bad = inj₂ (fail _ _ (N.≰⇒> bad) (signed-gap K x b h t lo hi p q g))
    ... | yes ok with decide rs (N.≤-trans (N.m≤n+m _ _) size) gs
    ...   | inj₂ ref = inj₂ ref
    ...   | inj₁ rest = inj₁ (corner N b M h t p q bp top (N.≤-trans (N.m≤m+n _ _) size) ok ∷ rest)
