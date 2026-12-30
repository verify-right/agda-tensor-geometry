{-# OPTIONS --safe --without-K #-}
-- Mixed monomials, including repeated variables, are products in Expr.
-- For each expression p we bound den(p) · p(x) by the two integer
-- numerators. The negative side of a row uses the lower endpoint.
module Algebra.PolyCertMixed where

open import Algebra.Bundles using (CommutativeRing)
open import Algebra.StrassenPreorder using (natCast)
open import Algebra.AsymptoticComparison using (natCast-*)
open import Algebra.PolyCertCone using (Cone; nn-var; nn-nat; nn-mul)
open import Algebra.PolyCertInterval using (Expr; lit; var; _⊞_; _⊠_; den; num)
open import Algebra.PolyCertCompile using (val)
open import Algebra.PolyCertSandwich
open import Data.Nat.Base using (ℕ) renaming (_+_ to _+ₙ_; _*_ to _*ₙ_)
open import Level using (_⊔_)

module _ {c ℓ} (K : CommutativeRing c ℓ) {I : Set} (x : I → CommutativeRing.Carrier K) where
  open CommutativeRing K
  private
    nat = natCast commutativeSemiring
    v = val commutativeSemiring x
    open import Algebra.Properties.CommutativeSemigroup *-commutativeSemigroup using (medial)
    factor : ∀ d e a → nat e * (nat d * a) ≈ nat (d *ₙ e) * a
    factor d e a = trans (sym (*-assoc (nat e) (nat d) a))
      (*-congʳ (trans (*-comm (nat e) (nat d)) (sym (natCast-* commutativeSemiring d e))))

    join : ∀ d e a f → nat e * (nat d * a) + nat d * (nat e * f) ≈ nat (d *ₙ e) * (a + f)
    join d e a f = trans (+-cong (factor d e a)
        (trans (sym (*-assoc (nat d) (nat e) f)) (*-congʳ (sym (natCast-* commutativeSemiring d e)))))
      (sym (distribˡ (nat (d *ₙ e)) a f))

  module _ {Γ : Carrier → Set (c ⊔ ℓ)} (b h : ℕ) (t : I → ℕ)
    (lo : ∀ i → Cone K x Γ (nat b * x i - nat (t i)))
    (hi : ∀ i → Cone K x Γ (nat (t i +ₙ h) - nat b * x i)) where
    private
      u = λ i → t i +ₙ h
      d = den {I} b
      scale = λ k → exact K x {Γ} k

    enclose : ∀ p → Sandwich K x {Γ} (num b t p) (nat (d p) * v p) (num b u p)
    enclose (var i) = wrap (b *ₙ 1) (nn-mul (nn-nat b) (nn-var i)) (lo i) (hi i)
    enclose (lit k) = change K x (sym (trans (*-congʳ (+-identityʳ 1#)) (*-identityˡ (nat k)))) (scale k)
    enclose (p ⊞ q) = change K x (join (d p) (d q) (v p) (v q))
      (plus-box K x (times-box K x (scale (d q)) (enclose p)) (times-box K x (scale (d p)) (enclose q)))
    enclose (p ⊠ q) = change K x (trans (medial (nat (d p)) (v p) (nat (d q)) (v q))
      (*-congʳ (sym (natCast-* commutativeSemiring (d p) (d q))))) (times-box K x (enclose p) (enclose q))

    signed-gap : ∀ p q → Cone K x Γ (v p - v q) →
      Cone K x Γ (nat (d q *ₙ num b u p) - nat (d p *ₙ num b t q))
    signed-gap p q premise = chain K x (Sandwich.upper left)
      (chain K x middle (Sandwich.lower right))
      where
      left = times-box K x (scale (d q)) (enclose p)
      right = times-box K x (scale (d p)) (enclose q)
      middle : Cone K x Γ (nat (d q) * (nat (d p) * v p) - nat (d p) * (nat (d q) * v q))
      middle = Algebra.PolyCertCone.resp
        (+-cong (sym (factor (d p) (d q) (v p)))
          (-‿cong (trans (*-congʳ (natCast-* commutativeSemiring (d p) (d q)))
                         (*-assoc (nat (d p)) (nat (d q)) (v q)))))
        (scale-gap K x (nn-nat (d p *ₙ d q)) premise)
