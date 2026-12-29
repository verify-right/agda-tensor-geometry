{-# OPTIONS --safe --without-K #-}
-- The coefficient inequality of a polynomial block, from natural-number coefficients.
--
-- In a Strassen semiring (`Algebra.StrassenPreorder.IsStrassenPreorder`, order ≲, flipped to ≳) with the
-- nonzero predicate  NZ k = (1 ≲ k),  let every rule  a·X^p ≳ b·X^q  have coefficients a = ⟨α⟩, b = ⟨β⟩
-- with α, β ∈ ℕ (`NatRules`).  The product premise A·X^P ≳ B·X^Q of a multiplier certificate then has
-- natural coefficients A = ⟨A′⟩, B = ⟨B′⟩ (`product-nat`), and the coefficient condition
--   B·a^(m+1) ≳ A·b^(m+1)     (`Arithmetic.PolynomialBlockTheorem.CoefOK`)
-- follows from the inequality  A′·β^(m+1) ≤ B′·α^(m+1)  in ℕ (`coef-from-nat`).  `termChoice` assembles the
-- `TermChoice` of one multinomial term.  Hypotheses beyond IsStrassenPreorder: 0 ≲ b for all b, which makes
-- NZ closed under addition (it holds in every Strassen semiring, where 0 restricts to every element).
-- The numeric inequality A′/B′ ≤ (α/β)^(m+1) is stated in ℕ by cross-multiplication, as in
-- `Arithmetic.RationalPowerOrder`; the rule list supplies A′, B′ through `product-nat`.
module Arithmetic.TermCoefficient where

open import Algebra.Bundles using (CommutativeSemiring)
open import Algebra.StrassenPreorder using (IsStrassenPreorder; natCast)
open import Algebra.AsymptoticComparison using (natCast-*)
open import Algebra.AsymptoticCatalytic using (monotone)
open import Relation.Binary.Core using (Rel)
open import Level using (_⊔_; Lift; lift)
open import Function.Base using (flip)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Product.Base using (∃; _×_; _,_; proj₁; proj₂)
open import Data.List.Base using (List; []; _∷_; map)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-map⁻)
open import Data.List.Relation.Unary.All as All using (All; []; _∷_)
open import Data.Vec.Base using (Vec)
import Data.Vec.Relation.Unary.All as VAll
open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_)
open import Arithmetic.CatalyticMonomial using (Mono; MultiplierCert; Psum; Qsum; Term)
import Arithmetic.MonomialCatalyst
import Arithmetic.PolynomialBlockTheorem as PBT

module _ {c ℓ ℓ′} (R : CommutativeSemiring c ℓ) {_≲_ : Rel (CommutativeSemiring.Carrier R) ℓ′}
         (S : IsStrassenPreorder R _≲_) (0-least : ∀ b → CommutativeSemiring.0# R ≲ b) where
  open CommutativeSemiring R
  open IsStrassenPreorder S
  private
    nat = natCast R
    _≳_ = flip _≲_
    M = monotone R S

  module MC = Arithmetic.MonomialCatalyst R _≳_
  open import Algebra.CatalyticOrder R _≳_ using (pow)
  open import Relation.Binary.Reasoning.Setoid setoid

  -- NZ k = 1 ≲ k is closed under 1, products and left sums.
  NZ : Carrier → Set (c ⊔ ℓ ⊔ ℓ′)
  NZ k = Lift (c ⊔ ℓ) (1# ≲ k)

  nz-one : NZ 1#
  nz-one = lift ≲-refl

  nz-mul : ∀ {a b} → NZ a → NZ b → NZ (a * b)
  nz-mul (lift ha) (lift hb) = lift (≲-trans (≲-reflexive (sym (*-identityˡ 1#))) (mul-mono ha hb))

  nz-add : ∀ {a b} → NZ a → NZ (a + b)
  nz-add {a} {b} (lift ha) = lift (≲-trans (≲-reflexive (sym (+-identityʳ 1#))) (add-mono ha (0-least b)))

  pow-cong : ∀ {x y} → x ≈ y → ∀ k → pow x k ≈ pow y k
  pow-cong e zero = refl
  pow-cong e (suc k) = *-cong e (pow-cong e k)

  nat-pow : ∀ β k → pow (nat β) k ≈ nat (β ℕ.^ k)
  nat-pow β zero = sym (+-identityʳ 1#)
  nat-pow β (suc k) = trans (*-cong refl (nat-pow β k)) (sym (natCast-* R β (β ℕ.^ k)))

  -- Rules with natural coefficients.
  module _ {n} (X : Vec Carrier n) where
    NatRules : List (MC.Rule M NZ nz-one nz-mul nz-add X) → Set (c ⊔ ℓ ⊔ ℓ′)
    NatRules rules = ∀ {r} → r ∈ rules → ∃ λ α → ∃ λ β → MC.Rule.a r ≈ nat α × MC.Rule.b r ≈ nat β

    module _ (nzX : VAll.All NZ X) (rules : List (MC.Rule M NZ nz-one nz-mul nz-add X)) where

      premise : ∀ ts → All (λ t → proj₂ t ∈ map MC.Rule.rel rules) ts → _
      premise = MC.premise-product M NZ nz-one nz-mul nz-add X nzX rules

      -- The coefficients of the product premise are natural numbers.
      product-nat : NatRules rules → ∀ ts (ms : All (λ t → proj₂ t ∈ map MC.Rule.rel rules) ts) →
        ∃ λ A′ → ∃ λ B′ → proj₁ (premise ts ms) ≈ nat A′ × proj₁ (proj₂ (premise ts ms)) ≈ nat B′
      product-nat nr [] [] = 1 , 1 , sym (+-identityʳ 1#) , sym (+-identityʳ 1#)
      product-nat nr ((k , pp , qq) ∷ ts) (mem ∷ ms) with product-nat nr ts ms
      ... | A′ , B′ , eA , eB with nr (proj₁ (proj₂ (∈-map⁻ MC.Rule.rel mem)))
      ... | α , β , ea , eb =
        (α ℕ.^ k) ℕ.* A′ , (β ℕ.^ k) ℕ.* B′ ,
        trans (*-cong (trans (pow-cong ea k) (nat-pow α k)) eA) (sym (natCast-* R (α ℕ.^ k) A′)) ,
        trans (*-cong (trans (pow-cong eb k) (nat-pow β k)) eB) (sym (natCast-* R (β ℕ.^ k) B′))

      -- B·a^(m+1) ≳ A·b^(m+1) from  A′·β^(m+1) ≤ B′·α^(m+1)  in ℕ.
      coef-from-nat : NatRules rules → ∀ {u v} (C : MultiplierCert (map MC.Rule.rel rules) u v) {a b α β} →
        a ≈ nat α → b ≈ nat β →
        (∀ A′ B′ → proj₁ (premise (MultiplierCert.terms C) (MultiplierCert.members C)) ≈ nat A′ →
                   proj₁ (proj₂ (premise (MultiplierCert.terms C) (MultiplierCert.members C))) ≈ nat B′ →
                   A′ ℕ.* β ℕ.^ suc (MultiplierCert.power-pred C) ℕ.≤ B′ ℕ.* α ℕ.^ suc (MultiplierCert.power-pred C)) →
        PBT.CoefOK R _≳_ M NZ nz-one nz-mul nz-add X nzX rules C a b
      coef-from-nat nr C {a} {b} {α} {β} ea eb h with product-nat nr (MultiplierCert.terms C) (MultiplierCert.members C)
      ... | A′ , B′ , eA , eB =
        ≲-trans (≲-reflexive (trans (*-cong eA (trans (pow-cong eb m′) (nat-pow β m′))) (sym (natCast-* R A′ (β ℕ.^ m′)))))
        (≲-trans (natCast-monotone (h A′ B′ eA eB))
                 (≲-reflexive (trans (natCast-* R B′ (α ℕ.^ m′)) (sym (*-cong eB (trans (pow-cong ea m′) (nat-pow α m′)))))))
        where m′ = suc (MultiplierCert.power-pred C)

      -- The data of one multinomial term, with natural coefficients.
      termChoice : NatRules rules → ∀ {x y} (u v : Mono n) (C : MultiplierCert (map MC.Rule.rel rules) u v) {a b α β} →
        NZ a → x ≈ a * MC.monv X u → y ≈ b * MC.monv X v → a ≈ nat α → b ≈ nat β →
        (∀ A′ B′ → proj₁ (premise (MultiplierCert.terms C) (MultiplierCert.members C)) ≈ nat A′ →
                   proj₁ (proj₂ (premise (MultiplierCert.terms C) (MultiplierCert.members C))) ≈ nat B′ →
                   A′ ℕ.* β ℕ.^ suc (MultiplierCert.power-pred C) ℕ.≤ B′ ℕ.* α ℕ.^ suc (MultiplierCert.power-pred C)) →
        PBT.TermChoice R _≳_ M NZ nz-one nz-mul nz-add X nzX rules x y
      termChoice nr u v C {a} {b} {α} {β} nza tx ty ea eb h = record
        { u = u ; v = v ; cert = C ; a = a ; b = b ; nza = nza ; term-eq = tx ; target-eq = ty
        ; coef = coef-from-nat nr C {a} {b} {α} {β} ea eb h }
