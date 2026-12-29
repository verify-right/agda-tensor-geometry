{-# OPTIONS --safe --without-K #-}
-- Combine independently powered certificates for the terms of a sum.
-- Related Lean statement in PaperLib, Order.IsCatalyticLe.add.
open import Algebra.Bundles using (CommutativeSemiring)
open import Relation.Binary.Core using (Rel)
open import Level using (_⊔_)
module Algebra.CatalyticSum {c ℓ p} (R : CommutativeSemiring c ℓ)
  (_≲_ : Rel (CommutativeSemiring.Carrier R) p) where

open CommutativeSemiring R
open import Algebra.CatalyticOrder R _≲_
open import Data.Nat.Base using (suc)
open import Data.Product.Base using (_,_)

module _ (M : Monotone) (NZ : Carrier → Set (c ⊔ ℓ ⊔ p))
  (one : NZ 1#) (mul : ∀ {a b} → NZ a → NZ b → NZ (a * b))
  (add : ∀ {a b} → NZ a → NZ (a + b)) where

  open Monotone M
  open Nonzero M NZ one mul add

  prefix : ∀ a {x y} → Cat x y → Cat (a + x) (a + y)
  prefix a {x} {y} (k , nz , h) = k , nz ,
    chain (incl (distribʳ k a x)) (chain (+-monoʳ (a * k) h) (incl (sym (distribʳ k a y))))

  combine : ∀ {x y u v} → Cat x y → Cat u v → Cat (x + u) (y + v)
  combine {x} {y} {u} {v} f g = cat-trans (prefix x g)
    (cat-trans (cat-of-≳ (incl (+-comm x v)))
      (cat-trans (prefix v f) (cat-of-≳ (incl (+-comm v y)))))

  root : ∀ x y n → NZ x → Cat (pow x (suc n)) (pow y (suc n)) → Cat x y
  root x y n nx (k , nk , h) with split-catalyst x y n
  ... | m , hx , hy = (c₀ * k) , mul (catalyst-nz nx y n) nk ,
    chain (incl (split x (pow x (suc n)) hx))
      (chain (+-monoʳ (m * k) h) (incl (sym (split y (pow y (suc n)) hy))))
    where
    c₀ = catalyst x y n
    split : ∀ a b → a * c₀ ≈ m + b → a * (c₀ * k) ≈ m * k + b * k
    split a b eq = trans (sym (*-assoc a c₀ k)) (trans (*-cong eq refl) (distribʳ k m b))
