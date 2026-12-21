{-# OPTIONS --safe --without-K #-}
-- Eto, The Integers We Thought We Knew, Appendix A.2.1 (P3).
-- https://hexagonmath.org/pdf/2612.04265v1#page=46
-- Telescope a one-leg estimate. Each leg may have a different cost.
open import Algebra.Bundles using (CommutativeMonoid)
module Arithmetic.PlacementMotion {c e o} (M : CommutativeMonoid c e)
  (let open CommutativeMonoid M)
  (_≤_ : Carrier → Carrier → Set o)
  (ref : ∀ {x y} → x ≈ y → x ≤ y)
  (chain : ∀ {x y z} → x ≤ y → y ≤ z → x ≤ z)
  (mono : ∀ {x y u v} → x ≤ y → u ≤ v → (x ∙ u) ≤ (y ∙ v))
  {p} {P : Set p} where

open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base as F using (Fin)
open import Data.Vec.Functional using (Vector; _∷_; tail)
open import Relation.Binary.PropositionalEquality as E using (_≡_; _≢_; cong)
import Agda.Primitive
import Data.Empty

Cost : ℕ → Set (Agda.Primitive._⊔_ p c)
Cost n = Fin n → P → P → Carrier

Local : ∀ {n} → (Vector P n → Carrier) → Cost n → Set _
Local f d = ∀ i x y → (∀ j → j ≢ i → x j ≡ y j) →
  f x ≤ (d i (x i) (y i) ∙ f y)

total : ∀ {n} → Cost n → Vector P n → Vector P n → Carrier
total {zero} d x y = ε
total {suc n} d x y = d F.zero (x F.zero) (y F.zero) ∙
  total (λ i → d (F.suc i)) (tail x) (tail y)

motion : ∀ {n} (f : Vector P n → Carrier) (d : Cost n) →
  (∀ x y → (∀ i → x i ≡ y i) → f x ≈ f y) → Local f d →
  ∀ x y → f x ≤ (total d x y ∙ f y)
motion {zero} f d ext step x y = ref (trans (ext x y (λ ())) (sym (identityˡ _)))
motion {suc n} f d ext step x y = chain (step F.zero x (a ∷ tail x)
  (λ { F.zero ne → Data.Empty.⊥-elim (ne E.refl) ; (F.suc j) _ → E.refl }))
  (chain (mono (ref refl) (motion g (λ i → d (F.suc i))
    (λ u v eq → ext _ _ (λ { F.zero → E.refl ; (F.suc i) → eq i }))
    local (tail x) (tail y)))
    (ref (trans (sym (assoc _ _ _)) (∙-cong refl (ext (a ∷ tail y) y
      (λ { F.zero → E.refl ; (F.suc i) → E.refl }))))))
  where
  a = y F.zero
  g : Vector P n → Carrier
  g u = f (a ∷ u)
  local : Local g (λ i → d (F.suc i))
  local i u v eq = step (F.suc i) (a ∷ u) (a ∷ v)
    (λ { F.zero _ → E.refl ; (F.suc j) ne → eq j (λ e → ne (cong F.suc e)) })
