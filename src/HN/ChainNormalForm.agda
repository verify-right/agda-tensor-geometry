{-# OPTIONS --safe --without-K #-}
-- Canonical form of finite chains in a valued lattice.
--
-- A `Chain` is a list x₀ ≤ x₁ ≤ … ≤ xₙ. `normalize` removes every element whose valuation equals
-- that of its successor (such elements are ≈-equal when the valuation is strict), keeping the
-- later representative's predecessor. Results:
--   `normalize-strict`  normalize of a chain is a `StrictChain`: val x < val y between neighbours;
--   `normalize-id`      a strict chain is fixed by normalize (so normalize is idempotent);
--   `normalize-head`    the first element is preserved.
-- The graded rank profile of a strict chain has positive ranks val y − val x; this is the
-- lattice-level counterpart of `HN.TypeNormalForm` (rank-0 pieces removed).
open import Relation.Binary.Lattice.Bundles using (Lattice)
module HN.ChainNormalForm {c ℓ₁ ℓ₂} (L : Lattice c ℓ₁ ℓ₂) where

open Lattice L renaming (Carrier to A)
open import Data.List.Base using (List; []; _∷_)
open import Data.Nat.Base as ℕ using (ℕ) renaming (_<_ to _<ₙ_; _≤_ to _≤ₙ_)
open import Data.Nat.Properties as ℕP using (_≟_; ≤∧≢⇒<; <-irrefl)
open import Data.Product.Base using (_,_; ∃; proj₂)
open import Level using (_⊔_)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (yes; no)
open import Relation.Binary.PropositionalEquality as PE using (_≡_)
open import Lattice.Valued L using (Valuation; module Valuation)

module Core (V : Valuation) where
  open Valuation V

  data Chain : List A → Set (c ⊔ ℓ₂) where
    nil  : Chain []
    one  : ∀ x → Chain (x ∷ [])
    step : ∀ {x y ys} → x ≤ y → Chain (y ∷ ys) → Chain (x ∷ y ∷ ys)

  data StrictChain : List A → Set (c ⊔ ℓ₂) where
    nil  : StrictChain []
    one  : ∀ x → StrictChain (x ∷ [])
    step : ∀ {x y ys} → x ≤ y → val x <ₙ val y → StrictChain (y ∷ ys) → StrictChain (x ∷ y ∷ ys)

  cons : A → List A → List A
  cons x [] = x ∷ []
  cons x (y ∷ ys) with val x ≟ val y
  ... | yes _ = x ∷ ys
  ... | no _  = x ∷ y ∷ ys

  normalize : List A → List A
  normalize [] = []
  normalize (x ∷ xs) = cons x (normalize xs)

  head-cons : ∀ x ys → ∃ λ t → cons x ys ≡ x ∷ t
  head-cons x [] = [] , PE.refl
  head-cons x (y ∷ ys) with val x ≟ val y
  ... | yes _ = ys , PE.refl
  ... | no _  = y ∷ ys , PE.refl

  normalize-head : ∀ x xs → ∃ λ t → normalize (x ∷ xs) ≡ x ∷ t
  normalize-head x xs = head-cons x (normalize xs)

  cons-strict : ∀ {x y ys} → x ≤ y → StrictChain (y ∷ ys) → StrictChain (cons x (y ∷ ys))
  cons-strict {x} {y} x≤y (one _) with val x ≟ val y
  ... | yes _ = one x
  ... | no ne = step x≤y (≤∧≢⇒< (val-mono x≤y) ne) (one y)
  cons-strict {x} {y} x≤y (step {y = z} y≤z lt s) with val x ≟ val y
  ... | yes e = step (trans x≤y y≤z) (PE.subst (_<ₙ val z) (PE.sym e) lt) s
  ... | no ne = step x≤y (≤∧≢⇒< (val-mono x≤y) ne) (step y≤z lt s)

  normalize-strict : ∀ {xs} → Chain xs → StrictChain (normalize xs)
  normalize-strict nil = nil
  normalize-strict (one x) = one x
  normalize-strict (step {x} {y} {ys} x≤y ch) =
    PE.subst (λ l → StrictChain (cons x l)) (PE.sym (proj₂ (normalize-head y ys)))
      (cons-strict x≤y (PE.subst StrictChain (proj₂ (normalize-head y ys)) (normalize-strict ch)))

  cons-fixed : ∀ {x y ys} → val x <ₙ val y → cons x (y ∷ ys) ≡ x ∷ y ∷ ys
  cons-fixed {x} {y} lt with val x ≟ val y
  ... | yes e = ⊥-elim (<-irrefl e lt)
  ... | no _ = PE.refl

  normalize-id : ∀ {xs} → StrictChain xs → normalize xs ≡ xs
  normalize-id nil = PE.refl
  normalize-id (one x) = PE.refl
  normalize-id (step {x} {y} {ys} x≤y lt s) = PE.trans (PE.cong (cons x) (normalize-id s)) (cons-fixed lt)

  -- the valuation of the last element is preserved
  lastv : A → List A → ℕ
  lastv x [] = val x
  lastv x (y ∷ ys) = lastv y ys

  -- dropping a duplicate head does not change the last valuation
  lastv-drop : ∀ x y t → val x ≡ val y → lastv x t ≡ lastv y t
  lastv-drop x y [] e = e
  lastv-drop x y (z ∷ t) e = PE.refl

  normalize-last : ∀ x xs t → normalize (x ∷ xs) ≡ x ∷ t → lastv x t ≡ lastv x xs
  normalize-last x [] [] _ = PE.refl
  normalize-last x [] (_ ∷ _) ()
  normalize-last x (y ∷ ys) t eq with normalize-head y ys
  ... | t′ , ey with PE.subst (λ l → cons x l ≡ x ∷ t) ey eq
  ...   | eq′ with val x ≟ val y | PE.subst (λ l → cons x l ≡ x ∷ t) ey eq
  normalize-last x (y ∷ ys) t eq | t′ , ey | eq′ | yes e | q with PE.cong tailL q
    where tailL : List A → List A
          tailL [] = []
          tailL (_ ∷ l) = l
  ... | tt = PE.trans (PE.cong (lastv x) (PE.sym tt)) (PE.trans (lastv-drop x y t′ e) (normalize-last y ys t′ ey))
  normalize-last x (y ∷ ys) t eq | t′ , ey | eq′ | no _ | q with PE.cong tailL q
    where tailL : List A → List A
          tailL [] = []
          tailL (_ ∷ l) = l
  ... | tt = PE.trans (PE.cong (lastv x) (PE.sym tt)) (normalize-last y ys t′ ey)
