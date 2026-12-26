{-# OPTIONS --safe --without-K #-}
-- The column sign product is nonzero on words with distinct letters in every column.
--
-- Converse of `Arithmetic.SpechtVector.column-vector-distinct`.  The sign ε(u) = ∏_{i<j} sgn(u_j − u_i) of a word
-- u with pairwise different letters is a product of factors ±1, hence nonzero in ℤ.  The column product of a
-- word whose columns are injective is the product of the signs of its columns.
module Arithmetic.SpechtColumnsNonzero where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_)
open import Data.Fin.Base using (Fin; zero; suc; _↑ˡ_; _↑ʳ_; _<_)
open import Data.Fin.Properties using (<-cmp; suc-injective)
open import Data.Vec.Base using (Vec; []; _∷_; lookup; take; drop)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Integer.Base as ZB using (ℤ; +_)
import Data.Integer.Properties as Z
open import Relation.Nullary using (¬_)
open import Relation.Binary.Definitions using (Tri; tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)

open import Matrix.Determinant.Sign Z.+-*-commutativeRing using (ε; Pr; sgn; sgn-<; sgn->)
open import Tensor.WordBasis using (Word)
open import Tensor.SpechtColumns using (size; column-vector)
open import Arithmetic.SpechtVector using (rect; box; ColumnsDistinct)

private
  nonzero-* : ∀ {x y : ℤ} → ¬ x ≡ + 0 → ¬ y ≡ + 0 → ¬ x ZB.* y ≡ + 0
  nonzero-* {x} {y} nx ny e with Z.i*j≡0⇒i≡0∨j≡0 x e
  ... | inj₁ z = nx z
  ... | inj₂ z = ny z

sgn-nonzero : ∀ {m} {a b : Fin m} → ¬ a ≡ b → ¬ sgn a b ≡ + 0
sgn-nonzero {a = a} {b} ne = go (<-cmp a b)
  where
  go : Tri (a < b) (a ≡ b) (b < a) → ¬ sgn a b ≡ + 0
  go (tri< a<b _ _) e = case (trans (sym e) (sgn-< a<b))
    where case : + 0 ≡ + 1 → ⊥
          case ()
  go (tri≈ _ e _) _ = ne e
  go (tri> _ _ b<a) e = case (trans (sym e) (sgn-> b<a))
    where case : + 0 ≡ ZB.- (+ 1) → ⊥
          case ()

-- Pr a v ≠ 0 when a does not occur in v.
Pr-nonzero : ∀ {m d} (a : Fin m) (v : Vec (Fin m) d) → (∀ j → ¬ lookup v j ≡ a) → ¬ Pr a v ≡ + 0
Pr-nonzero a [] _ = λ ()
Pr-nonzero a (b ∷ v) fresh = nonzero-* (sgn-nonzero (λ e → fresh zero (sym e))) (Pr-nonzero a v (λ j → fresh (suc j)))

-- A word with pairwise different letters has nonzero sign.
ε-nonzero : ∀ {m d} (u : Vec (Fin m) d) → (∀ i j → lookup u i ≡ lookup u j → i ≡ j) → ¬ ε u ≡ + 0
ε-nonzero [] _ = λ ()
ε-nonzero (a ∷ v) inj = nonzero-* (Pr-nonzero a v (λ j e → case (inj (suc j) zero e)))
  (ε-nonzero v (λ i j e → suc-injective (inj (suc i) (suc j) e)))
  where
  case : ∀ {n} {j : Fin n} → suc j ≡ zero → ⊥
  case ()

private
  lookup-take : ∀ {A : Set} m {n} (x : Vec A (m + n)) (i : Fin m) → lookup (take m x) i ≡ lookup x (i ↑ˡ n)
  lookup-take zero x ()
  lookup-take (suc m) (y ∷ x) zero = refl
  lookup-take (suc m) (y ∷ x) (suc i) = lookup-take m x i

  lookup-drop : ∀ {A : Set} m {n} (x : Vec A (m + n)) (i : Fin n) → lookup (drop m x) i ≡ lookup x (m ↑ʳ i)
  lookup-drop zero x i = refl
  lookup-drop (suc m) (y ∷ x) i = lookup-drop m x i

-- If the letters of w are distinct in every column, the column product is nonzero.
distinct⇒nz : ∀ a k (w : Word a (size (rect a k))) → ColumnsDistinct a k w → ¬ column-vector a (rect a k) w ≡ + 0
distinct⇒nz a zero w dist = λ ()
distinct⇒nz a (suc k) w dist = nonzero-*
  (ε-nonzero (take a w) (λ i j e → dist zero i j (trans (sym (lookup-take a w i)) (trans e (lookup-take a w j)))))
  (distinct⇒nz a k (drop a w) (λ c r r′ e → dist (suc c) r r′
    (trans (sym (lookup-drop a w (box {a} {k} c r))) (trans e (lookup-drop a w (box {a} {k} c r′))))))
