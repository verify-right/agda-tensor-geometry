{-# OPTIONS --safe --without-K #-}
-- The flattening rank of a difunctional relation is its number of classes.
--
-- For a finite relation R ⊆ Fin a × Fin b with R x y ∧ R x′ y ∧ R x′ y′ ⇒ R x y′, regard its 0/1 indicator
-- as a two-leg tensor of shape [a, b] over a finite field. Let n be the number of classes
-- (`Relation.Difunctional.classes`). Then the indicator has a factorization of length n,
-- and every factorization has length ≥ n; so the flattening rank is exactly n.
-- Isolated rows and columns are handled by the partial labels of `Tensor.PartialEqualityRank`.
-- Consumers: code-cut rank of the indicator of a subgroup C ≤ A × B (n = |A_C|·|B_C| / |C|),
-- once `Relation.Difunctional.classes` is applied to the membership table of C.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Tensor.RelationRank {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → _⊗_ x y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base using (_≤_)
open import Data.Bool.Base using (Bool; true; false)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Data.Fin.Properties using (_≟_)
open import Relation.Nullary using (does; yes; no)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; subst)
open import LinearAlgebra.RankTranspose isField inverse nontrivial using (Id)
open import Relation.Difunctional using (Difunctional; Classes; classes)

private
  Fld : CommutativeRing _ _
  Fld = record { isCommutativeRing = isField }
open CommutativeRing Fld using (0#; 1#)
open import Tensor.Finite (CommutativeRing.commutativeSemiring Fld) hiding (Matrix)
open import Tensor.CutRank (CommutativeRing.commutativeSemiring Fld)
open import Tensor.CutLowerBound isField inverse nontrivial using (cat)
import Tensor.PartialEqualityRank isField inverse nontrivial as PE

open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬_)

Id-same : ∀ n (k : Fin n) → Id n k k ≡ 1#
Id-same n k with k ≟ k
... | yes _ = refl
... | no ¬p = ⊥-elim (¬p refl)

Id-diff : ∀ n (k l : Fin n) → ¬ (k ≡ l) → Id n k l ≡ 0#
Id-diff n k l ne with k ≟ l
... | yes e = ⊥-elim (ne e)
... | no _ = refl

bit : Bool → Fin q
bit true  = 1#
bit false = 0#

module _ {a b : ℕ} (R : Fin a → Fin b → Bool) (D : Difunctional R) where
  private C = classes R D
  open Classes C

  -- The indicator tensor of R, with shape [a, b].
  Rel : Tensor (a ∷ b ∷ [])
  Rel (x , y , tt) = bit (R x y)

  π′ : Index (a ∷ []) → Maybe (Fin n)
  π′ (x , tt) = π x
  ρ′ : Index (b ∷ []) → Maybe (Fin n)
  ρ′ (y , tt) = ρ y

  agree-same : ∀ {m m′ : Maybe (Fin n)} {k : Fin n} → m ≡ just k → m′ ≡ just k → PE.agree π′ ρ′ m m′ ≡ 1#
  agree-same {k = k} refl refl = Id-same n k

  true≢false : ∀ {A : Set} → true ≡ false → A
  true≢false ()

  agree-false : ∀ {x y} → R x y ≡ false → PE.agree π′ ρ′ (π x) (ρ y) ≡ 0#
  agree-false {x} {y} h = go (π x) (ρ y) refl refl
    where
    go : ∀ (m m′ : Maybe (Fin n)) → π x ≡ m → ρ y ≡ m′ → PE.agree π′ ρ′ m m′ ≡ 0#
    go nothing _ _ _ = refl
    go (just p) nothing _ _ = refl
    go (just p) (just p′) e e′ with p ≟ p′
    ... | no ne = refl
    ... | yes refl = true≢false (trans (sym (⇐iff e e′)) h)

  -- The indicator equals the partial equality tensor of the classes.
  Rel≈E : Rel ≈ᵗ PE.E π′ ρ′
  Rel≈E (x , y , tt) = trans (value (R x y) refl) (sym (PE.E-coefficient π′ ρ′ (x , tt) (y , tt)))
    where
    value : ∀ r → R x y ≡ r → bit (R x y) ≡ PE.agree π′ ρ′ (π x) (ρ y)
    value true  h with iff⇒ (trans h refl)
    ... | k , px , py = trans (cong bit h) (sym (agree-same px py))
    value false h = trans (cong bit h) (sym (agree-false h))

  -- Upper and lower bounds on the flattening rank.
  relation-factor : Factor {a ∷ []} {b ∷ []} n Rel
  relation-factor with PE.equality-factor π′ ρ′
  ... | factor L Rt e = factor L Rt (λ x → trans (Rel≈E x) (e x))

  relation-lower : ∀ {r} → Factor {a ∷ []} {b ∷ []} r Rel → n ≤ r
  relation-lower F = PE.equality-lower π′ ρ′ (λ k → u k , tt) (λ k → v k , tt) (πu) (ρv) (factor-transport F)
    where
    factor-transport : ∀ {r} → Factor {a ∷ []} {b ∷ []} r Rel → Factor {a ∷ []} {b ∷ []} r (PE.E π′ ρ′)
    factor-transport (factor L Rt e) = factor L Rt (λ x → trans (sym (Rel≈E x)) (e x))
