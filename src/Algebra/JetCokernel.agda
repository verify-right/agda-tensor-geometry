{-# OPTIONS --safe --without-K #-}
-- Coordinates on the cokernel of the jet matrix T_L(B).
--
-- For a Smith form s of B (m rows) over K[t], any coordinate system of coker T_L(B) over the field K has length
-- ℓ with  ℓ + jetDim s L ≡ m·L,  i.e. ℓ = m·L − rank T_L(B).
-- Proof: T_L(B) is equivalent to a partial permutation matrix with jetDim s L ones (`jet-partial-permutation`);
-- `Algebra.KCokernelCoordinates` gives coordinates of length m·L − jetDim s L, and
-- `Algebra.KCoordinateDimension.dimension-unique` identifies every other coordinate system with it.
-- Reference: S. Lang, Linear Algebra, 3rd ed., Springer, 1987, Ch. V §3 (rank–nullity).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Product.Base using (∃; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong)
open import Relation.Binary.Definitions using (DecidableEquality)
open import Relation.Nullary using (yes; no)
module Algebra.JetCokernel {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (_≟_ : DecidableEquality A)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (1≢0 : 𝟙 ≢ 𝟘)
  where

open import Data.Nat.Base using (ℕ; _*_; _+_)
import Algebra.Polynomial.Base isField as PB
open PB using (Ring)
import Algebra.JetToeplitz isField as J
open import Algebra.JetImage isField _≟_ inverse 1≢0 using (jetDim)
open import Algebra.JetRankSmith isField _≟_ inverse 1≢0 using (jet-partial-permutation)
import Algebra.SmithShape PB.polyRing as S
open S using (Smith)
import Matrix.Equivalence Ring as EK
open import Algebra.KCoordinateDimension Ring (λ a → a ≟ 𝟘) inverse 1≢0 using (Sys; dimension-unique)
import Algebra.KCokernelCoordinates Ring (λ a → a ≟ 𝟘) inverse 1≢0 as KC

jet-cokernel-length : ∀ L {m n} {B : _} (s : Smith {m} {n} B) {ℓ} →
  Sys (KC.Coker (J.T L B)) ℓ → ℓ + jetDim s L ≡ m * L
jet-cokernel-length L s S₁ with jet-partial-permutation L s
... | N , E , pp =
  trans (cong (_+ jetDim s L) (dimension-unique S₁ (KC.transport-sys E (KC.pp-sys N pp))))
        (KC.coker-len+r N pp)
