{-# OPTIONS --safe --without-K #-}
-- An explicit basis of the image of the jet matrix T_L(B), and rank–nullity with it.
--
-- For a Smith form s of B (m rows) over K[t], T_L(B) is equivalent to a partial permutation matrix with jetDim s L ones
-- (`jet-partial-permutation`); `Algebra.KImageBasis.image-basis` gives the image of T_L(B) a basis of jetDim s L columns
-- U⁻¹ e_{ι a}, and `Algebra.JetCokernel.jet-cokernel-length` gives ℓ + jetDim s L ≡ m·L for every cokernel coordinate system of length ℓ.
-- Reference: S. Lang, Linear Algebra, 3rd ed., Springer, 1987, Ch. V §3 (rank–nullity).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Product.Base using (∃; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong)
open import Relation.Binary.Definitions using (DecidableEquality)
open import Relation.Nullary using (yes; no)
module Algebra.JetImageBasis {A : Set}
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

open import Algebra.KImageBasis Ring (λ a → a ≟ 𝟘) inverse 1≢0 using (ImageBasis; image-basis)

-- The image of T_L(B) has an explicit basis of jetDim s L columns.
jet-image-basis : ∀ L {m n} {B : _} (s : Smith {m} {n} B) → ImageBasis (J.T L B) (jetDim s L)
jet-image-basis L s with jet-partial-permutation L s
... | N , E , pp = image-basis E pp
