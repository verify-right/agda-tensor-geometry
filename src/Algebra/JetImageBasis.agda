{-# OPTIONS --safe --without-K #-}
-- A basis of the image of the jet matrix T_L(B) over K, of length jetDim s L.
--
-- For a Smith form s of B over K[t], T_L(B) is equivalent to a partial permutation matrix with jetDim s L ones
-- (`jet-partial-permutation`); `Algebra.KImageBasis` turns this into a basis of the column space.
-- Reference: S. Lang, Linear Algebra, 3rd ed., Springer, 1987, Ch. V §3.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Product.Base using (∃; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Relation.Binary.Definitions using (DecidableEquality)
module Algebra.JetImageBasis {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (_≟_ : DecidableEquality A)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (1≢0 : 𝟙 ≢ 𝟘)
  where

import Algebra.Polynomial.Base isField as PB
open PB using (Ring)
import Algebra.JetToeplitz isField as J
open import Algebra.JetImage isField _≟_ inverse 1≢0 using (jetDim)
open import Algebra.JetRankSmith isField _≟_ inverse 1≢0 using (jet-partial-permutation)
import Algebra.SmithShape PB.polyRing as S
open S using (Smith)
import Algebra.KImageBasis Ring (λ a → a ≟ 𝟘) inverse 1≢0 as KI

-- im T_L(B) has a basis of length jetDim s L.
jet-image-basis : ∀ L {m n} {B : _} (s : Smith {m} {n} B) → KI.ImageBasis (J.T L B) (jetDim s L)
jet-image-basis L s with jet-partial-permutation L s
... | N , E , pp = KI.image-basis E pp
