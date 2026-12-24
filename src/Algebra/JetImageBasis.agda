{-# OPTIONS --safe --without-K #-}
-- A basis of the image of the jet matrix T_L(B) over K, of length jetDim s L.
--
-- For a Smith form s of B over K[t], T_L(B) is equivalent to a partial permutation matrix with jetDim s L ones
-- (`jet-partial-permutation`); `Algebra.KImageBasis` turns this into a basis of the column space.
-- Reference: S. Lang, Linear Algebra, 3rd ed., Springer, 1987, Ch. V §3.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Product.Base using (∃; _,_; proj₁; proj₂)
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
import Algebra.KCoordinateDimension Ring (λ a → a ≟ 𝟘) inverse 1≢0 as KC
import Algebra.KCokernelCoordinates Ring (λ a → a ≟ 𝟘) inverse 1≢0 as KA

-- im T_L(B) has a basis of length jetDim s L.
jet-image-basis : ∀ L {m n} {B : _} (s : Smith {m} {n} B) → KI.ImageBasis (J.T L B) (jetDim s L)
jet-image-basis L s with jet-partial-permutation L s
... | N , E , pp = KI.image-basis E pp

-- Explicit columns.  Let T_L(B) ~ N (equivalence E, left factor U) with N a partial permutation matrix (ι, κ).
-- Then the basis vectors are the columns  U⁻¹ e_{ι a},  a < jetDim s L, of the inverse of the left factor.
private
  jp : ∀ L {m n} {B : _} (s : Smith {m} {n} B) → _
  jp L s = jet-partial-permutation L s

-- The a-th basis column: U⁻¹ e_{ι a}.
jet-column : ∀ L {m n} {B : _} (s : Smith {m} {n} B) → _
jet-column L s = KI.image-col (proj₁ (proj₂ (jp L s))) (proj₂ (proj₂ (jp L s)))

-- Each column lies in the image: it equals T_L(B) x for x = V e_{κ a}.
jet-column-membership : ∀ L {m n} {B : _} (s : Smith {m} {n} B) a →
  ∃ λ x → jet-column L s a KC.≋ KA.act (J.T L B) x
jet-column-membership L s = KI.image-membership (proj₁ (proj₂ (jp L s))) (proj₂ (proj₂ (jp L s)))

-- The columns are linearly independent.
jet-column-independent : ∀ L {m n} {B : _} (s : Smith {m} {n} B) (c : _ → A) →
  KC.colsum _ (λ a → KC._·_ (c a) (jet-column L s a)) KC.≋ KC.O → ∀ a → c a ≡ 𝟘
jet-column-independent L s = KI.image-independent (proj₁ (proj₂ (jp L s))) (proj₂ (proj₂ (jp L s)))

-- The columns span the image: T_L(B) x = Σ cₐ · (a-th column) with cₐ = (V⁻¹ x)(κ a).
jet-column-span : ∀ L {m n} {B : _} (s : Smith {m} {n} B) x →
  ∃ λ c → KA.act (J.T L B) x KC.≋ KC.colsum _ (λ a → KC._·_ (c a) (jet-column L s a))
jet-column-span L s = KI.image-span (proj₁ (proj₂ (jp L s))) (proj₂ (proj₂ (jp L s)))
