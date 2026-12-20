{-# OPTIONS --safe --without-K #-}
-- Price of a balanced binary sum.
--
-- Setting. V carries an addition with a two-sided zero and decidable equality with zero.
-- A price F : V → W takes values in a preorder W with an addition ⊕, a zero 0W and an upper
-- bound ⊔ (least upper bound law only). The one-step law is
--     F(x + y) ≲ (F x ⊔ F y) ⊕ c     whenever x, y and x + y are nonzero,
-- with 0W ≲ c.
--
-- Result (`balanced-price`). Let t be a binary sum tree of depth at most d; it has at most 2^d
-- leaves (`leaves-≤`). If every nonzero leaf has price ≲ b and the total is nonzero, then
--     F(Σ t) ≲ b ⊕ d·c,
-- where d·c = c ⊕ (⋯ ⊕ (c ⊕ 0W)) is `SumLaw._·_` from `Arithmetic.CRTPriceBound`.
-- Zero subtrees are handled by case analysis on the decidable zero test: a zero summand is
-- dropped (x + 0 = x, 0 + y = y), which costs nothing, and the bound is weakened by u ≲ u ⊕ c.
--
-- Assumptions on W, all satisfied by an ordered abelian group (e.g. ℤ or ℝ with max):
--   ⊕ monotone, u ≲ u ⊕ 0W, (u ⊕ v) ⊕ w ≲ u ⊕ (w ⊕ v), and ⊔ a least upper bound.
-- Compared with the linear bound n·B of `SumLaw.uniform-sum-law`, a balanced tree of n = 2^d
-- leaves pays the additive overhead c only d = log₂ n times.
--
-- A standard divide-and-conquer bound, used alongside the price estimates of Eto,
-- The Integers We Thought We Knew, v1 (https://arxiv.org/abs/2612.04265v1); not a numbered
-- theorem there.
module Arithmetic.BalancedSumPrice where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _≤_; _^_; z≤n; s≤s)
open import Data.Nat.Properties using (+-mono-≤; +-identityʳ; ≤-trans; m≤m+n)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary.Decidable using (Dec; yes; no)
open import Relation.Binary.Bundles using (Preorder)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans; cong₂; subst)
open import Algebra.Core using (Op₂)

import Arithmetic.CRTPriceBound as CRT

------------------------------------------------------------------------
-- Binary sum trees of depth at most d. The index makes deeper trees unrepresentable.

data Tree {a} (V : Set a) : ℕ → Set a where
  leaf : ∀ {d} → V → Tree V d
  node : ∀ {d} → Tree V d → Tree V d → Tree V (suc d)

leaves : ∀ {a} {V : Set a} {d} → Tree V d → ℕ
leaves (leaf _)   = 1
leaves (node l r) = leaves l + leaves r

leaves-≤ : ∀ {a} {V : Set a} {d} (t : Tree V d) → leaves t ≤ 2 ^ d
private
  one≤2^ : ∀ n → 1 ≤ 2 ^ n
  one≤2^ zero    = s≤s z≤n
  one≤2^ (suc n) = ≤-trans (one≤2^ n) (m≤m+n (2 ^ n) _)

leaves-≤ {d = d} (leaf _) = one≤2^ d
leaves-≤ {d = suc d} (node l r) =
  subst (leaves l + leaves r ≤_) (sym (cong₂ _+_ refl (+-identityʳ (2 ^ d))))
        (+-mono-≤ (leaves-≤ l) (leaves-≤ r))

------------------------------------------------------------------------
-- The price bound.

module Price
  {a} {V : Set a} (_+ᵥ_ : Op₂ V) (0V : V)
  (+-identityˡᵥ : ∀ y → 0V +ᵥ y ≡ y) (+-identityʳᵥ : ∀ x → x +ᵥ 0V ≡ x)
  (_≟0 : ∀ x → Dec (x ≡ 0V))
  {w ℓ₁ ℓ₂} (W : Preorder w ℓ₁ ℓ₂)
  (_⊕_ _⊔_ : Op₂ (Preorder.Carrier W)) (0W : Preorder.Carrier W)
  (⊕-mono : ∀ {u u′ v v′} → Preorder._≲_ W u u′ → Preorder._≲_ W v v′ →
            Preorder._≲_ W (u ⊕ v) (u′ ⊕ v′))
  (⊕-identityʳ : ∀ u → Preorder._≲_ W u (u ⊕ 0W))
  (⊕-shift : ∀ u v w → Preorder._≲_ W ((u ⊕ v) ⊕ w) (u ⊕ (w ⊕ v)))
  (⊔-lub : ∀ {u v z} → Preorder._≲_ W u z → Preorder._≲_ W v z → Preorder._≲_ W (u ⊔ v) z)
  where

  open Preorder W using (_≲_) renaming (Carrier to P; refl to ≲-refl; trans to ≲-trans)

  private
    module S = CRT.SumLaw _+ᵥ_ 0V W _⊕_ 0W ⊕-mono

  open S using (_·_) public

  ∑ : ∀ {d} → Tree V d → V
  ∑ (leaf x)   = x
  ∑ (node l r) = ∑ l +ᵥ ∑ r

  module _ (F : V → P) (c : P) (0≲c : 0W ≲ c)
    (step : ∀ x y → x ≢ 0V → y ≢ 0V → x +ᵥ y ≢ 0V → F (x +ᵥ y) ≲ ((F x ⊔ F y) ⊕ c))
    where

    -- Paying one more c never hurts.
    ≲⊕c : ∀ u → u ≲ (u ⊕ c)
    ≲⊕c u = ≲-trans (⊕-identityʳ u) (⊕-mono ≲-refl 0≲c)

    -- Moving from depth d to depth suc d.
    raise : ∀ b d → (b ⊕ (d · c)) ⊕ c ≲ (b ⊕ (suc d · c))
    raise b d = ⊕-shift b (d · c) c

    weaken : ∀ {u} b d → u ≲ (b ⊕ (d · c)) → u ≲ (b ⊕ (suc d · c))
    weaken b d h = ≲-trans h (≲-trans (≲⊕c _) (raise b d))

    -- A leaf may sit at any depth.
    base : ∀ b d → b ≲ (b ⊕ (d · c))
    base b zero    = ⊕-identityʳ b
    base b (suc d) = weaken b d (base b d)

    balanced-price : ∀ b {d} (t : Tree V d) →
      (∀ {x} → x ≢ 0V → F x ≲ b) → ∑ t ≢ 0V → F (∑ t) ≲ (b ⊕ (d · c))
    balanced-price b {d} (leaf x) hb nz = ≲-trans (hb nz) (base b d)
    balanced-price b {suc d} (node l r) hb nz with ∑ l ≟0 | ∑ r ≟0
    ... | yes l0 | yes r0 = ⊥-elim (nz (trans (cong₂ _+ᵥ_ l0 r0) (+-identityˡᵥ 0V)))
    ... | yes l0 | no r≢0 =
      subst (λ s → F s ≲ (b ⊕ (suc d · c)))
            (sym (trans (cong₂ _+ᵥ_ l0 refl) (+-identityˡᵥ (∑ r))))
            (weaken b d (balanced-price b r hb r≢0))
    ... | no l≢0 | yes r0 =
      subst (λ s → F s ≲ (b ⊕ (suc d · c)))
            (sym (trans (cong₂ _+ᵥ_ refl r0) (+-identityʳᵥ (∑ l))))
            (weaken b d (balanced-price b l hb l≢0))
    ... | no l≢0 | no r≢0 =
      ≲-trans (step (∑ l) (∑ r) l≢0 r≢0 nz)
        (≲-trans (⊕-mono (⊔-lub (balanced-price b l hb l≢0) (balanced-price b r hb r≢0)) ≲-refl)
                 (raise b d))
