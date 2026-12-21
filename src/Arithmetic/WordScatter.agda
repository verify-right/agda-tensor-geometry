{-# OPTIONS --safe --without-K #-}
-- The rectangular scatter matrix of one word embedding
--
--   emb w : Fin (d ^ ones w * e ^ zeros w) → Fin ((d + e) ^ n)
--
-- of Arithmetic.GroupedWordProjection. It is `SelectionScatter.Injective`
-- applied to `emb w`; this module defines no new embedding.
--
-- `emb-injective` (Arithmetic.WordClassification) gives a word equality
-- p : w ≡ w and a block equality after `subst` along p. `Vec Bool n` has
-- decidable equality, so p ≡ refl (Hedberg, `Decidable⇒UIP.≡-irrelevant`),
-- and `subst` along refl is the identity.
--
-- Source. The binomial decomposition behind `GroupedWordProjection`;
-- Eto, Theorem 3.5(a), https://hexagonmath.org/pdf/2612.04265v1#page=10.
open import Algebra.Bundles using (CommutativeSemiring)
module Arithmetic.WordScatter {c ℓ} (R : CommutativeSemiring c ℓ) where

open import Data.Nat.Base using (ℕ; _^_) renaming (_*_ to _*ₙ_)
open import Data.Bool.Base using (Bool)
open import Data.Bool.Properties using () renaming (_≟_ to _≟ᵇ_)
open import Data.Vec.Base using (Vec)
open import Data.Vec.Properties using (≡-dec)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst)
open import Axiom.UniquenessOfIdentityProofs using (module Decidable⇒UIP)
open import Arithmetic.WordCoordinates using (ones; zeros)
import Arithmetic.GroupedWordProjection R as G
import Arithmetic.WordClassification R as WC
import Arithmetic.SelectionScatter R as SS

module _ {d e n : ℕ} (w : Vec Bool n) where

  private
    Block = Fin (d ^ ones w *ₙ e ^ zeros w)

    fixed : ∀ (p : w ≡ w) {b b′ : Block} →
            subst (λ w″ → Fin (d ^ ones w″ *ₙ e ^ zeros w″)) p b ≡ b′ → b ≡ b′
    fixed p q with Decidable⇒UIP.≡-irrelevant (≡-dec _≟ᵇ_) p refl
    ... | refl = q

  -- Fixed-word injectivity of `emb w`.
  emb-injective : ∀ {b b′ : Block} → G.emb {d} {e} w b ≡ G.emb {d} {e} w b′ → b ≡ b′
  emb-injective eq with WC.emb-injective {d = d} {e = e} eq
  ... | p , q = fixed p q

  open SS.Injective (G.emb {d} {e} w) emb-injective public
    using (selection; scatter; selection-scatter; extend-hit; extend-miss)
