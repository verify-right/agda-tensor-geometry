{-# OPTIONS --safe --without-K #-}
-- Tag words in a tensor power of a direct sum.
--
-- Let X = direct z T U be the direct sum of T and U (Arithmetic.DirectEntry). An index of the
-- k-th tensor power `power X k` has, on every leg, k coordinates in the blocks of X.  The tag
-- of a coordinate records its block (true for the left block of T, false for the right block
-- of U); reading the tags of one leg across the k factors gives a word in Bool^k.
--   `tagged-zero`  if two legs carry different tag words, the entry of power X k is 0.
-- The words differ at some factor (`WordMismatch.mismatch`); in that factor one leg is in the
-- left block and another in the right block, so the factor entry vanishes (`direct-mixed`) and
-- with it the whole product.  Thus power X k splits into the 2^k blocks
-- T^{⊗|w|} ⊗ U^{⊗(k-|w|)} indexed by words w, the block decomposition used for powers of direct
-- sums in Christandl, Vrana, Zuiddam, "Universal points in the asymptotic spectrum of tensors",
-- J. Amer. Math. Soc. 36 (2023), §2, https://arxiv.org/abs/1709.07851.
open import Algebra.Bundles using (CommutativeSemiring)

module Arithmetic.WordTagDelta {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R hiding (zero)
open import Data.Nat.Base using (ℕ; zero; suc; _^_) renaming (_+_ to _+ₙ_)
open import Data.Fin.Base using (Fin; zero; suc; splitAt)
open import Data.Bool.Base using (Bool; true; false)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.List.Base using (length; map)
open import Data.Vec.Base using (Vec; []; _∷_; lookup)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_) renaming (refl to ≡-refl)
open import Tensor.Legwise using (Zip; leg; power-step; unpair)
open import Tensor.Finite R using (Tensor; Index)
open Tensor.Legwise.Ops R using (direct; power)
open import Arithmetic.WordMismatch using (mismatch)
open import Arithmetic.DirectEntry R using (HasLeft; HasRight; direct-mixed)

-- Block of a split coordinate.
side : ∀ {d e} → Fin d ⊎ Fin e → Bool
side (inj₁ _) = true
side (inj₂ _) = false

-- Tag of leg a of a direct-sum index.
tag : ∀ {ds es fs} → Zip _+ₙ_ ds es fs → Index fs → Fin (length fs) → Bool
tag (leg {d = d} z) (x , xs) zero    = side (splitAt d x)
tag (leg z)         (x , xs) (suc a) = tag z xs a

-- Tag word of leg a of an index of the k-th power.
word : ∀ {ds es fs} → Zip _+ₙ_ ds es fs → ∀ k → Index (map (_^ k) fs) →
       Fin (length fs) → Vec Bool k
word {fs = fs} z zero    i a = []
word {fs = fs} z (suc k) i a = tag z (proj₁ (unpair (power-step fs k) i)) a
                             ∷ word z k (proj₂ (unpair (power-step fs k) i)) a

private
  side-left : ∀ {d e} (s : Fin d ⊎ Fin e) → side s ≡ true → Σ (Fin d) (λ k → s ≡ inj₁ k)
  side-left (inj₁ k) _ = k , ≡-refl

  side-right : ∀ {d e} (s : Fin d ⊎ Fin e) → side s ≡ false → Σ (Fin e) (λ k → s ≡ inj₂ k)
  side-right (inj₂ k) _ = k , ≡-refl

  bool-split : ∀ (u v : Bool) → u ≢ v → (u ≡ true × v ≡ false) ⊎ (u ≡ false × v ≡ true)
  bool-split true  true  u≢v with u≢v ≡-refl
  ... | ()
  bool-split true  false _ = inj₁ (≡-refl , ≡-refl)
  bool-split false true  _ = inj₂ (≡-refl , ≡-refl)
  bool-split false false u≢v with u≢v ≡-refl
  ... | ()

-- A leg tagged true lies in the left block; a leg tagged false in the right block.
tag-left : ∀ {ds es fs} (z : Zip _+ₙ_ ds es fs) x a → tag z x a ≡ true → HasLeft z x
tag-left (leg {d = d} z) (x , xs) zero    t = HasLeft.here (proj₂ (side-left (splitAt d x) t))
tag-left (leg z)         (x , xs) (suc a) t = HasLeft.there (tag-left z xs a t)

tag-right : ∀ {ds es fs} (z : Zip _+ₙ_ ds es fs) x a → tag z x a ≡ false → HasRight z x
tag-right (leg {d = d} z) (x , xs) zero    t = HasRight.here (proj₂ (side-right (splitAt d x) t))
tag-right (leg z)         (x , xs) (suc a) t = HasRight.there (tag-right z xs a t)

-- Two legs with different tags meet both blocks, so the direct-sum entry is 0.
tag-zero : ∀ {ds es fs} (z : Zip _+ₙ_ ds es fs) (T : Tensor ds) (U : Tensor es) x a b →
           tag z x a ≢ tag z x b → direct z T U x ≈ 0#
tag-zero z T U x a b ne with bool-split (tag z x a) (tag z x b) ne
... | inj₁ (l , r) = direct-mixed z T U (tag-left z x a l) (tag-right z x b r)
... | inj₂ (r , l) = direct-mixed z T U (tag-left z x b l) (tag-right z x a r)

-- Reduction at a differing factor p.
factor-zero : ∀ {ds es fs} (z : Zip _+ₙ_ ds es fs) (T : Tensor ds) (U : Tensor es) k i a b (p : Fin k) →
              lookup (word z k i a) p ≢ lookup (word z k i b) p → power (direct z T U) k i ≈ 0#
factor-zero {fs = fs} z T U (suc k) i a b zero ne =
  trans (*-cong (tag-zero z T U (proj₁ (unpair (power-step fs k) i)) a b ne) refl) (zeroˡ _)
factor-zero {fs = fs} z T U (suc k) i a b (suc p) ne =
  trans (*-cong refl (factor-zero z T U k (proj₂ (unpair (power-step fs k) i)) a b p ne)) (zeroʳ _)

-- Distinct tag words at two legs force a zero entry of the power.
tagged-zero : ∀ {ds es fs} (z : Zip _+ₙ_ ds es fs) (T : Tensor ds) (U : Tensor es) k i a b →
              word z k i a ≢ word z k i b → power (direct z T U) k i ≈ 0#
tagged-zero z T U k i a b ne with mismatch (word z k i a) (word z k i b) ne
... | p , q = factor-zero z T U k i a b p q
