{-# OPTIONS --safe --without-K #-}
-- Exchanging two adjacent legs of a tensor, at any position in the leg list.
--
-- `Swap p fs gs` says that gs is fs with the legs at positions p and p + 1 exchanged.  The position index p lets two
-- witnesses for the shapes of S and T be forced to exchange the same legs.
--   * `swapT s S`    the tensor on gs with the two coordinates exchanged;
--   * `swapM s t As` the family of matrices with the two matrices exchanged;
--   * `act-swap`     the legwise action commutes with the exchange;
--   * `restricts-swap`, `restricts-unswap`  restriction is invariant under exchanging the same two legs of both tensors.
-- The case p = 0 exchanges two sums (`∑-comm`); a larger p is an induction through the leading legs.
-- This generalises `swap₀₁` of `Tensor.LegPermutation` (three legs) to any shape and position.
-- Adjacent transpositions generate all permutations of legs (Coxeter; e.g. Humphreys, "Reflection groups and Coxeter
-- groups", §1.5), and `Tensor.LegRotation` is the cyclic case.
open import Algebra.Bundles using (CommutativeSemiring)
module Tensor.LegSwap {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R hiding (zero)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (_,_)
open import Data.List.Base using ([]; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; cong; cong₂) renaming (refl to rfl)
open import Relation.Binary.Reasoning.Setoid setoid
open import Tensor.Finite R
open import Tensor.Restriction R using (Restricts; restricts-congˡ; restricts-congʳ)
open import Tensor.RestrictionCategory R using (restricts-map)

data Swap : ℕ → Shape → Shape → Set where
  here  : ∀ {a b fs} → Swap 0 (a ∷ b ∷ fs) (b ∷ a ∷ fs)
  there : ∀ {p d fs gs} → Swap p fs gs → Swap (suc p) (d ∷ fs) (d ∷ gs)

swapSym : ∀ {p fs gs} → Swap p fs gs → Swap p gs fs
swapSym here      = here
swapSym (there s) = there (swapSym s)

------------------------------------------------------------------------
-- Indices and tensors

-- The index of fs that corresponds to an index of gs.
backIx : ∀ {p fs gs} → Swap p fs gs → Index gs → Index fs
backIx here      (j , i , y) = i , j , y
backIx (there s) (i , y)     = i , backIx s y

backIx-sym : ∀ {p fs gs} (s : Swap p fs gs) (y : Index fs) → backIx s (backIx (swapSym s) y) ≡ y
backIx-sym here      (j , i , y) = rfl
backIx-sym (there s) (i , y)     = cong (i ,_) (backIx-sym s y)

swapT : ∀ {p fs gs} → Swap p fs gs → Tensor fs → Tensor gs
swapT s S y = S (backIx s y)

swapT-sym : ∀ {p fs gs} (s : Swap p fs gs) (S : Tensor fs) → swapT (swapSym s) (swapT s S) ≈ᵗ S
swapT-sym s S y = reflexive (cong S (backIx-sym s y))

------------------------------------------------------------------------
-- Matrices

swapM : ∀ {p es es′ fs gs} → Swap p es es′ → Swap p fs gs → Maps es fs → Maps es′ gs
swapM here      here      (A ∷ B ∷ As) = B ∷ A ∷ As
swapM (there s) (there t) (A ∷ As)     = A ∷ swapM s t As

------------------------------------------------------------------------
-- Naturality

private
  swap-fac : ∀ x y z → x * (y * z) ≈ y * (x * z)
  swap-fac x y z = trans (sym (*-assoc x y z)) (trans (*-congʳ (*-comm x y)) (*-assoc y x z))

act-swap : ∀ {p es es′ fs gs} (s : Swap p es es′) (t : Swap p fs gs) (As : Maps es fs) (S : Tensor fs) →
  act (swapM s t As) (swapT t S) ≈ᵗ swapT s (act As S)
act-swap here (here {a} {b}) (A ∷ B ∷ As) S (i , j , y) = begin
  sum {b} (λ k → B i k * sum {a} (λ l → A j l * X l k))
    ≈⟨ sum-cong-≋ {b} (λ k → *-distribˡ-sum {a} (B i k) _) ⟩
  sum {b} (λ k → sum {a} (λ l → B i k * (A j l * X l k)))
    ≈⟨ ∑-comm {b} {a} (λ k l → B i k * (A j l * X l k)) ⟩
  sum {a} (λ l → sum {b} (λ k → B i k * (A j l * X l k)))
    ≈⟨ sum-cong-≋ {a} (λ l → sum-cong-≋ {b} (λ k → swap-fac (B i k) (A j l) _)) ⟩
  sum {a} (λ l → sum {b} (λ k → A j l * (B i k * X l k)))
    ≈⟨ sum-cong-≋ {a} (λ l → sym (*-distribˡ-sum {b} (A j l) _)) ⟩
  sum {a} (λ l → A j l * sum {b} (λ k → B i k * X l k)) ∎
  where X = λ l k → act As (λ z → S (l , k , z)) y
act-swap (there s) (there t) (A ∷ As) S (i , y) =
  sum-cong-≋ (λ k → *-cong refl (act-swap s t As (tail-at S k) y))

------------------------------------------------------------------------
-- Restriction

restricts-swap : ∀ {p es es′ fs gs} (s : Swap p es es′) (t : Swap p fs gs) {S : Tensor fs} {T : Tensor es} →
  Restricts S T → Restricts (swapT t S) (swapT s T)
restricts-swap s t = restricts-map (swapM s t) (swapT t) (swapT s) (λ e y → e (backIx s y)) (act-swap s t)

restricts-unswap : ∀ {p es es′ fs gs} (s : Swap p es es′) (t : Swap p fs gs) {S : Tensor fs} {T : Tensor es} →
  Restricts (swapT t S) (swapT s T) → Restricts S T
restricts-unswap s t {S} {T} r =
  restricts-congʳ (swapT-sym s T) (restricts-congˡ (swapT-sym t S) (restricts-swap (swapSym s) (swapSym t) r))
