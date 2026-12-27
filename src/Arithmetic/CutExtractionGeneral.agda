{-# OPTIONS --safe --without-K #-}
-- Theorem 3.2 (witness form) for an arbitrary cut, from the prefix cut by exchanging adjacent legs
-- (Chen–Yuan, arXiv:2611.28474v2, as reported).
--
-- A mask N on fs is sorted into the prefix mask `pm (Sel fs N) (Unsel fs N)` on `Sel fs N ++ Unsel fs N` by exchanging an unmarked
-- leg with the marked leg after it.  A `Chain` records such exchanges.  One exchange (`hop-concl`)
--   * carries the tensor to `swapT s T` (`Tensor.LegSwap`) and the mask to `swapMask s N`,
--   * preserves rankCut (`Tensor.LegSwapRank.rankCut-swap`),
--   * carries the EPR witness of the crossing pair (σ i, σ j) of the new cut to the witness for the pair (i, j) of the old cut
--     (`Tensor.LegSwapMask.restricts-unswapE`, `Tensor.LegSwapPairs.swap-pairF`), where σ = swapPos s,
--   * preserves the product of crossing sizes (`Tensor.LegSwapPairs.∏-swapPos`).
-- `general-thm₀` is `Arithmetic.CutExtractionSharp.prefix-thm₀` for any mask with legs on both sides:
--   `Concl fs N T`: sizes Q on pairs of positions, `Restricts T (EprM (pairF fs i j) (Q i j))` for each crossing pair, and
--   rankCut N T ≤ ∏ over crossing pairs of Q i j.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Arithmetic.CutExtractionGeneral {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → _⊗_ x y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Base as ℕ using (_≤_)
open import Data.Nat.Properties using (≤-trans; ≤-reflexive)
open import Data.Bool.Base using (Bool; true; false; not; _∧_; if_then_else_)
open import Data.List.Base using (List; []; _∷_; _++_; length; InitLast; _∷ʳ′_; initLast)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (⊤; tt)
open import Data.Empty using (⊥)
open import Function.Base using (_∘_)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂)
open import Algebra.Bundles using (CommutativeRing)
open import Tensor.PartitionMask using (Mask)
open import Tensor.MaskShape
open import Tensor.Index using (Shape)

private
  Fld : CommutativeRing _ _
  Fld = record { isCommutativeRing = isField }
  S = CommutativeRing.commutativeSemiring Fld

open import Data.Fin.Properties using (_≟_)
open import Data.Nat.Base using (zero; suc)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Field)
open import Tensor.Finite S using (Tensor)
open import Tensor.Restriction S using (Restricts)
open import Tensor.EPRMask S using (EprM)
open import Tensor.EPRPairF S using (pairF)
open import Tensor.LegSwap S using (Swap; here; there; swapT)
open import Tensor.LegSwapMask S using (swapMask; restricts-unswapE)
open import Tensor.LegSwapPairs S using (swapPos; maskAt-swap; swap-pairF; ∏-swapPos)
open import Tensor.LegRotationPairs S using (∏-cong)
open import Tensor.LegSwapRank isField inverse nontrivial using (Hop; rankCut-swap)
open import Tensor.LegContractionRank isField inverse nontrivial using (rankCut)
open import Arithmetic.PairwiseFill Field _≟_ (λ {x} nz → inverse x nz) using (Scalars)
open import Arithmetic.FinProductPower using (∏)
open import Arithmetic.GeneralCutStep isField inverse nontrivial using (pm)
open import Arithmetic.CutExtraction isField inverse nontrivial using (cross)
open import Arithmetic.CutExtractionSharp isField inverse nontrivial using (Concl; prefix-thm₀)

------------------------------------------------------------------------
-- One exchange

hop-concl : ∀ {p fs gs} (s : Swap p fs gs) (N : Mask fs) (T : Tensor fs) →
  Concl gs (swapMask s N) (swapT s T) → Hop s N → Concl fs N T
hop-concl {fs = fs} {gs} s N T (Q , wit , bound) h = (λ i j → Q (swapPos s i) (swapPos s j)) , wit′ , bound′
  where
  M = swapMask s N
  wit′ : ∀ i j → maskAt fs N i ≡ true → maskAt fs N j ≡ false →
    Restricts T (EprM (pairF fs i j) (Q (swapPos s i) (swapPos s j)))
  wit′ i j mi mj = restricts-unswapE s (pairF fs i j) (Q (swapPos s i) (swapPos s j))
    (subst′ (sym (swap-pairF s i j)) (wit (swapPos s i) (swapPos s j)
      (trans (maskAt-swap s N i) mi) (trans (maskAt-swap s N j) mj)))
    where
    subst′ : ∀ {P P′ : Mask gs} {m} → P′ ≡ P → Restricts (swapT s T) (EprM P′ m) → Restricts (swapT s T) (EprM P m)
    subst′ refl r = r

  cross-σ : ∀ i j → cross {gs} M Q (swapPos s i) (swapPos s j) ≡ cross {fs} N (λ i j → Q (swapPos s i) (swapPos s j)) i j
  cross-σ i j = cong₂ (λ x y → if x ∧ not y then Q (swapPos s i) (swapPos s j) else 1) (maskAt-swap s N i) (maskAt-swap s N j)

  prod : ∏ (λ i → ∏ (λ j → cross {fs} N (λ i j → Q (swapPos s i) (swapPos s j)) i j)) ≡ ∏ (λ i → ∏ (λ j → cross {gs} M Q i j))
  prod = trans (∏-cong (λ i → trans (∏-cong (λ j → sym (cross-σ i j))) (∏-swapPos s (cross {gs} M Q (swapPos s i)))))
               (∏-swapPos s (λ i → ∏ (λ j → cross {gs} M Q i j)))

  bound′ = ≤-trans (≤-reflexive (rankCut-swap s N h T)) (≤-trans bound (≤-reflexive (sym prod)))

------------------------------------------------------------------------
-- Sorting a mask into a prefix mask

data Chain : (fs : Shape) → Mask fs → (gs : Shape) → Mask gs → Set where
  done : ∀ {fs N} → Chain fs N fs N
  step : ∀ {p fs gs hs M} (N : Mask fs) (s : Swap p fs gs) → Hop s N → Chain gs (swapMask s N) hs M → Chain fs N hs M

chainT : ∀ {fs N gs M} → Chain fs N gs M → Tensor fs → Tensor gs
chainT done             T = T
chainT (step N s h c)   T = chainT c (swapT s T)

chain-rank : ∀ {fs N gs M} (c : Chain fs N gs M) (T : Tensor fs) → rankCut N T ≡ rankCut M (chainT c T)
chain-rank done           T = refl
chain-rank (step N s h c) T = trans (rankCut-swap s N h T) (chain-rank c (swapT s T))

chain-concl : ∀ {fs N gs M} (c : Chain fs N gs M) (T : Tensor fs) → Concl gs M (chainT c T) → Concl fs N T
chain-concl done           T r = r
chain-concl (step N s h c) T r = hop-concl s N T (chain-concl c (swapT s T) r) h

-- Leading legs are inert.
liftC : ∀ {fs N gs M} d β → Chain fs N gs M → Chain (d ∷ fs) (β , N) (d ∷ gs) (β , M)
liftC d β done             = done
liftC d β (step N s h c)   = step (β , N) (there s) h (liftC d β c)

_⨾_ : ∀ {fs N gs M hs L} → Chain fs N gs M → Chain gs M hs L → Chain fs N hs L
done           ⨾ c′ = c′
step N s h c   ⨾ c′ = step N s h (c ⨾ c′)

-- An unmarked leg moves past the marked legs after it.
bubble : ∀ d ds rs → Chain (d ∷ (ds ++ rs)) (false , pm ds rs) (ds ++ (d ∷ rs)) (pm ds (d ∷ rs))
bubble d []       rs = done
bubble d (e ∷ ds) rs = step (false , true , pm ds rs) here tt (liftC e true (bubble d ds rs))

sorted : ∀ fs (N : Mask fs) → Chain fs N (Sel fs N ++ Unsel fs N) (pm (Sel fs N) (Unsel fs N))
sorted []       tt          = done
sorted (d ∷ fs) (true  , N) = liftC d true (sorted fs N)
sorted (d ∷ fs) (false , N) = liftC d false (sorted fs N) ⨾ bubble d (Sel fs N) (Unsel fs N)

------------------------------------------------------------------------
-- The theorem

-- A nonempty list of legs.
Ne : Shape → Set
Ne []      = ⊥
Ne (_ ∷ _) = ⊤

prefix-nonempty : ∀ ds rs (T : Tensor (ds ++ rs)) R → Scalars 0 R → Ne ds → Ne rs → rankCut (pm ds rs) T ≤ R →
  Concl (ds ++ rs) (pm ds rs) T
prefix-nonempty []       rs T R sc () _ le
prefix-nonempty (d ∷ ds) rs T R sc _ ne le = go rs (initLast rs) ne T le
  where
  go : ∀ rs → InitLast rs → Ne rs → (T : Tensor ((d ∷ ds) ++ rs)) → rankCut (pm (d ∷ ds) rs) T ≤ R →
    Concl ((d ∷ ds) ++ rs) (pm (d ∷ ds) rs) T
  go .[]            []          ()
  go .(ls ++ b ∷ []) (ls ∷ʳ′ b) _ T le = prefix-thm₀ d ds ls b T R sc le

-- Theorem 3.2 for an arbitrary cut with legs on both sides, without the hypothesis 1 ≤ R_I(T).
general-thm₀ : ∀ fs (N : Mask fs) → Ne (Sel fs N) → Ne (Unsel fs N) → (T : Tensor fs) (R : ℕ) → Scalars 0 R →
  rankCut N T ≤ R → Concl fs N T
general-thm₀ fs N ne₁ ne₂ T R sc le = chain-concl c T
  (prefix-nonempty (Sel fs N) (Unsel fs N) (chainT c T) R sc ne₁ ne₂ (≤-trans (≤-reflexive (sym (chain-rank c T))) le))
  where c = sorted fs N
