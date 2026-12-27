{-# OPTIONS --safe --without-K #-}
-- ApproxK for a power of a direct sum from ApproxK of its blocks.
--
-- For tensors Y, X of shape d∷ds, Z of shape e∷es and a zip z of these shapes (so Y ⊕ Z, X ⊕ Z have the same shape),
--
--   (Y ⊕ Z)ⁿ  ⪰  ⊕ⱼ C(n,j)·(Yʲ ⊗ Zⁿ⁻ʲ)        (`power-to-blocks`, selector restriction)
--   ⊕ⱼ C(n,j)·(Xʲ ⊗ Zⁿ⁻ʲ)  ⪰  (X ⊕ Z)ⁿ        (`blocks-to-power`)
--
-- The leg sizes of the j-th block depend on j.  `trowSh` computes them from z, n alone, and `trowTn z Y Z` is the
-- family of block tensors over these shapes, so Y-blocks and X-blocks have the same type.
--
-- Result (`ApproxK-power-blocks`).  Suppose the blocks (C(n,j) copies of Yʲ ⊗ Zⁿ⁻ʲ, resp. Xʲ ⊗ Zⁿ⁻ʲ) satisfy
--     ApproxK h s e k (blockY j) (blockX j)      for all j ≤ n,
-- the leg sizes of the blocks are ≤ 2^a, and n+1 ≤ 2^b.  Then
--     ApproxK (h + ((k+a) + (b+(k+a))) + ((k+a') + a')) s e k ((Y ⊕ Z)ⁿ) ((X ⊕ Z)ⁿ)
-- where a′ bounds the leg sizes of the sum of the blocks (`ApproxK-power-blocks′` takes a′ = b + a).
-- Not done here: the choice of h, s, e, k, a as functions of n from ApproxK hypotheses on Y, X (the per-block rate).
module Arithmetic.DyadicApproxKPowerBlocks where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; _^_) renaming (_+_ to _+ₙ_; _*_ to _×ₙ_)
open import Data.List.Base using (List; []; _∷_; map)
open import Data.Vec.Base using (Vec; []; _∷_; lookup)
open import Data.Fin.Base as Fin using (Fin)
open import Data.List.Relation.Unary.All as All using ()
import Data.Nat.Properties as NP
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality as ≡ using (_≡_; refl; sym; trans; cong; subst)
open import Arithmetic.HeightBoundedRestrictionEntry
open import Arithmetic.HeightBoundedRestriction
open import Arithmetic.DyadicRestriction using (copies)
open import Arithmetic.DyadicRestrictionOtimes6 using (ApproxK)
open import Arithmetic.DyadicRestrictionCoc using (SelRestricts)
open import Arithmetic.DyadicRestrictionPowerDirect using (Dist; end; leg)
open import Arithmetic.DyadicRestrictionPowerDirect2 using (Stage; stage)
open import Arithmetic.DyadicRestrictionPascal using (_⊕ₛ_; sumC; sumV)
open import Arithmetic.DyadicRestrictionPascalCopies using (module Rows; tgt; choose; pq; pdist; dpx; dpy; dscale; Pjk)
open import Arithmetic.DyadicRestrictionBlockDecomposition using (power-to-blocks; blocks-to-power)
open import Arithmetic.DyadicApproxKFoldHetero
open import Arithmetic.DyadicApproxKSel using (ApproxK-sel)
open import Tensor.Finite CS
open import Tensor.Legwise using (Zip; module Ops)
open Ops CS using (direct; power)

private
  variable
    d e : ℕ
    ds es fs : List ℕ

------------------------------------------------------------------------
-- The blocks as a family over `Fin (suc m)`, with shapes independent of the tensors

tgtSh : Zip _+ₙ_ ds es fs → ℕ → ℕ → ℕ → Sh ds es
tgtSh z c j k = sh _ (dscale c (pdist (dpx z j) (dpy z k)))

-- shape of the entry i of `trow n m j` (the blocks C(n,j+i)·(X^(j+i) ⊗ X′^(m-i)))
trowSh : Zip _+ₙ_ ds es fs → ∀ n m j → Fin (suc m) → Sh ds es
trowSh z n zero    j Fin.zero    = tgtSh z (choose n j) j 0
trowSh z n (suc m) j Fin.zero    = tgtSh z (choose n j) j (suc m)
trowSh z n (suc m) j (Fin.suc i) = trowSh z n m (suc j) i

trowTn : (z : Zip _+ₙ_ ds es fs) (X : Tensor ds) (X′ : Tensor es) → ∀ n m j (i : Fin (suc m)) → Tensor (Sh.qs (trowSh z n m j i))
trowTn z X X′ n zero    j Fin.zero    = copies (choose n j) (Pjk z X X′ j 0)
trowTn z X X′ n (suc m) j Fin.zero    = copies (choose n j) (Pjk z X X′ j (suc m))
trowTn z X X′ n (suc m) j (Fin.suc i) = trowTn z X X′ n m (suc j) i

sumV-∷ : ∀ {m} (x : Stage ds es) (v : Vec (Stage ds es) (suc m)) → sumV (x ∷ v) ≡ x ⊕ₛ sumV v
sumV-∷ x (y ∷ ys) = refl

-- `sumV` of the target row is `sumT` of these shapes and tensors.
trow-sumT : (z : Zip _+ₙ_ ds es fs) (X : Tensor ds) (X′ : Tensor es) → ∀ n m j →
  sumV (Rows.trow z X X′ n m j) ≡ stage (Sh.qs (sumSh m (trowSh z n m j))) (Sh.dist (sumSh m (trowSh z n m j))) (sumT m (trowSh z n m j) (trowTn z X X′ n m j))
trow-sumT z X X′ n zero    j = refl
trow-sumT z X X′ n (suc m) j =
  trans (sumV-∷ (tgt z X X′ (choose n j) j (suc m)) (Rows.trow z X X′ n m (suc j)))
        (cong (tgt z X X′ (choose n j) j (suc m) ⊕ₛ_) (trow-sumT z X X′ n m (suc j)))

------------------------------------------------------------------------
-- The combination

ApproxK-power-blocks : ∀ {d e ds es fs h s en k a b} (z : Zip _+ₙ_ (d ∷ ds) (e ∷ es) fs) (Y X : Tensor (d ∷ ds)) (Z : Tensor (e ∷ es)) n →
  suc n ≤ 2 ^ b → (∀ i → Dims a (Sh.qs (trowSh z n n 0 i))) →
  (∀ i → ApproxK h s en k (trowTn z Y Z n n 0 i) (trowTn z X Z n n 0 i)) →
  ∀ {a′} → Dims a′ (Sh.qs (sumSh n (trowSh z n n 0))) →
  ApproxK ((h +ₙ ((k +ₙ a) +ₙ (b +ₙ (k +ₙ a)))) +ₙ ((k +ₙ a′) +ₙ a′)) s en k (power (direct z Y Z) n) (power (direct z X Z) n)
ApproxK-power-blocks {d} {e} {ds} {es} {fs} {h} {s} {en} {k} {a} {b} z Y X Z n lb da A {a′} da′ =
  ApproxK-sel da′ r1 r2 (ApproxK-fold-hetero {h = h} {s} {en} {k} {a} {b} n (trowSh z n n 0) {trowTn z Y Z n n 0} {trowTn z X Z n n 0} lb da A)
  where
  r1 : SelRestricts (power (direct z Y Z) n) (sumT n (trowSh z n n 0) (trowTn z Y Z n n 0))
  r1 = subst (λ st → SelRestricts (power (direct z Y Z) n) (Stage.tens st)) (trow-sumT z Y Z n n 0) (power-to-blocks z Y Z n)
  r2 : SelRestricts (sumT n (trowSh z n n 0) (trowTn z X Z n n 0)) (power (direct z X Z) n)
  r2 = subst (λ st → SelRestricts (Stage.tens st) (power (direct z X Z) n)) (trow-sumT z X Z n n 0) (blocks-to-power z X Z n)

-- The leg sizes of the sum are ≤ (n+1)·2^a ≤ 2^(b+a), so the extra hypothesis is automatic.
ApproxK-power-blocks′ : ∀ {d e ds es fs h s en k a b} (z : Zip _+ₙ_ (d ∷ ds) (e ∷ es) fs) (Y X : Tensor (d ∷ ds)) (Z : Tensor (e ∷ es)) n →
  suc n ≤ 2 ^ b → (∀ i → Dims a (Sh.qs (trowSh z n n 0 i))) →
  (∀ i → ApproxK h s en k (trowTn z Y Z n n 0 i) (trowTn z X Z n n 0 i)) →
  ApproxK ((h +ₙ ((k +ₙ a) +ₙ (b +ₙ (k +ₙ a)))) +ₙ ((k +ₙ (b +ₙ a)) +ₙ (b +ₙ a))) s en k (power (direct z Y Z) n) (power (direct z X Z) n)
ApproxK-power-blocks′ {h = h} {s} {en} {k} {a} {b} z Y X Z n lb da A =
  ApproxK-power-blocks {h = h} {s} {en} {k} {a} {b} z Y X Z n lb da A
    (All.map (λ p → NP.≤-trans p (NP.≤-trans (NP.*-monoˡ-≤ (2 ^ a) lb) (NP.≤-reflexive (sym (NP.^-distribˡ-+-* 2 b a)))))
       (sumSh-bound n (trowSh z n n 0) da))
