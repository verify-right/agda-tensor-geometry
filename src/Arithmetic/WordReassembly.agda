{-# OPTIONS --safe --without-K #-}
-- Reassembling the tensor power of a direct sum from its fixed-degree groups, for one leg.
--
-- `Arithmetic.GroupedWordProjection.grouped-word-projection` restricts (S ⊕ T)^{⊗n}
-- to the degree-k group ⟨C(n,k)⟩ ⊗ S^{⊗k} ⊗ T^{⊗(n−k)}, one synchronized copy per word
-- of degree k. This module runs the construction in the other direction for one leg
-- (S : Tensor (d ∷ []), T : Tensor (e ∷ [])): every entry of (S ⊕ T)^{⊗n} is itself the
-- degree-k entry of the one word that tags its own factorization (`Arithmetic.WordShuffleProduct.
-- shuffle-entry`, `Arithmetic.WordCoordinates.merge`), so summing the padded degree-k groups
-- over all k and all copies of degree k recovers the entry exactly.
--
-- `pad x w` is the entry of the padded word-w group at x: the degree-|w| block entry built
-- from x's own factorization when w is x's own tag word, 0 otherwise.
--   `pad-own`     pad x (wordOf x) is the entry of (S ⊕ T)^{⊗n} at x;
--   `pad-mixed`   pad x w ≈ 0 for every word w other than x's own tag word;
--   `reassembly`  the sum of pad x over all 2^n words, regrouped by degree via
--                 `Arithmetic.BinomialGrouping.binomial-grouping`, equals the entry of
--                 (S ⊕ T)^{⊗n} at x: the common tag contributes once and every mixed tag
--                 contributes 0. This is the converse direction of `grouped-word-projection`:
--                 the degree groups not only restrict from the power, their padded sum
--                 reassembles it.
--
-- Assumptions. R is a commutative semiring. S and T have exactly one leg; the factorization
-- of an entry into its left and right parts is read off that leg, so this does not extend to
-- the zero-leg case or (without synchronizing the per-leg tag words, as `GroupedWordProjection`
-- does) to several legs.
--
-- Source. The binomial decomposition (S ⊕ T)^{⊗n} = ⊕_k ⟨C(n,k)⟩ ⊗ S^{⊗k} ⊗ T^{⊗(n−k)} is
-- standard in Strassen's theory (V. Strassen, The asymptotic spectrum of tensors, J. Reine
-- Angew. Math. 384 (1988), 102–152, https://doi.org/10.1515/crll.1988.384.102; Christandl,
-- Vrana, Zuiddam, "Universal points in the asymptotic spectrum of tensors", J. Amer. Math.
-- Soc. 36 (2023), §2, https://arxiv.org/abs/1709.07851). This module proves the reassembly
-- direction elementarily; it is not a port of a formal source.
open import Algebra.Bundles using (CommutativeSemiring)

module Arithmetic.WordReassembly {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R hiding (zero)
open import Data.Nat.Base using (ℕ; zero; suc; _^_) renaming (_+_ to _+ₙ_; _*_ to _*ₙ_)
open import Data.Fin.Base using (Fin; zero; suc; toℕ; combine; remQuot; splitAt; join)
open import Data.Fin.Properties using (remQuot-combine; join-splitAt)
open import Data.Bool.Base using (Bool; true; false)
open import Data.Bool.Properties renaming (_≟_ to _≟b_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (⊤; tt)
open import Data.Empty using (⊥-elim)
open import Data.List.Base using ([]; _∷_; map)
open import Data.Vec.Base using (Vec; []; _∷_) renaming (map to vmap)
open import Data.Vec.Properties using (≡-dec; ∷-injectiveˡ; ∷-injectiveʳ)
open import Relation.Nullary using (yes; no)
open import Relation.Binary.PropositionalEquality as P using (_≡_; _≢_; [_])
open import Tensor.Legwise using (Zip; end; leg; power-step; unpair)
open import Tensor.Finite R using (Tensor; Index; sum)
open Tensor.Legwise.Ops R using (direct; power)
open import Arithmetic.WordCoordinates using (ones; zeros; merge)
open import Arithmetic.DirectEntry R using (inl; inr)
open import Arithmetic.WordShuffleProduct R using (unpower; prodE; power-entry; shuffle-entry)
open import Arithmetic.GroupedWordProjection R using (block; blockZip)
open import Arithmetic.FermionBasis using (State; choose; decode)
open import Arithmetic.BinomialGrouping R using (sumWords; sumWords-zero; binomial-grouping)

------------------------------------------------------------------------
-- Packing a vector of power coordinates of a shape back into one power coordinate.
-- The inverse of `Arithmetic.WordShuffleProduct.unpower`.

private
  packZero : ∀ gs → Index (map (_^ zero) gs)
  packZero []       = tt
  packZero (g ∷ gs) = zero , packZero gs

  combineIdx : ∀ {gs} n → Index gs → Index (map (_^ n) gs) → Index (map (_^ suc n) gs)
  combineIdx {[]}     n tt       tt       = tt
  combineIdx {g ∷ gs} n (x , xs) (y , ys) = combine x y , combineIdx n xs ys

  pack : ∀ {gs} n → Vec (Index gs) n → Index (map (_^ n) gs)
  pack zero    []       = packZero _
  pack (suc n) (x ∷ xs) = combineIdx n x (pack n xs)

  unpair-combineIdx : ∀ {gs} n (x : Index gs) (y : Index (map (_^ n) gs)) →
    unpair (power-step gs n) (combineIdx n x y) ≡ (x , y)
  unpair-combineIdx {[]}     n tt       tt       = P.refl
  unpair-combineIdx {g ∷ gs} n (x , xs) (y , ys) =
    P.cong₂ (λ rq ih → (proj₁ rq , proj₁ ih) , (proj₂ rq , proj₂ ih))
            (remQuot-combine {n = g} {k = g ^ n} x y)
            (unpair-combineIdx n xs ys)

  unpower-pack : ∀ {gs} n (v : Vec (Index gs) n) → unpower n (pack n v) ≡ v
  unpower-pack zero    []       = P.refl
  unpower-pack (suc n) (x ∷ xs) =
    P.trans (P.cong (λ p → proj₁ p ∷ unpower n (proj₂ p)) (unpair-combineIdx n x (pack n xs)))
            (P.cong (x ∷_) (unpower-pack n xs))

------------------------------------------------------------------------
-- One leg: classifying the n factors of a power coordinate by tag.

module _ {d e : ℕ} (S : Tensor (d ∷ [])) (T : Tensor (e ∷ [])) where
  private
    Z : Zip _+ₙ_ (d ∷ []) (e ∷ []) (d +ₙ e ∷ [])
    Z = leg {d = d} {e = e} end

    -- Split a list of factor indices into its left (S-tagged) and right (T-tagged) parts,
    -- together with the proof that merging the parts back gives the original list.
    classify : ∀ {n} (v : Vec (Index (d +ₙ e ∷ [])) n) →
      Σ (Vec Bool n) (λ w → Σ (Vec (Index (d ∷ [])) (ones w)) (λ ls →
        Σ (Vec (Index (e ∷ [])) (zeros w)) (λ rs →
          merge w (vmap (inl Z) ls) (vmap (inr Z) rs) ≡ v)))
    classify []             = [] , [] , [] , P.refl
    classify ((x , tt) ∷ v) with splitAt d x | P.inspect (splitAt d) x | classify v
    ... | inj₁ k | [ eq ] | (w , ls , rs , pf) =
      (true ∷ w) , (k , tt) ∷ ls , rs ,
      P.cong₂ (λ u us → (u , tt) ∷ us)
              (P.trans (P.sym (P.cong (join d e) eq)) (join-splitAt d e x)) pf
    ... | inj₂ j | [ eq ] | (w , ls , rs , pf) =
      (false ∷ w) , ls , (j , tt) ∷ rs ,
      P.cong₂ (λ u us → (u , tt) ∷ us)
              (P.trans (P.sym (P.cong (join d e) eq)) (join-splitAt d e x)) pf

    -- The parts of the classification of x's own factor list, and their reassembly.
    cl : ∀ n (x : Index (map (_^ n) (d +ₙ e ∷ []))) →
      Σ (Vec Bool n) (λ w → Σ (Vec (Index (d ∷ [])) (ones w)) (λ ls →
        Σ (Vec (Index (e ∷ [])) (zeros w)) (λ rs →
          merge w (vmap (inl Z) ls) (vmap (inr Z) rs) ≡ unpower n x)))
    cl n x = classify (unpower n x)

    wordOf : ∀ n → Index (map (_^ n) (d +ₙ e ∷ [])) → Vec Bool n
    wordOf n x = proj₁ (cl n x)

    leftOf : ∀ n (x : Index (map (_^ n) (d +ₙ e ∷ []))) → Vec (Index (d ∷ [])) (ones (wordOf n x))
    leftOf n x = proj₁ (proj₂ (cl n x))

    rightOf : ∀ n (x : Index (map (_^ n) (d +ₙ e ∷ []))) → Vec (Index (e ∷ [])) (zeros (wordOf n x))
    rightOf n x = proj₁ (proj₂ (proj₂ (cl n x)))

    classify-merge : ∀ n (x : Index (map (_^ n) (d +ₙ e ∷ []))) →
      merge (wordOf n x) (vmap (inl Z) (leftOf n x)) (vmap (inr Z) (rightOf n x)) ≡ unpower n x
    classify-merge n x = proj₂ (proj₂ (proj₂ (cl n x)))

    -- The packed block coordinate for x's own degree group.
    blockCoord : ∀ n (x : Index (map (_^ n) (d +ₙ e ∷ []))) →
      Fin (d ^ ones (wordOf n x) *ₙ e ^ zeros (wordOf n x))
    blockCoord n x = combine (proj₁ (pack (ones (wordOf n x)) (leftOf n x)))
                              (proj₁ (pack (zeros (wordOf n x)) (rightOf n x)))

    blockValue : ∀ n (x : Index (map (_^ n) (d +ₙ e ∷ []))) → Carrier
    blockValue n x = block Z S T (ones (wordOf n x)) (zeros (wordOf n x)) (blockCoord n x , tt)

    -- x's own degree group reconstructs the entry of (S ⊕ T)^{⊗n} at x.
    blockValue-own : ∀ n (x : Index (map (_^ n) (d +ₙ e ∷ []))) →
      power (direct Z S T) n x ≈ blockValue n x
    blockValue-own n x =
      trans
        (shuffle-entry end S T (wordOf n x) (leftOf n x) (rightOf n x) x
          (P.sym (classify-merge n x)))
        (trans
          (*-cong
            (sym (trans (power-entry S (ones (wordOf n x)) l)
                        (reflexive (P.cong (prodE S) (unpower-pack (ones (wordOf n x)) (leftOf n x))))))
            (sym (trans (power-entry T (zeros (wordOf n x)) r)
                        (reflexive (P.cong (prodE T) (unpower-pack (zeros (wordOf n x)) (rightOf n x)))))))
          (reflexive (P.sym (P.cong (λ p → power S (ones (wordOf n x)) (proj₁ p , tt) *
                                            power T (zeros (wordOf n x)) (proj₂ p , tt))
                             (remQuot-combine {n = d ^ ones (wordOf n x)} {k = e ^ zeros (wordOf n x)}
                                              (proj₁ l) (proj₁ r))))))
      where
      l = pack (ones (wordOf n x)) (leftOf n x)
      r = pack (zeros (wordOf n x)) (rightOf n x)

  ------------------------------------------------------------------------
  -- Padding the degree groups back up to the full power.

  -- The entry of the padded word-w group at x: x's own degree-group entry when w is x's own
  -- tag word, 0 for every other (mixed) word.
  pad : ∀ n (x : Index (map (_^ n) (d +ₙ e ∷ []))) (w : Vec Bool n) → Carrier
  pad n x w with ≡-dec _≟b_ w (wordOf n x)
  ... | yes _ = blockValue n x
  ... | no  _ = 0#

  pad-own : ∀ n (x : Index (map (_^ n) (d +ₙ e ∷ []))) → pad n x (wordOf n x) ≈ power (direct Z S T) n x
  pad-own n x with ≡-dec _≟b_ (wordOf n x) (wordOf n x)
  ... | yes _  = sym (blockValue-own n x)
  ... | no ¬eq = ⊥-elim (¬eq P.refl)

  pad-mixed : ∀ n (x : Index (map (_^ n) (d +ₙ e ∷ []))) (w : Vec Bool n) → w ≢ wordOf n x → pad n x w ≈ 0#
  pad-mixed n x w ne with ≡-dec _≟b_ w (wordOf n x)
  ... | yes eq = ⊥-elim (ne eq)
  ... | no  _  = refl

  ------------------------------------------------------------------------
  -- Summing the padded degree groups over all words reassembles the power.

  private
    sumWords-single : ∀ {n} (w : Vec Bool n) (f : Vec Bool n → Carrier) →
      (∀ w′ → w′ ≢ w → f w′ ≈ 0#) → sumWords f ≈ f w
    sumWords-single []            f cond = refl
    sumWords-single {suc n} (true ∷ w) f cond =
      trans (+-cong (sumWords-single w (λ x → f (true ∷ x))
                       (λ x′ ne → cond (true ∷ x′) (λ eq → ne (∷-injectiveʳ eq))))
                    (sumWords-zero (λ x → cond (false ∷ x) (λ eq → case-bool (∷-injectiveˡ eq)))))
            (+-identityʳ _)
      where
      case-bool : false ≡ true → _
      case-bool ()
    sumWords-single {suc n} (false ∷ w) f cond =
      trans (+-cong (sumWords-zero (λ x → cond (true ∷ x) (λ eq → case-bool (∷-injectiveˡ eq))))
                    (sumWords-single w (λ x → f (false ∷ x))
                       (λ x′ ne → cond (false ∷ x′) (λ eq → ne (∷-injectiveʳ eq)))))
            (+-identityˡ _)
      where
      case-bool : true ≡ false → _
      case-bool ()

  -- The entry of (S ⊕ T)^{⊗n} at x is the sum, over all 2ⁿ words, of x's entry in the
  -- padded word group: one term (x's own tag word) contributes the entry itself, every
  -- other (mixed) word contributes 0.
  reassembly-sumWords : ∀ n (x : Index (map (_^ n) (d +ₙ e ∷ []))) →
    power (direct Z S T) n x ≈ sumWords (pad n x)
  reassembly-sumWords n x = sym (trans (sumWords-single (wordOf n x) (pad n x) (pad-mixed n x)) (pad-own n x))

  -- Regrouped by degree k (`Arithmetic.BinomialGrouping.binomial-grouping`): the entry of
  -- (S ⊕ T)^{⊗n} at x is the sum, over degrees k ≤ n and copies i < C(n,k), of x's entry in
  -- the padded degree-k group indexed by the word `decode i`. Each common tag contributes
  -- once; every mixed tag contributes 0.
  reassembly : ∀ n (x : Index (map (_^ n) (d +ₙ e ∷ []))) →
    power (direct Z S T) n x ≈
      sum {suc n} (λ k → sum {choose n (toℕ k)} (λ i → pad n x (decode {n} {toℕ k} i)))
  reassembly n x = trans (reassembly-sumWords n x) (binomial-grouping (pad n x))
