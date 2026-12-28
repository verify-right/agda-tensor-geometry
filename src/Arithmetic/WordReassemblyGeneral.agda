{-# OPTIONS --safe --without-K #-}
-- Eto, The Integers We Thought We Knew, Theorem 3.5(a).
-- https://hexagonmath.org/pdf/2612.04265v1#page=10
-- A coordinate either comes from one common word or has two distinct
-- leg tags. In the latter case the direct-sum power and all pads vanish.
open import Algebra.Bundles using (CommutativeSemiring)
module Arithmetic.WordReassemblyGeneral {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R hiding (zero)
open import Data.Nat.Base using (ℕ; suc; _^_) renaming (_+_ to _+ₙ_; _*_ to _*ₙ_)
open import Data.Fin.Base as F using (Fin)
open import Data.Bool.Base using (Bool)
open import Data.Bool.Properties using (_≟_)
open import Data.List.Base using (map; _∷_)
open import Data.Vec.Base using (Vec)
open import Data.Vec.Properties using (≡-dec)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (tt)
open import Relation.Nullary using (yes; no)
open import Relation.Binary.PropositionalEquality as E using (_≡_; _≢_)
open import Tensor.Finite R using (Tensor; Index)
open import Tensor.Legwise using (Zip; end; leg; module Ops)
open Ops R using (direct; power)
open import Arithmetic.ScatterRestriction R as Sc using (Injs; apply; zero-extend; on-image; off-image)
open import Arithmetic.WordCoordinates using (ones; zeros)
open import Arithmetic.WordTagDelta R using (word; tagged-zero)
open import Arithmetic.WordClassification R using (blockOf; emb-retract)
open import Arithmetic.WordScatter R using (emb-injective)
open import Tensor.Reindex R using (at)
open import Arithmetic.GroupedWordProjection R using
  (emb; embSel; wordLeg; emb-word; blockShape; block; word-entry; word-zero; word-suc)
open import Arithmetic.BinomialGrouping R using (sumWords)
open import Arithmetic.WordReassembly R using (sumWords-single)

scatter : ∀ {ds es fs n} (z : Zip _+ₙ_ ds es fs) (w : Vec Bool n) →
  Injs (map (_^ n) fs) (blockShape z (ones w) (zeros w))
scatter end w = Sc.[]
scatter (leg {d = d} {e} z) w =
  (emb {d} {e} w , emb-injective {d} {e} w) Sc.∷ scatter z w

private
  selected : ∀ {ds es fs n} (z : Zip _+ₙ_ ds es fs) (w : Vec Bool n) y →
    apply (scatter z w) y ≡ at (embSel z w) y
  selected end w tt = E.refl
  selected (leg z) w (i , is) = E.cong (_ ,_) (selected z w is)

  tag : ∀ {ds es fs n} (z : Zip _+ₙ_ ds es fs) (w : Vec Bool n) y i →
    word z n (apply (scatter z w) y) i ≡ w
  tag end w tt ()
  tag {n = n} (leg {d = d} {e} z) w (i , is) F.zero =
    E.trans (word-zero {d} {e} z n _ _) (emb-word {d} {e} w i)
  tag {n = n} (leg {d = d} {e} z) w (i , is) (F.suc a) =
    E.trans (word-suc {d} {e} z n _ _ a) (tag z w is a)

  recover : ∀ {d e n} (x : Fin ((d +ₙ e) ^ n)) (w : Vec Bool n) →
    wordLeg {d} {e} n x ≡ w → Σ _ (λ b → emb {d} {e} w b ≡ x)
  recover {d} {e} {n} x ._ E.refl = blockOf {d} {e} n x , emb-retract {d} {e} n x

  classify : ∀ {ds es fs n} (z : Zip _+ₙ_ ds es fs) (w : Vec Bool n) x →
    (Σ _ λ y → apply (scatter z w) y ≡ x) ⊎ (Σ _ λ i → word z n x i ≢ w)
  classify end w tt = inj₁ (tt , E.refl)
  classify {n = n} (leg {d = d} {e} z) w (x , xs) with ≡-dec _≟_ (wordLeg {d} {e} n x) w
  ... | no ne = inj₂ (F.zero , λ eq → ne (E.trans (E.sym (word-zero {d} {e} z n x xs)) eq))
  ... | yes eq with classify z w xs
  ...   | inj₂ (a , ne) = inj₂ (F.suc a , λ p → ne (E.trans (E.sym (word-suc {d} {e} z n x xs a)) p))
  ...   | inj₁ (ys , h) with recover {d} {e} x w eq
  ...     | b , p = inj₁ ((b , ys) , E.cong₂ _,_ p h)

module Words {d e ds es fs} (z : Zip _+ₙ_ ds es fs) (S : Tensor (d ∷ ds)) (T : Tensor (e ∷ es)) where
  private
    Z = leg {d = d} {e} z
    U = direct Z S T

  piece : ∀ {n} → Index (map (_^ n) (d +ₙ e ∷ fs)) → Vec Bool n → Carrier
  piece x w = zero-extend (scatter Z w) (block Z S T (ones w) (zeros w)) x

  private
    miss : ∀ {n} x (w : Vec Bool n) i → word Z n x i ≢ w → piece x w ≈ 0#
    miss {n} x w i ne = off-image (scatter Z w) (block Z S T (ones w) (zeros w)) x
      (λ y eq → ne (E.trans (E.cong (λ t → word Z n t i) (E.sym eq)) (tag Z w y i)))

    own : ∀ {n} x (w : Vec Bool n) → word Z n x F.zero ≡ w → piece x w ≈ power U n x
    own {n} x w first with classify Z w x
    ... | inj₂ (i , ne) = trans (miss x w i ne)
      (sym (tagged-zero Z S T n x i F.zero (λ eq → ne (E.trans eq first))))
    ... | inj₁ (y , E.refl) = trans (on-image (scatter Z w) (block Z S T (ones w) (zeros w)) y)
      (sym (trans (reflexive (E.cong (power U n) (selected Z w y))) (word-entry z S T w y)))

  reassemble : ∀ n x → sumWords (piece {n} x) ≈ power U n x
  reassemble n x = trans (sumWords-single (word Z n x F.zero) (piece x)
    (λ w ne → miss x w F.zero (λ eq → ne (E.sym eq)))) (own {n} x _ E.refl)
