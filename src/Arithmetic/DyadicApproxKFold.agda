{-# OPTIONS --safe --without-K #-}
-- Error transport over an N-fold direct sum.
--
-- For a family F : Fin N → Tensor of one shape, the N-fold direct sum is built by recursion like `copies`:
--
--     dsumF 0 F = 0,    dsumF (N+1) F = F 0 ⊕ dsumF N (F ∘ suc).
--
-- (For a constant family it is `copies N`.)  Binary transport (`ApproxK-⊕`) gives, by induction on N,
--
--     ∀ i. ApproxK h s e n (F i) (G i)   ⇒   ApproxK (h + N·σ) s e n (⊕ᵢ F i) (⊕ᵢ G i),   σ = n + (b + a) + 1,
--
-- for tensors of order ≥ 1 with leg dimensions ≤ 2^a and N ≤ 2^b: b + a bounds the legs of every partial
-- sum.  The empty sum is the zero tensor, which restricts to anything by zero maps (the first leg of
-- m = 0 copies is empty).  The same e and n hold for all N.  The height grows linearly in N; the exact
-- height h, as for the binary case, would need injective selectors (see `Arithmetic.DyadicApproxKDirect`).
module Arithmetic.DyadicApproxKFold where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; _^_) renaming (_+_ to _+ₙ_; _*_ to _×ₙ_)
import Data.Nat.Properties as NP
open import Data.List.Base using (List; []; _∷_; map)
open import Data.Fin.Base as Fin using (Fin)
open import Data.Product.Base using (_,_)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ)
open import Relation.Binary.PropositionalEquality as ≡ using (_≡_; refl; sym; trans; cong)
open import Arithmetic.HeightBoundedRestrictionEntry
open import Arithmetic.HeightBoundedRestriction
open import Arithmetic.DyadicRestriction using (copies; zipSuc; HtMaps-mono)
open import Arithmetic.DyadicRestrictionRefl using (Div2-zero; Small-zero)
open import Arithmetic.DyadicRestrictionTransitive using (Dims-mono)
open import Arithmetic.DyadicRestrictionOtimes6 using (ApproxK)
open import Arithmetic.DyadicSmallBlock using (ApproxK-mono)
open import Arithmetic.DyadicRestrictionCoc using (SelMaps→HtMaps)
open import Arithmetic.DyadicRestrictionCopiesOfCopies using (Dims-copies)
open import Arithmetic.DyadicCopiesDirect using (zmaps; SelMaps-zmaps; same-trans; same-sym; same-map-id)
open import Arithmetic.DyadicApproxKDirect using (ApproxK-⊕)
open import Tensor.Finite CS
open import Tensor.Restriction CS using (restricts)
open import Tensor.Legwise using (leg; module Ops)
open Ops CS using (direct)

dsumF : ∀ {d ds} N → (Fin N → Tensor (d ∷ ds)) → Tensor (map (N ×ₙ_) (d ∷ ds))
dsumF         zero    F = λ _ → 0ℚ
dsumF {d} {ds} (suc N) F = direct (zipSuc (d ∷ ds) N) (F Fin.zero) (dsumF N (λ i → F (Fin.suc i)))

-- The empty sum approximates itself at every height, with no copies.
ApproxK-empty : ∀ {d ds h s en n} (Z : Tensor (map (zero ×ₙ_) (d ∷ ds))) →
  ApproxK h s en n Z Z
ApproxK-empty {d} {ds} {h} {s} {en} {n} Z = record
  { m = 0
  ; m-bound = ℕ.z≤n
  ; Pₙ = Z ; Gₙ = λ _ → 0ℚ ; Lₙ = λ _ → 0ℚ
  ; restr = restricts (zmaps sh) (λ { ((), _) }) , HtMaps-mono ℕ.z≤n (SelMaps→HtMaps (SelMaps-zmaps sh))
  ; high = λ _ → Div2-zero en
  ; low = λ _ → Small-zero en
  ; split = λ { ((), _) } }
  where sh = same-map-id (zero ×ₙ_) (map (zero ×ₙ_) (d ∷ ds))

-- N-fold transport.
ApproxK-fold : ∀ {d ds h s en n a b} N {F G : Fin N → Tensor (d ∷ ds)} → N ≤ 2 ^ b → Dims a (d ∷ ds) →
  (∀ i → ApproxK h s en n (F i) (G i)) →
  ApproxK (h +ₙ N ×ₙ suc (n +ₙ (b +ₙ a))) s en n (dsumF N F) (dsumF N G)
ApproxK-fold {d} {ds} {h} {s} {en} {n} {a} {b} zero lb da A = ApproxK-empty {d} {ds} (λ _ → 0ℚ)
ApproxK-fold {d} {ds} {h} {s} {en} {n} {a} {b} (suc N) {F} {G} lb da A =
  ApproxK-mono (NP.≤-reflexive (trans (NP.+-assoc h (N ×ₙ σ) σ) (cong (h +ₙ_) (NP.+-comm (N ×ₙ σ) σ))))
    (ApproxK-⊕ {a = b +ₙ a} (zipSuc ds N)
      (Dims-mono (NP.m≤n+m a b) da)
      (Dims-copies {b} {a} {N} (NP.≤-trans (NP.n≤1+n N) lb) da)
      (ApproxK-mono {h = h} (NP.m≤m+n h (N ×ₙ σ)) (A Fin.zero))
      (ApproxK-fold {d} {ds} {h} {s} {en} {n} {a} {b} N {λ i → F (Fin.suc i)} {λ i → G (Fin.suc i)} (NP.≤-trans (NP.n≤1+n N) lb) da (λ i → A (Fin.suc i))))
  where σ = suc (n +ₙ (b +ₙ a))
