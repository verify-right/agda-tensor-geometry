{-# OPTIONS --safe --without-K #-}
-- Error transport over an N-fold direct sum with a height that does not grow with N.
--
-- `Arithmetic.DyadicApproxKFold.ApproxK-fold` adds the transport cost σ = n + (b + a) + 1 once per summand
-- (height h + N·σ), because it composes the selector with the height-bounded restriction at every binary step.
-- Here the selector part is assembled first, for all summands at once, and `HtRestricts-trans` is used only
-- twice:
--
--   1. per summand, to pad m_i copies of S_i to M = max m_i copies (middle dimensions ≤ 2^(n+a));
--   2. once, from M copies of ⊕ᵢ Sᵢ to ⊕ᵢ (M copies of Sᵢ) (middle dimensions ≤ 2^(b+(n+a)), N ≤ 2^b).
--
-- Between them the restrictions of height h + (n+a) act blockwise (`HtRestricts-direct`), which costs nothing.
--
--     ∀ i. ApproxK h s e n (F i) (G i)  ⇒  ApproxK (h + ((n+a) + (b+(n+a)))) s e n (⊕ᵢ F i) (⊕ᵢ G i)
--
-- for tensors of order ≥ 1 with leg dimensions ≤ 2^a and N ≤ 2^b.  The height is linear in n when b is.
-- This removes the factor N from the height of `ApproxK-fold`; the exact height h of the summands is not
-- needed, and no injectivity of the selectors is used.
-- Source: the block-diagonal step in the addition case of Lemma 5.2 of "Arithmetic tensor geometry"
-- (OpenAI, Dec. 2026).
module Arithmetic.DyadicApproxKFoldOnce where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; _^_; _⊔_) renaming (_+_ to _+ₙ_; _*_ to _×ₙ_)
import Data.Nat.Properties as NP
open import Data.List.Base using (List; []; _∷_; map)
open import Data.Fin.Base as Fin using (Fin)
open import Function.Base using (_$_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Product.Base using (_,_)
open import Data.Nat.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:+_; _:=_; con)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ)
import Data.Rational.Properties as QP
open import Relation.Binary.PropositionalEquality as ≡ using (_≡_; refl; sym; trans; cong; subst)
open import Arithmetic.HeightBoundedRestrictionEntry
open import Arithmetic.HeightBoundedRestriction
open import Arithmetic.DyadicRestriction using (copies; zipSuc; HtMaps-mono; HtRestricts-mono; Div2; Small)
open import Arithmetic.DyadicRestrictionRefl using (Div2-zero; Small-zero)
open import Arithmetic.DyadicRestrictionOtimes6 using (ApproxK)
open import Arithmetic.DyadicRestrictionCoc using (SelRestricts; SelRestricts-refl; SelRestricts-trans; SelRestricts-direct; SelRestricts→Ht; SelMaps→HtMaps)
open import Arithmetic.DyadicRestrictionCopiesOfCopies using (Dims-copies)
open import Arithmetic.DyadicRestrictionDirectHt using (HtRestricts-direct)
open import Arithmetic.DyadicCopiesDirect using (zmaps; SelMaps-zmaps; same-refl; same-trans; same-sym; same-map-id; sameL; same-map; Same; cons; zg; copies-direct)
open import Arithmetic.DyadicDirectProjection using (SelRestricts-copies-pad)
open import Arithmetic.DyadicDirectEntries using (direct-pres; direct-split)
open import Arithmetic.DyadicApproxKFold using (dsumF)
open import Arithmetic.DyadicApproxKDirect using (count-le)
open import Tensor.Finite CS
open import Tensor.Restriction CS using (restricts)
open import Tensor.Legwise using (Zip; leg; module Ops)
open Ops CS using (direct)

------------------------------------------------------------------------
-- The maximum of a family of copy counts

maxF : ∀ N → (Fin N → ℕ) → ℕ
maxF zero    f = 0
maxF (suc N) f = f Fin.zero ⊔ maxF N (λ i → f (Fin.suc i))

maxF-≤ : ∀ N (f : Fin N → ℕ) i → f i ≤ maxF N f
maxF-≤ (suc N) f Fin.zero    = NP.m≤m⊔n _ _
maxF-≤ (suc N) f (Fin.suc i) = NP.≤-trans (maxF-≤ N (λ j → f (Fin.suc j)) i) (NP.m≤n⊔m _ _)

maxF-bound : ∀ N s n (f : Fin N → ℕ) → (∀ i → f i ^ suc s ≤ 2 ^ n) → maxF N f ^ suc s ≤ 2 ^ n
maxF-bound zero    s n f h = ℕ.z≤n
maxF-bound (suc N) s n f h with NP.⊔-sel (f Fin.zero) (maxF N (λ i → f (Fin.suc i)))
... | inj₁ r = subst (λ w → w ^ suc s ≤ 2 ^ n) (sym r) (h Fin.zero)
... | inj₂ r = subst (λ w → w ^ suc s ≤ 2 ^ n) (sym r) (maxF-bound N s n (λ i → f (Fin.suc i)) (λ i → h (Fin.suc i)))

------------------------------------------------------------------------
-- Entries of an N-fold sum

dsumF-pres : ∀ (Q : ℚ → Set) → Q 0ℚ → ∀ {d ds} N (F : Fin N → Tensor (d ∷ ds)) →
  (∀ i x → Q (F i x)) → ∀ x → Q (dsumF N F x)
dsumF-pres Q q0 zero    F hF x = q0
dsumF-pres Q q0 {d} {ds} (suc N) F hF x =
  direct-pres Q q0 (zipSuc ds N) (hF Fin.zero) (dsumF-pres Q q0 N (λ i → F (Fin.suc i)) (λ i → hF (Fin.suc i))) x

dsumF-split : ∀ {d ds} N (T P G L : Fin N → Tensor (d ∷ ds)) →
  (∀ i x → T i x ≡ P i x ℚ.+ (G i x ℚ.+ L i x)) →
  ∀ x → dsumF N T x ≡ dsumF N P x ℚ.+ (dsumF N G x ℚ.+ dsumF N L x)
dsumF-split zero    T P G L h x = sym (trans (cong (ℚ._+_ 0ℚ) (QP.+-identityˡ 0ℚ)) (QP.+-identityˡ 0ℚ))
dsumF-split {d} {ds} (suc N) T P G L h x =
  direct-split (zipSuc ds N) (h Fin.zero)
    (dsumF-split N (λ i → T (Fin.suc i)) (λ i → P (Fin.suc i)) (λ i → G (Fin.suc i)) (λ i → L (Fin.suc i)) (λ i → h (Fin.suc i))) x

------------------------------------------------------------------------
-- Blockwise restriction

dsumF-Ht : ∀ {d ds e es h} (sm : Same es ds) N {S : Fin N → Tensor (e ∷ es)} {P : Fin N → Tensor (d ∷ ds)} →
  (∀ i → HtRestricts h (S i) (P i)) → HtRestricts h (dsumF N S) (dsumF N P)
dsumF-Ht {d} {ds} {e} {es} {h} sm zero {S} {P} r =
  restricts (zmaps sh) (λ { ((), _) }) , HtMaps-mono ℕ.z≤n (SelMaps→HtMaps (SelMaps-zmaps sh))
  where sh = same-map (zero ×ₙ_) (cons {d} {e} (same-sym sm))
dsumF-Ht {d} {ds} {e} {es} {h} sm (suc N) {S} {P} r =
  HtRestricts-mono (NP.≤-reflexive (NP.⊔-idem h))
    (HtRestricts-direct (zipSuc (e ∷ es) N) (zipSuc (d ∷ ds) N) (r Fin.zero)
      (dsumF-Ht sm N (λ i → r (Fin.suc i))))

------------------------------------------------------------------------
-- Copies distribute over an N-fold sum, by selectors

dsumF-copies : ∀ {d ds} M N (F : Fin N → Tensor (d ∷ ds)) →
  SelRestricts (copies M (dsumF N F)) (dsumF N (λ i → copies M (F i)))
dsumF-copies {d} {ds} M zero F =
  restricts (zmaps sh) (λ { ((), _) }) , SelMaps-zmaps sh
  where
  sh0 = d ∷ ds
  sh = same-sym $ same-trans (same-sym (same-map-id (M ×ₙ_) (map (zero ×ₙ_) sh0)))
         (same-trans (same-sym (same-map-id (zero ×ₙ_) sh0))
           (same-trans (same-map-id (M ×ₙ_) sh0) (same-map-id (zero ×ₙ_) (map (M ×ₙ_) sh0))))
dsumF-copies {d} {ds} M (suc N) F =
  SelRestricts-trans (copies-direct M (zipSuc (d ∷ ds) N) (F Fin.zero) (dsumF N (λ i → F (Fin.suc i))))
    (SelRestricts-direct (zg (same-map (M ×ₙ_) (sameL (zipSuc (d ∷ ds) N)))) (zipSuc (map (M ×ₙ_) (d ∷ ds)) N)
       (SelRestricts-refl (copies M (F Fin.zero)))
       (dsumF-copies M N (λ i → F (Fin.suc i))))

------------------------------------------------------------------------
-- The transport

ApproxK-fold-once : ∀ {d ds h s en n a b} N {F G : Fin N → Tensor (d ∷ ds)} → N ≤ 2 ^ b → Dims a (d ∷ ds) →
  (∀ i → ApproxK h s en n (F i) (G i)) →
  ApproxK (h +ₙ ((n +ₙ a) +ₙ (b +ₙ (n +ₙ a)))) s en n (dsumF N F) (dsumF N G)
ApproxK-fold-once {d} {ds} {h} {s} {en} {n} {a} {b} N {F} {G} lb da A = record
  { m = M
  ; m-bound = mB
  ; Pₙ = dsumF N PP
  ; Gₙ = dsumF N GG
  ; Lₙ = dsumF N LL
  ; restr = HtRestricts-mono le
      (HtRestricts-trans dMid (SelRestricts→Ht (dsumF-copies M N F)) (dsumF-Ht (same-sym (same-map-id (M ×ₙ_) ds)) N pad))
  ; high = dsumF-pres (Div2 en) (Div2-zero en) N GG (λ i → ApproxK.high (A i))
  ; low = dsumF-pres (Small en) (Small-zero en) N LL (λ i → ApproxK.low (A i))
  ; split = dsumF-split N G PP GG LL (λ i → ApproxK.split (A i))
  }
  where
  mm : Fin N → ℕ
  mm i = ApproxK.m (A i)
  PP GG LL : Fin N → Tensor (d ∷ ds)
  PP i = ApproxK.Pₙ (A i)
  GG i = ApproxK.Gₙ (A i)
  LL i = ApproxK.Lₙ (A i)
  M : ℕ
  M = maxF N mm
  mB : M ^ suc s ≤ 2 ^ n
  mB = maxF-bound N s n mm (λ i → ApproxK.m-bound (A i))
  mle : ∀ i → mm i ≤ 2 ^ n
  mle i = count-le s (mm i) n (ApproxK.m-bound (A i))
  pad : ∀ i → HtRestricts ((h +ₙ 0) +ₙ (n +ₙ a)) (copies M (F i)) (PP i)
  pad i = HtRestricts-trans (Dims-copies {n} {a} (mle i) da)
            (SelRestricts→Ht (SelRestricts-copies-pad (maxF-≤ N mm i) (F i))) (ApproxK.restr (A i))
  dMid : Dims (b +ₙ (n +ₙ a)) (map (N ×ₙ_) (map (M ×ₙ_) (d ∷ ds)))
  dMid = Dims-copies {b} {n +ₙ a} lb (Dims-copies {n} {a} (count-le s M n mB) da)
  le : (((h +ₙ 0) +ₙ (n +ₙ a)) +ₙ 0) +ₙ (b +ₙ (n +ₙ a)) ≤ h +ₙ ((n +ₙ a) +ₙ (b +ₙ (n +ₙ a)))
  le = NP.≤-reflexive (solve 4 (λ h n a b → ((h :+ con 0) :+ (n :+ a)) :+ con 0 :+ (b :+ (n :+ a)) := h :+ ((n :+ a) :+ (b :+ (n :+ a)))) refl h n a b)
