{-# OPTIONS --safe --without-K #-}
-- Monotonicity of `ApproxK` in all of its parameters.
--
-- `ApproxK h s e n S T` says that T is the sum P + G + L of a restriction P of height ≤ h of m copies of S,
-- an entrywise multiple G of 2^e, and an entrywise small error L, |L| ≤ 2^(-e), with m^(s+1) ≤ 2^n.
-- Each clause becomes weaker when the height bound h grows, the exponent e shrinks, or the budget n grows:
--
--     ApproxK h s e n S T,  h ≤ h′,  e′ ≤ e,  n ≤ n′   ⇒   ApproxK h′ s e′ n′ S T.
--
-- The same witnesses serve.  The height part is `ApproxK-mono`; divisibility and smallness are monotone in e
-- (`Div2-mono`, `Small-mono`); and m^(s+1) ≤ 2^n ≤ 2^n′.  This is the uniform padding needed to compare
-- approximations of different words at common parameters (Lemma 5.2 of "Arithmetic tensor geometry", OpenAI,
-- Dec. 2026, addition case).
module Arithmetic.DyadicApproxKWeaken where

open import Data.Nat.Base as ℕ using (ℕ; suc; _≤_; _^_)
import Data.Nat.Properties as NP
open import Arithmetic.HeightBoundedRestrictionEntry
open import Arithmetic.DyadicRestrictionTransitive using (Div2-mono; Small-mono)
open import Arithmetic.DyadicRestrictionOtimes6 using (ApproxK)
open import Arithmetic.DyadicSmallBlock using (ApproxK-mono)
open import Tensor.Finite CS

ApproxK-weaken : ∀ {gs h h′ s e e′ n n′} {S T : Tensor gs} →
  h ≤ h′ → e′ ≤ e → n ≤ n′ → ApproxK h s e n S T → ApproxK h′ s e′ n′ S T
ApproxK-weaken {h = h} {h′} {s} {e} {e′} {n} {n′} {S} {T} lh le ln A = ApproxK-mono lh (record
  { m = m
  ; m-bound = NP.≤-trans m-bound (NP.^-monoʳ-≤ 2 ln)
  ; Pₙ = Pₙ ; Gₙ = Gₙ ; Lₙ = Lₙ
  ; restr = restr
  ; high = λ i → Div2-mono le (high i)
  ; low = λ i → Small-mono le (low i)
  ; split = split })
  where open ApproxK A
