{-# OPTIONS --safe --without-K #-}
-- Error transport over a direct sum: `ApproxK` of two summands gives `ApproxK` of their direct sum.
--
-- `ApproxK h s e n S T` says that T = P + G + L, where P is a restriction of height ≤ h of m copies of S,
-- G has entries in 2^e ℤ, L has entries of absolute value ≤ 2^(-e), and m^(s+1) ≤ 2^n.  For tensors of
-- order ≥ 1 and the direct sum ⊕ of `Tensor.Legwise`:
--
--     ApproxK h s e n S₁ T₁,  ApproxK h s e n S₂ T₂
--       ⇒  ApproxK (h + σ) s e n (S₁ ⊕ S₂) (T₁ ⊕ T₂),         σ = n + a + 1,
--
-- when every leg of S₁ and S₂ has dimension ≤ 2^a.  The same error parameters e and n hold.
--
-- Proof.  Let m = max m₁ m₂.  Then m copies of S₁ ⊕ S₂ restrict, by selectors (height 0), to
-- (m₁ copies of S₁) ⊕ (m₂ copies of S₂): copies distribute over ⊕ (`copies-direct`) and fewer copies are a
-- restriction (`SelRestricts-copies-pad`).  Then the restrictions of height h act blockwise
-- (`HtRestricts-direct`).  The entries of G₁ ⊕ G₂ and L₁ ⊕ L₂ are entries of the summands or 0
-- (`direct-pres`), and the splitting T = P + (G + L) holds blockwise (`direct-split`).
--
-- Height.  Composing the selector with the blockwise restriction costs σ, where 2^σ bounds the leg
-- dimensions of the middle tensor (m₁ copies of S₁) ⊕ (m₂ copies of S₂): m_i ≤ m_i^(s+1) ≤ 2^n, so a leg of
-- m_i·d_i entries has ≤ 2^(n+a) coordinates and the block sum ≤ 2^(n+a+1) (`HtRestricts-trans`).  The height
-- does NOT stay h in general: a selector that sums several rows into one column (not injective) can add
-- numerators.  Example: the 1×2 matrix (b b) of selector type times the column (b, b)ᵀ with
-- b = (2^h−1)/(2^h−3) has entry 2b = 2(2^h−1)/(2^h−3), a fraction in lowest terms whose numerator exceeds 2^h.
-- The selectors used here (`copies-direct`, padding) are injective, so the true height is probably h, but
-- this needs injectivity to be tracked through `Arithmetic.DyadicRestrictionAssoc` and is not proved.
--
-- Source: the block-diagonal step in the addition case of Lemma 5.2 of "Arithmetic tensor geometry"
-- (OpenAI, Dec. 2026).
module Arithmetic.DyadicApproxKDirect where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; _^_; _⊔_) renaming (_+_ to _+ₙ_; _*_ to _×ₙ_)
import Data.Nat.Properties as NP
open import Data.List.Base using (List; []; _∷_; map)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Product.Base using (_,_)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ)
open import Relation.Binary.PropositionalEquality as ≡ using (_≡_; refl; sym; trans; cong; subst)
open import Arithmetic.HeightBoundedRestrictionEntry
open import Arithmetic.HeightBoundedRestriction
open import Arithmetic.DyadicRestriction using (copies; Div2; Small; HtRestricts-mono)
open import Arithmetic.DyadicRestrictionRefl using (Div2-zero; Small-zero)
open import Arithmetic.DyadicRestrictionOtimes6 using (ApproxK)
open import Arithmetic.DyadicRestrictionCoc using (SelRestricts-direct; SelRestricts-trans; SelRestricts→Ht)
open import Arithmetic.DyadicRestrictionCopiesOfCopies using (Dims-copies)
open import Arithmetic.DyadicRestrictionDirectHt using (HtRestricts-direct)
open import Arithmetic.DyadicCopiesDirect using (Same; nil; cons; zg; zgS; sameL; same-map; same-map-id; same-sym; same-trans; copies-direct)
open import Arithmetic.DyadicDirectProjection using (SelRestricts-copies-pad)
open import Arithmetic.DyadicDirectEntries using (direct-pres; direct-split)
open import Tensor.Finite CS
open import Tensor.Legwise using (Zip; leg; module Ops)
open Ops CS using (direct)

private variable
  ds es : Shape

-- The leg dimensions of a sum of two shapes of the same length.
private
  twice : ∀ n → n +ₙ n ≡ 2 ×ₙ n
  twice n = cong (n +ₙ_) (sym (NP.+-identityʳ n))

add-le : ∀ p {x y} → x ≤ 2 ^ p → y ≤ 2 ^ p → x +ₙ y ≤ 2 ^ suc p
add-le p x y = NP.≤-trans (NP.+-mono-≤ x y) (NP.≤-reflexive (twice (2 ^ p)))

Dims-zgS : ∀ {p ds es} → Dims p ds → Dims p es → (s : Same ds es) → Dims (suc p) (zgS s)
Dims-zgS []         []         nil      = []
Dims-zgS {p} (x ∷ xs) (y ∷ ys) (cons s) =
  add-le p x y ∷ Dims-zgS {p} xs ys s

-- A copy count m with m^(s+1) ≤ 2^n is at most 2^n.
count-le : ∀ s m n → m ^ suc s ≤ 2 ^ n → m ≤ 2 ^ n
count-le s zero    n _  = ℕ.z≤n
count-le s (suc m) n le =
  NP.≤-trans (NP.m≤m*n (suc m) (suc m ^ s) {{ℕ.>-nonZero (NP.m^n>0 (suc m) s)}}) le

ApproxK-⊕ : ∀ {d e ds es fs h s en n a} (z : Zip _+ₙ_ ds es fs)
  {S₁ T₁ : Tensor (d ∷ ds)} {S₂ T₂ : Tensor (e ∷ es)} →
  Dims a (d ∷ ds) → Dims a (e ∷ es) →
  ApproxK h s en n S₁ T₁ → ApproxK h s en n S₂ T₂ →
  ApproxK (h +ₙ suc (n +ₙ a)) s en n (direct (leg z) S₁ S₂) (direct (leg z) T₁ T₂)
ApproxK-⊕ {d} {e} {ds} {es} {h = h} {s} {en} {n} {a} z {S₁} {T₁} {S₂} {T₂} da db A B = record
  { m = m
  ; m-bound = mb
  ; Pₙ = direct (leg z) A.Pₙ B.Pₙ
  ; Gₙ = direct (leg z) A.Gₙ B.Gₙ
  ; Lₙ = direct (leg z) A.Lₙ B.Lₙ
  ; restr = HtRestricts-mono (NP.+-monoˡ-≤ _ (NP.≤-trans (NP.≤-reflexive (NP.+-identityʳ _)) (NP.≤-reflexive (NP.⊔-idem h))))
      (HtRestricts-trans dims (SelRestricts→Ht sel) (HtRestricts-direct ZZ′ (leg z) A.restr B.restr))
  ; high = direct-pres (Div2 en) (Div2-zero en) z A.high B.high
  ; low = direct-pres (Small en) (Small-zero en) z A.low B.low
  ; split = direct-split z A.split B.split }
  where
  module A = ApproxK A
  module B = ApproxK B
  m = A.m ⊔ B.m
  mb : m ^ suc s ≤ 2 ^ n
  mb with NP.⊔-sel A.m B.m
  ... | inj₁ r = subst (λ w → w ^ suc s ≤ 2 ^ n) (sym r) A.m-bound
  ... | inj₂ r = subst (λ w → w ^ suc s ≤ 2 ^ n) (sym r) B.m-bound
  sh : Same (map (A.m ×ₙ_) (d ∷ ds)) (map (B.m ×ₙ_) (e ∷ es))
  sh = same-trans (same-sym (same-map-id (A.m ×ₙ_) (d ∷ ds)))
         (same-trans (sameL (leg z)) (same-map-id (B.m ×ₙ_) (e ∷ es)))
  ZZ = zg (same-map (m ×ₙ_) (sameL (leg z)))
  ZZ′ = zg sh
  sel = SelRestricts-trans (copies-direct m (leg z) S₁ S₂)
          (SelRestricts-direct ZZ ZZ′ (SelRestricts-copies-pad (NP.m≤m⊔n A.m B.m) S₁)
                                      (SelRestricts-copies-pad (NP.m≤n⊔m A.m B.m) S₂))
  dims : Dims (suc (n +ₙ a)) (zgS sh)
  dims = Dims-zgS {n +ₙ a} (Dims-copies {n} {a} (count-le s A.m n A.m-bound) da)
                  (Dims-copies {n} {a} (count-le s B.m n B.m-bound) db) sh
