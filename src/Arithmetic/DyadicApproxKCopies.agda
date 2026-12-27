{-# OPTIONS --safe --without-K #-}
-- Copies of an ApproxK.
--
-- `copiesCopies-rev`: m copies of m′ copies of Z restrict to m·m′ copies of Z, by selector matrices
-- (the converse of `copiesCopies`); `copies-swap`: m copies of c copies of Z restrict to c copies of m copies of Z.
--
-- `ApproxK-copies`: if c ≤ 2^t and  ApproxK h s (t+e) n S T,  then  ApproxK h s e n (copies c S) (copies c T).
-- The m copies of c·S needed by the definition are c copies of m·S (swap), which restrict to c copies of Pₙ;
-- the errors Gₙ, Lₙ are replaced by their copies: `Div2-copies` keeps the exponent and `Small-copies` loses t bits.
module Arithmetic.DyadicApproxKCopies where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; _^_) renaming (_+_ to _+ₙ_; _*_ to _×ₙ_)
import Data.Nat.Properties as NP
open import Data.List.Base using (List; []; _∷_; map)
open import Data.Product.Base using (_,_)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ)
import Data.Rational.Properties as QP
open import Relation.Binary.PropositionalEquality as ≡ using (_≡_; refl; sym; trans; cong)
open import Arithmetic.HeightBoundedRestrictionEntry
open import Arithmetic.HeightBoundedRestriction
open import Arithmetic.DyadicRestriction using (copies; zipSuc; HtRestricts-mono)
open import Arithmetic.DyadicRestrictionCoc
open import Arithmetic.DyadicRestrictionCopies using (copies-cong; HtRestricts-copies)
open import Arithmetic.DyadicRestrictionCopiesOfCopies using (zipAB; copiesCopies)
open import Arithmetic.DyadicRestrictionCopiesDiv2 using (Div2-copies)
open import Arithmetic.DyadicRestrictionSmallCopies using (Small-copies)
open import Arithmetic.DyadicRestrictionDirectLemmas using (copies-add-rev)
open import Arithmetic.DyadicRestrictionTransitive using (Div2-mono; copies-+)
open import Arithmetic.DyadicRestrictionCopiesOfCopies using (Dims-copies)
open import Arithmetic.DyadicRestrictionOtimes6 using (ApproxK)
open import Tensor.Finite CS
open import Tensor.Restriction CS using (restricts)
open import Tensor.Legwise using (Zip; end; leg; module Ops)

private
  variable
    ds : Shape

zrev : ∀ m′ ds → Maps (map ((0 ×ₙ m′) ×ₙ_) ds) (map (0 ×ₙ_) (map (m′ ×ₙ_) ds))
zrev m′ []       = []
zrev m′ (d ∷ ds) = (λ ()) ∷ zrev m′ ds

zrev-sel : ∀ m′ ds → SelMaps (zrev m′ ds)
zrev-sel m′ []       = []
zrev-sel m′ (d ∷ ds) = (λ ()) ∷ zrev-sel m′ ds

zrev-eq : ∀ m′ ds (Z : Tensor ds) (x : Index (map ((0 ×ₙ m′) ×ₙ_) ds)) →
  act (zrev m′ ds) (copies 0 (copies m′ Z)) x ≡ copies (0 ×ₙ m′) Z x
zrev-eq m′ []       Z tt       = refl
zrev-eq m′ (d ∷ ds) Z (() , _)

copiesCopies-rev : ∀ m m′ (Z : Tensor ds) → SelRestricts (copies m (copies m′ Z)) (copies (m ×ₙ m′) Z)
copiesCopies-rev {ds} zero m′ Z = restricts (zrev m′ ds) (zrev-eq m′ ds Z) , zrev-sel m′ ds
copiesCopies-rev {ds} (suc m) m′ Z =
  SelRestricts-trans
    (SelRestricts-direct (zipSuc (map (m′ ×ₙ_) ds) m) (zipAB (m′ ×ₙ_) ((m ×ₙ m′) ×ₙ_) ds)
      (SelRestricts-refl (copies m′ Z)) (copiesCopies-rev m m′ Z))
    (copies-add-rev m′ (m ×ₙ m′) Z)

private
  cong-copies : ∀ {a b : ℕ} → a ≡ b → (Z : Tensor ds) → SelRestricts (copies a Z) (copies b Z)
  cong-copies refl Z = SelRestricts-refl _

copies-swap : ∀ m c (Z : Tensor ds) → SelRestricts (copies m (copies c Z)) (copies c (copies m Z))
copies-swap m c Z =
  SelRestricts-trans (copiesCopies-rev m c Z)
    (SelRestricts-trans (cong-copies (NP.*-comm m c) Z) (copiesCopies c m Z))

------------------------------------------------------------------------

-- m ≤ 2^n from m^(s+1) ≤ 2^n.
m≤2^n : ∀ {m s n} → m ^ suc s ≤ 2 ^ n → m ≤ 2 ^ n
m≤2^n {zero}  _  = ℕ.z≤n
m≤2^n {suc m} {s} le = NP.≤-trans (NP.≤-trans (NP.≤-reflexive (sym (NP.^-identityʳ (suc m)))) (NP.^-monoʳ-≤ (suc m) (ℕ.s≤s (ℕ.z≤n {s})))) le

-- The height gains t + n + σ for the middle tensor of the transitivity step.
ApproxK-copies : ∀ {gs h s t e n σ} c {S T : Tensor gs} → Dims σ gs → c ≤ 2 ^ t → ApproxK h s (t +ₙ e) n S T →
  ApproxK ((h +ₙ 0) +ₙ (t +ₙ (n +ₙ σ))) s e n (copies c S) (copies c T)
ApproxK-copies {s = s} {t = t} {e} {n} {σ} c {S} {T} dσ ct A = record
  { m = A.m
  ; m-bound = A.m-bound
  ; Pₙ = copies c A.Pₙ
  ; Gₙ = copies c A.Gₙ
  ; Lₙ = copies c A.Lₙ
  ; restr = HtRestricts-trans {h = 0} {h′ = _} dMid (SelRestricts→Ht (copies-swap A.m c S)) (HtRestricts-copies c A.restr)
  ; high = λ i → Div2-mono (NP.m≤n+m e t) (Div2-copies c A.high i)
  ; low = Small-copies {s = t} {j = e} c ct A.low
  ; split = λ i → trans (cong (λ w → w) (split-copies i)) refl
  }
  where
  module A = ApproxK A
  dMid : Dims (t +ₙ (n +ₙ σ)) (map (c ×ₙ_) (map (A.m ×ₙ_) _))
  dMid = Dims-copies {t} {n +ₙ σ} {c} ct (Dims-copies {n} {σ} {A.m} (m≤2^n {A.m} {s} {n} A.m-bound) dσ)
  split-copies : ∀ i → copies c T i ≡ copies c A.Pₙ i ℚ.+ (copies c A.Gₙ i ℚ.+ copies c A.Lₙ i)
  split-copies i = trans (copies-cong c A.split i)
    (trans (copies-+ c A.Pₙ (λ x → A.Gₙ x ℚ.+ A.Lₙ x) i) (cong (copies c A.Pₙ i ℚ.+_) (copies-+ c A.Gₙ A.Lₙ i)))
