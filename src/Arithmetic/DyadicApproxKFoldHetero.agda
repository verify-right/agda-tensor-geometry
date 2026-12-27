{-# OPTIONS --safe --without-K #-}
-- `ApproxK-fold-once` for summands whose leg sizes differ (the blocks Xʲ ⊗ Zⁿ⁻ʲ of a power of a direct sum).
--
-- A summand is a tensor of shape `qs` together with a `Dist` that records only its order.  The shape of the
-- sum, `sumSh`, is computed from the shapes of the summands alone, so the sums of the source and target
-- tensors (and of Pₙ, Gₙ, Lₙ) have the same shape without any shape equation.  With
-- `sumT n f T = T₀ ⊕ … ⊕ Tₙ` and leg sizes ≤ 2^a,  n+1 ≤ 2^b:
--
--     ∀ i. ApproxK h s e n (F i) (G i)  ⇒  ApproxK (h + ((n+a) + (b+(n+a)))) s e n (⊕ᵢ F i) (⊕ᵢ G i)
--
-- The height does not depend on the number of summands (same argument as `Arithmetic.DyadicApproxKFoldOnce`).
-- `sumV-sumT` identifies `sumV` of `Arithmetic.DyadicRestrictionPascal` with `sumT`.
module Arithmetic.DyadicApproxKFoldHetero where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; _^_) renaming (_+_ to _+ₙ_; _*_ to _×ₙ_)
import Data.Nat.Properties as NP
open import Data.List.Base using (List; []; _∷_; map)
open import Data.List.Relation.Unary.All as All using (All; []; _∷_)
open import Data.Vec.Base using (Vec; []; _∷_; lookup)
open import Data.Fin.Base as Fin using (Fin)
open import Data.Product.Base using (_,_)
open import Data.Nat.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:+_; _:=_; con)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ)
open import Relation.Binary.PropositionalEquality as ≡ using (_≡_; refl; sym; trans; cong; subst)
open import Arithmetic.HeightBoundedRestrictionEntry
open import Arithmetic.HeightBoundedRestriction
open import Arithmetic.DyadicRestriction using (copies; HtRestricts-mono; Div2; Small)
open import Arithmetic.DyadicRestrictionRefl using (Div2-zero; Small-zero)
open import Arithmetic.DyadicRestrictionOtimes6 using (ApproxK)
open import Arithmetic.DyadicRestrictionCoc using (SelRestricts; SelRestricts-refl; SelRestricts-trans; SelRestricts-direct; SelRestricts→Ht)
open import Arithmetic.DyadicRestrictionCopiesOfCopies using (Dims-copies)
open import Arithmetic.DyadicRestrictionDirectHt using (HtRestricts-direct)
open import Arithmetic.DyadicCopiesDirect using (sameL; same-map; zg; copies-direct)
open import Arithmetic.DyadicDirectProjection using (SelRestricts-copies-pad)
open import Arithmetic.DyadicDirectEntries using (direct-pres; direct-split)
open import Arithmetic.DyadicApproxKDirect using (count-le)
open import Arithmetic.DyadicApproxKFoldOnce using (maxF; maxF-≤; maxF-bound)
open import Arithmetic.DyadicRestrictionPowerDirect using (Dist; end; leg)
open import Arithmetic.DyadicRestrictionPowerDirect2 using (Stage; stage)
open import Arithmetic.DyadicRestrictionPascal using (sS; zSum; sD; _⊕ₛ_; sumC; sumV)
open import Tensor.Finite CS
open import Tensor.Legwise using (Zip; module Ops)
open Ops CS using (direct)

private
  variable
    d e : ℕ
    ds es ds′ es′ : List ℕ

------------------------------------------------------------------------
-- Summand shapes and their sum

record Sh (ds es : Shape) : Set where
  constructor sh
  field
    qs   : Shape
    dist : Dist ds es qs

open Sh

_⊕Sh_ : Sh ds es → Sh ds es → Sh ds es
a ⊕Sh b = sh (sS (dist a) (dist b)) (sD (dist a) (dist b))

sumSh : ∀ n → (Fin (suc n) → Sh ds es) → Sh ds es
sumSh zero    f = f Fin.zero
sumSh (suc n) f = f Fin.zero ⊕Sh sumSh n (λ i → f (Fin.suc i))

sumT : ∀ n (f : Fin (suc n) → Sh ds es) → (∀ i → Tensor (qs (f i))) → Tensor (qs (sumSh n f))
sumT zero    f T = T Fin.zero
sumT (suc n) f T = direct (zSum (dist (f Fin.zero)) (dist (sumSh n (λ i → f (Fin.suc i)))))
                     (T Fin.zero) (sumT n (λ i → f (Fin.suc i)) (λ i → T (Fin.suc i)))

scaleD : ∀ M {ds es ps} → Dist ds es ps → Dist (map (M ×ₙ_) ds) (map (M ×ₙ_) es) (map (M ×ₙ_) ps)
scaleD M end     = end
scaleD M (leg D) = leg (scaleD M D)

scaleSh : ∀ M → Sh ds es → Sh (map (M ×ₙ_) ds) (map (M ×ₙ_) es)
scaleSh M a = sh (map (M ×ₙ_) (qs a)) (scaleD M (dist a))

------------------------------------------------------------------------
-- Entries of a sum

direct-pres-Z : ∀ (Q : ℚ → Set) → Q 0ℚ → ∀ {ps ps′} (D : Dist (d ∷ ds) (e ∷ es) ps) (D′ : Dist (d ∷ ds) (e ∷ es) ps′)
  {T : Tensor ps} {U : Tensor ps′} → (∀ x → Q (T x)) → (∀ x → Q (U x)) → ∀ x → Q (direct (zSum D D′) T U x)
direct-pres-Z Q q0 (leg D) (leg D′) = direct-pres Q q0 (zSum D D′)

direct-split-Z : ∀ {ps ps′} (D : Dist (d ∷ ds) (e ∷ es) ps) (D′ : Dist (d ∷ ds) (e ∷ es) ps′)
  {T P G L : Tensor ps} {U P′ G′ L′ : Tensor ps′} →
  (∀ x → T x ≡ P x ℚ.+ (G x ℚ.+ L x)) → (∀ x → U x ≡ P′ x ℚ.+ (G′ x ℚ.+ L′ x)) →
  ∀ x → direct (zSum D D′) T U x ≡ direct (zSum D D′) P P′ x ℚ.+ (direct (zSum D D′) G G′ x ℚ.+ direct (zSum D D′) L L′ x)
direct-split-Z (leg D) (leg D′) = direct-split (zSum D D′)

sumT-pres : ∀ (Q : ℚ → Set) → Q 0ℚ → ∀ n (f : Fin (suc n) → Sh (d ∷ ds) (e ∷ es)) (T : ∀ i → Tensor (qs (f i))) →
  (∀ i x → Q (T i x)) → ∀ x → Q (sumT n f T x)
sumT-pres Q q0 zero    f T h = h Fin.zero
sumT-pres Q q0 (suc n) f T h =
  direct-pres-Z Q q0 (dist (f Fin.zero)) (dist (sumSh n (λ i → f (Fin.suc i)))) (h Fin.zero)
    (sumT-pres Q q0 n (λ i → f (Fin.suc i)) (λ i → T (Fin.suc i)) (λ i → h (Fin.suc i)))

sumT-split : ∀ n (f : Fin (suc n) → Sh (d ∷ ds) (e ∷ es)) (T P G L : ∀ i → Tensor (qs (f i))) →
  (∀ i x → T i x ≡ P i x ℚ.+ (G i x ℚ.+ L i x)) →
  ∀ x → sumT n f T x ≡ sumT n f P x ℚ.+ (sumT n f G x ℚ.+ sumT n f L x)
sumT-split zero    f T P G L h = h Fin.zero
sumT-split (suc n) f T P G L h =
  direct-split-Z (dist (f Fin.zero)) (dist (sumSh n (λ i → f (Fin.suc i)))) (h Fin.zero)
    (sumT-split n (λ i → f (Fin.suc i)) (λ i → T (Fin.suc i)) (λ i → P (Fin.suc i)) (λ i → G (Fin.suc i)) (λ i → L (Fin.suc i)) (λ i → h (Fin.suc i)))

------------------------------------------------------------------------
-- Leg sizes of a sum

sS-bound : ∀ {ds es ps ps′ B B′} (D : Dist ds es ps) (D′ : Dist ds es ps′) →
  All (_≤ B) ps → All (_≤ B′) ps′ → All (_≤ B +ₙ B′) (sS D D′)
sS-bound end     end      []        []         = []
sS-bound (leg D) (leg D′) (p ∷ ps) (p′ ∷ ps′) = NP.+-mono-≤ p p′ ∷ sS-bound D D′ ps ps′

sumSh-bound : ∀ {B} n (f : Fin (suc n) → Sh ds es) → (∀ i → All (_≤ B) (qs (f i))) → All (_≤ suc n ×ₙ B) (qs (sumSh n f))
sumSh-bound {B = B} zero    f h = All.map (λ {x} p → NP.≤-trans p (NP.≤-reflexive (sym (NP.+-identityʳ B)))) (h Fin.zero)
sumSh-bound {B = B} (suc n) f h = sS-bound (dist (f Fin.zero)) (dist (sumSh n (λ i → f (Fin.suc i)))) (h Fin.zero)
  (sumSh-bound n (λ i → f (Fin.suc i)) (λ i → h (Fin.suc i)))

------------------------------------------------------------------------
-- Copies distribute over a sum, by selectors

sumT-copies : ∀ M n (f : Fin (suc n) → Sh ds es) (T : ∀ i → Tensor (qs (f i))) →
  SelRestricts (copies M (sumT n f T)) (sumT n (λ i → scaleSh M (f i)) (λ i → copies M (T i)))
sumT-copies M zero    f T = SelRestricts-refl _
sumT-copies M (suc n) f T =
  SelRestricts-trans (copies-direct M (zSum (dist (f Fin.zero)) (dist (sumSh n (λ i → f (Fin.suc i))))) (T Fin.zero) (sumT n (λ i → f (Fin.suc i)) (λ i → T (Fin.suc i))))
    (SelRestricts-direct (zg (same-map (M ×ₙ_) (sameL (zSum (dist (f Fin.zero)) (dist (sumSh n (λ i → f (Fin.suc i))))))))
       (zSum (dist (scaleSh M (f Fin.zero))) (dist (sumSh n (λ i → scaleSh M (f (Fin.suc i))))))
       (SelRestricts-refl (copies M (T Fin.zero)))
       (sumT-copies M n (λ i → f (Fin.suc i)) (λ i → T (Fin.suc i))))

------------------------------------------------------------------------
-- Blockwise restriction

sumT-Ht : ∀ {h} n (f : Fin (suc n) → Sh ds es) (g : Fin (suc n) → Sh ds′ es′)
  {S : ∀ i → Tensor (qs (f i))} {P : ∀ i → Tensor (qs (g i))} →
  (∀ i → HtRestricts h (S i) (P i)) → HtRestricts h (sumT n f S) (sumT n g P)
sumT-Ht zero    f g r = r Fin.zero
sumT-Ht {h = h} (suc n) f g r =
  HtRestricts-mono (NP.≤-reflexive (NP.⊔-idem h)) (HtRestricts-direct (zSum (dist (f Fin.zero)) (dist (sumSh n (λ i → f (Fin.suc i)))))
    (zSum (dist (g Fin.zero)) (dist (sumSh n (λ i → g (Fin.suc i))))) (r Fin.zero)
    (sumT-Ht n (λ i → f (Fin.suc i)) (λ i → g (Fin.suc i)) (λ i → r (Fin.suc i))))

------------------------------------------------------------------------
-- Padding, for summands of order at least one (this is what `Dist (d ∷ ds) (e ∷ es)` records)

copies-pad-Z : ∀ {m m′ ps} (D : Dist (d ∷ ds) (e ∷ es) ps) → m ≤ m′ → (S : Tensor ps) →
  SelRestricts (copies m′ S) (copies m S)
copies-pad-Z (leg D) le S = SelRestricts-copies-pad le S

------------------------------------------------------------------------
-- The transport

ApproxK-fold-hetero : ∀ {d e ds es h s en n a b} k (f : Fin (suc k) → Sh (d ∷ ds) (e ∷ es)) {F G : ∀ i → Tensor (qs (f i))} →
  suc k ≤ 2 ^ b → (∀ i → Dims a (qs (f i))) →
  (∀ i → ApproxK h s en n (F i) (G i)) →
  ApproxK (h +ₙ ((n +ₙ a) +ₙ (b +ₙ (n +ₙ a)))) s en n (sumT k f F) (sumT k f G)
ApproxK-fold-hetero {d} {e} {ds} {es} {h} {s} {en} {n} {a} {b} k f {F} {G} lb da A = record
  { m = M
  ; m-bound = mB
  ; Pₙ = sumT k f PP
  ; Gₙ = sumT k f GG
  ; Lₙ = sumT k f LL
  ; restr = HtRestricts-mono le
      (HtRestricts-trans dMid (SelRestricts→Ht (sumT-copies M k f F)) (sumT-Ht k (λ i → scaleSh M (f i)) f pad))
  ; high = sumT-pres (Div2 en) (Div2-zero en) k f GG (λ i → ApproxK.high (A i))
  ; low = sumT-pres (Small en) (Small-zero en) k f LL (λ i → ApproxK.low (A i))
  ; split = sumT-split k f G PP GG LL (λ i → ApproxK.split (A i))
  }
  where
  mm : Fin (suc k) → ℕ
  mm i = ApproxK.m (A i)
  PP GG LL : ∀ i → Tensor (qs (f i))
  PP i = ApproxK.Pₙ (A i)
  GG i = ApproxK.Gₙ (A i)
  LL i = ApproxK.Lₙ (A i)
  M : ℕ
  M = maxF (suc k) mm
  mB : M ^ suc s ≤ 2 ^ n
  mB = maxF-bound (suc k) s n mm (λ i → ApproxK.m-bound (A i))
  mle : ∀ i → mm i ≤ 2 ^ n
  mle i = count-le s (mm i) n (ApproxK.m-bound (A i))
  pad : ∀ i → HtRestricts ((h +ₙ 0) +ₙ (n +ₙ a)) (copies M (F i)) (PP i)
  pad i = HtRestricts-trans (Dims-copies {n} {a} (mle i) (da i))
            (SelRestricts→Ht (copies-pad-Z (dist (f i)) (maxF-≤ (suc k) mm i) (F i))) (ApproxK.restr (A i))
  dB : ∀ i → All (_≤ 2 ^ (n +ₙ a)) (map (M ×ₙ_) (qs (f i)))
  dB i = Dims-copies {n} {a} (count-le s M n mB) (da i)
  big : suc k ×ₙ 2 ^ (n +ₙ a) ≤ 2 ^ (b +ₙ (n +ₙ a))
  big = NP.≤-trans (NP.*-monoˡ-≤ (2 ^ (n +ₙ a)) lb) (NP.≤-reflexive (sym (NP.^-distribˡ-+-* 2 b (n +ₙ a))))
  dMid : Dims (b +ₙ (n +ₙ a)) (qs (sumSh k (λ i → scaleSh M (f i))))
  dMid = All.map (λ p → NP.≤-trans p big) (sumSh-bound k (λ i → scaleSh M (f i)) dB)
  le : (((h +ₙ 0) +ₙ (n +ₙ a)) +ₙ 0) +ₙ (b +ₙ (n +ₙ a)) ≤ h +ₙ ((n +ₙ a) +ₙ (b +ₙ (n +ₙ a)))
  le = NP.≤-reflexive (solve 4 (λ h n a b → ((h :+ con 0) :+ (n :+ a)) :+ con 0 :+ (b :+ (n :+ a)) := h :+ ((n :+ a) :+ (b :+ (n :+ a)))) refl h n a b)
