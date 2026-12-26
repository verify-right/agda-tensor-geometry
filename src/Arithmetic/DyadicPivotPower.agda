{-# OPTIONS --safe --without-K #-}
-- The pivot of a tensor power and the size of its quotients.
--
-- Let Y be a tensor of shape ds and p an index of ds.  The j-th tensor power `power Y j` has entries that are
-- products of j entries of Y, one for each of the j tensor factors.  The index pⱼ = (p , p , … , p), built leg by leg
-- with `combine`, picks the entry (Y p)^j:
--     power-pivot     power Y j (pivotIx ds p j) ≡ pw (Y p) j
-- Suppose Y p · inv₁ = 1 and X, Y are `Bounded a β`, so each entry is m/2^a with |m| ≤ 2^β.  Then
--     * (Y p)^j · inv₁^j = 1,
--     * |(Y p)^j| ≤ 2^(jβ),
--     * |X^j i · inv₁^j| ≤ 2^(jβ) for every index i of X^j.
-- The last bound comes from one general fact (`ratio-mag`): if S = M/2^k and T = N/2^k with integers M, N, S · inv = 1,
-- then M ≠ 0, hence |M| ≥ 1, and T · inv = N/M has absolute value at most |N|.  It is the magnitude estimate
-- used for the rounded ratios in Lemma 5.2 of "Arithmetic tensor geometry" (OpenAI, Dec. 2026,
-- https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf).
module Arithmetic.DyadicPivotPower where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; _^_; z≤n; s≤s) renaming (_+_ to _+ₙ_; _*_ to _×ₙ_)
import Data.Nat.Properties as NP
open import Data.List.Base using (List; []; _∷_; map)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Data.Empty using (⊥-elim)
open import Data.Fin.Base as Fin using (Fin; combine; remQuot)
import Data.Fin.Properties as FP
open import Data.Integer.Base as ℤ using (ℤ; +_)
import Data.Integer.Properties as ZP
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; 1ℚ)
import Data.Rational.Properties as QP
import Data.Rational.Unnormalised.Properties as UP
open import Data.Rational.Unnormalised.Base using (mkℚᵘ)
open import Data.Maybe.Base using (Maybe; nothing; just)
open import Relation.Nullary.Decidable.Core using (yes; no)
open import Relation.Binary.PropositionalEquality as ≡ using (_≡_; refl; sym; trans; cong; cong₂)
open import Tactic.RingSolver.Core.AlmostCommutativeRing using (fromCommutativeRing)

-- the solver cancels terms only when it can recognise 0
zero? : ∀ x → Maybe (0ℚ ≡ x)
zero? x with 0ℚ QP.≟ x
... | yes p = just p
... | no _  = nothing

open import Tactic.RingSolver.NonReflective (fromCommutativeRing QP.+-*-commutativeRing zero?) using (solve; _⊜_; _⊗_; _⊕_; ⊝_)
open import Arithmetic.IntegerRational using (ι)
open import Arithmetic.HeightBoundedRestrictionEntry
open import Arithmetic.HeightBoundedRestriction
open import Arithmetic.DyadicRestrictionOtimes3 using (Bounded; Mag; Mag-Dy; Dy-power)
open import Arithmetic.DyadicRestrictionSmallCopies using (ι-mono; mulMono; P-pos)
open import Tensor.Finite CS
open import Tensor.Legwise using (Zip; end; leg; unpair; power-step; module Ops)
open Ops CS using (kron; power)

------------------------------------------------------------------------
-- Powers in ℚ

pw : ℚ → ℕ → ℚ
pw x zero    = 1ℚ
pw x (suc n) = x ℚ.* pw x n

pw-inv : ∀ {y i} → y ℚ.* i ≡ 1ℚ → ∀ j → pw y j ℚ.* pw i j ≡ 1ℚ
pw-inv yi zero    = QP.*-identityˡ 1ℚ
pw-inv {y} {i} yi (suc j) =
  trans (solve 4 (λ y i a b → (y ⊗ a) ⊗ (i ⊗ b) ⊜ (y ⊗ i) ⊗ (a ⊗ b)) refl y i (pw y j) (pw i j))
    (trans (cong₂ ℚ._*_ yi (pw-inv yi j)) (QP.*-identityˡ 1ℚ))

------------------------------------------------------------------------
-- The repeated index

-- inverse of `unpair`
pairIx : ∀ {ds es fs} → Zip _×ₙ_ ds es fs → Index ds → Index es → Index fs
pairIx end tt tt = tt
pairIx (leg {e = e} z) (a , as) (b , bs) = combine a b , pairIx z as bs

unpair-pairIx : ∀ {ds es fs} (z : Zip _×ₙ_ ds es fs) (p : Index ds) (q : Index es) → unpair z (pairIx z p q) ≡ (p , q)
unpair-pairIx end tt tt = refl
unpair-pairIx (leg {e = e} z) (a , as) (b , bs) =
  trans (cong (λ r → ((proj₁ r , proj₁ (unpair z (pairIx z as bs))) , (proj₂ r , proj₂ (unpair z (pairIx z as bs)))))
           (FP.remQuot-combine a b))
        (cong (λ r → ((a , proj₁ r) , (b , proj₂ r))) (unpair-pairIx z as bs))

zeroIx : ∀ ds → Index (map (_^ 0) ds)
zeroIx []       = tt
zeroIx (d ∷ ds) = Fin.zero , zeroIx ds

-- the index (p , … , p) of the j-th power
pivotIx : ∀ ds → Index ds → ∀ j → Index (map (_^ j) ds)
pivotIx ds p zero    = zeroIx ds
pivotIx ds p (suc j) = pairIx (power-step ds j) p (pivotIx ds p j)

power-pivot : ∀ {ds} (Y : Tensor ds) (p : Index ds) j → power Y j (pivotIx ds p j) ≡ pw (Y p) j
power-pivot Y p zero    = refl
power-pivot {ds} Y p (suc j) =
  trans (cong₂ ℚ._*_ (cong (λ r → Y (proj₁ r)) u) (cong (λ r → power Y j (proj₂ r)) u))
        (cong (Y p ℚ.*_) (power-pivot Y p j))
  where u = unpair-pairIx (power-step ds j) p (pivotIx ds p j)

------------------------------------------------------------------------
-- Quotients of dyadic numbers

abs-ι : ∀ z → ℚ.∣ ι z ∣ ≡ ι (ℤ.+ ℤ.∣ z ∣)
abs-ι z = QP.toℚᵘ-injective (UP.≃-trans (QP.toℚᵘ-homo-∣-∣ (ι z))
  (UP.≃-trans (UP.∣-∣-cong (QP.toℚᵘ-fromℚᵘ (mkℚᵘ z 0)))
    (UP.≃-sym (QP.toℚᵘ-fromℚᵘ (mkℚᵘ (ℤ.+ ℤ.∣ z ∣) 0)))))

-- If M/2^k has an inverse then M ≠ 0.
num-pos : ∀ {k S inv M} → ι M ≡ P k ℚ.* S → S ℚ.* inv ≡ 1ℚ → 1 ≤ ℤ.∣ M ∣
num-pos {k} {S} {inv} {M} eM si = go ℤ.∣ M ∣ refl
  where
  go : ∀ n → ℤ.∣ M ∣ ≡ n → 1 ≤ n
  go (suc n) _ = s≤s z≤n
  go zero eq = ⊥-elim (QP.<⇒≢ (P-pos k) (sym Pk0))
    where
    ιM0 : ι M ≡ 0ℚ
    ιM0 = trans (cong ι (ZP.∣i∣≡0⇒i≡0 {M} eq)) refl
    PS0 : P k ℚ.* S ≡ 0ℚ
    PS0 = trans (sym eM) ιM0
    Pk0 : P k ≡ 0ℚ
    Pk0 = trans (sym (QP.*-identityʳ (P k)))
      (trans (cong (P k ℚ.*_) (sym si))
        (trans (sym (QP.*-assoc (P k) S inv)) (trans (cong (ℚ._* inv) PS0) (QP.*-zeroˡ inv))))

-- S = M/2^k, T = N/2^k, S · inv = 1:  |T · inv| ≤ |N|.
ratio-mag : ∀ {k B b b′ S T inv} → Dy k B S → Dy k b T → S ℚ.* inv ≡ 1ℚ → b ≤ 2 ^ b′ → Mag b′ (T ℚ.* inv)
ratio-mag {k} {b = b} {b′} {S} {T} {inv} (M , hM , eM) (N , hN , eN) si le =
  QP.≤-trans step (QP.≤-trans (ι-mono hN) (QP.≤-trans (ι-mono le) (QP.≤-reflexive (ι-P b′))))
  where
  1≤M : 1ℚ ℚ.≤ ι (ℤ.+ ℤ.∣ M ∣)
  1≤M = ι-mono {1} {ℤ.∣ M ∣} (num-pos {k} {S} {inv} {M} eM si)
  eqN : ι N ≡ (T ℚ.* inv) ℚ.* ι M
  eqN = trans eN (sym (trans (cong ((T ℚ.* inv) ℚ.*_) eM)
    (trans (solve 4 (λ t i p s → (t ⊗ i) ⊗ (p ⊗ s) ⊜ (p ⊗ t) ⊗ (s ⊗ i)) refl T inv (P k) S)
      (trans (cong ((P k ℚ.* T) ℚ.*_) si) (QP.*-identityʳ _)))))
  eqabs : ℚ.∣ T ℚ.* inv ∣ ℚ.* ι (ℤ.+ ℤ.∣ M ∣) ≡ ι (ℤ.+ ℤ.∣ N ∣)
  eqabs = trans (cong (ℚ.∣ T ℚ.* inv ∣ ℚ.*_) (sym (abs-ι M)))
    (trans (sym (QP.∣p*q∣≡∣p∣*∣q∣ (T ℚ.* inv) (ι M))) (trans (cong ℚ.∣_∣ (sym eqN)) (abs-ι N)))
  step : ℚ.∣ T ℚ.* inv ∣ ℚ.≤ ι (ℤ.+ ℤ.∣ N ∣)
  step = QP.≤-trans (QP.≤-reflexive (sym (QP.*-identityʳ ℚ.∣ T ℚ.* inv ∣)))
    (QP.≤-trans (mulMono {ℚ.∣ T ℚ.* inv ∣} (QP.0≤∣p∣ (T ℚ.* inv)) 1≤M) (QP.≤-reflexive eqabs))

------------------------------------------------------------------------
-- The pivot of a tensor power

record PivotPower {ds} (X Y : Tensor ds) (p : Index ds) (a β j : ℕ) : Set where
  field
    pⱼ    : Index (map (_^ j) ds)
    inv   : ℚ
    entry : power Y j pⱼ ≡ pw (Y p) j
    inv-law : power Y j pⱼ ℚ.* inv ≡ 1ℚ
    inv-mag : ∀ i → Mag (j ×ₙ β) (power X j i ℚ.* inv)
    pivot-mag : Mag (j ×ₙ β) (power Y j pⱼ)

pivot-power : ∀ {ds a β} (X Y : Tensor ds) (p : Index ds) (inv₁ : ℚ) → Y p ℚ.* inv₁ ≡ 1ℚ →
  Bounded a β X → Bounded a β Y → ∀ j → PivotPower X Y p a β j
pivot-power {ds} {a} {β} X Y p inv₁ si bX bY j = record
  { pⱼ = pⱼ
  ; inv = pw inv₁ j
  ; entry = en
  ; inv-law = il
  ; inv-mag = λ i → ratio-mag {b′ = j ×ₙ β} (Dy-power {a = a} {β = β} Y j bY pⱼ) (Dy-power {a = a} {β = β} X j bX i) il NP.≤-refl
  ; pivot-mag = Mag-Dy NP.≤-refl (Dy-power {a = a} {β = β} Y j bY pⱼ)
  }
  where
  pⱼ = pivotIx ds p j
  en : power Y j pⱼ ≡ pw (Y p) j
  en = power-pivot Y p j
  il : power Y j pⱼ ℚ.* pw inv₁ j ≡ 1ℚ
  il = trans (cong (ℚ._* pw inv₁ j) en) (pw-inv si j)
