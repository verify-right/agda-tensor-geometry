{-# OPTIONS --safe --without-K #-}
-- Bounded entry height: the hypothesis that makes the cross terms of ⪯M ⊗ divisible and small.
--
-- Status of the correspondence with the paper.  The relation ⪯M (`Arithmetic.DyadicRestriction`) is a reading of
-- Definition 5.1 of "Arithmetic tensor geometry" (OpenAI, Dec. 2026).  Whether the paper's hypotheses on X, Y
-- (rational tensors) imply the bounded-height hypothesis below, and so whether the ⊗-compatibility proved from it
-- is the paper's Lemma 5.3, is UNRESOLVED.  Nothing here claims that it is.
--
-- Hypothesis.  A tensor T has bounded entry height (a , β) (`Bounded a β T`) when every entry is m / 2^a with an
-- integer |m| ≤ 2^β: entries lie in 2^(-a) ℤ and have absolute value at most 2^β.  Integral tensors with entries of
-- absolute value at most 2^β are the case a = 0.
--
-- Why it is needed.  For Xⁿ = P + G + L and X′ⁿ = P′ + G′ + L′ the product Xⁿ ⊗ X′ⁿ differs from P ⊗ P′ by
--     (P ⊗ G′ + G ⊗ X′ⁿ)  +  (P ⊗ L′ + L ⊗ X′ⁿ) .
-- The first sum must lie in 2^(cn) ℤ although P and X′ⁿ are only rational; this holds when their denominators are
-- bounded by 2^(O(n)).  The second sum must be small although P and X′ⁿ are large; this holds when their entries
-- are bounded by 2^(O(n)).  Without a bound on denominators (for example 3^(-n)), the first sum need not lie in
-- 2^(cn) ℤ.
--
-- Proved here (all entrywise, exponents explicit and linear in n):
--     Dy-power   Bounded a β T  ⇒  Tⁿ has bounded entry height (n·a , n·β)
--     Dy-copies  entries of copies m T have denominator 2^k and numerator at most m·b
--     Dy-act     a restriction with maps of height ≤ h (legs of dimension ≤ 2^s, r legs) maps entries of
--                denominator 2^k, numerator ≤ b to entries of denominator 2^(r·h + k), numerator ≤ 2^(r·(s+h+h))·b
--     Div2-*Dy, Small-*Mag   the two cross-term estimates
--     Div2-kron, Small-kron  their kron versions
module Arithmetic.DyadicRestrictionOtimes3 where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; _^_) renaming (_+_ to _+ₙ_; _*_ to _×ₙ_)
import Data.Nat.Properties as NP
open import Data.Nat.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:+_; _:*_; _:=_; con)
open import Data.List.Base using (List; []; _∷_; map; length)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Fin.Base using (Fin)
import Data.Fin.Base as Fin
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Integer.Base as ℤ using (ℤ)
import Data.Integer.Properties as ZP
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; 1ℚ)
open import Data.Rational.Unnormalised.Base using (mkℚᵘ)
import Data.Rational.Unnormalised.Properties as UP
import Data.Rational.Properties as QP
open import Algebra.Bundles using (CommutativeRing)
open import Relation.Binary.PropositionalEquality as ≡ using (_≡_; refl; sym; trans; cong; subst)
open import Arithmetic.HeightBoundedRestrictionEntry
open import Arithmetic.IntegerRational using (ι; *-homo)
open import Arithmetic.HeightBoundedRestriction
open import Arithmetic.DyadicRestriction using (copies; zipSuc; Div2; Small)
open import Arithmetic.DyadicRestrictionCopiesDiv2 using (Sel-pres; SelMaps-left; SelMaps-right)
open import Arithmetic.DyadicRestrictionSmallCopies using (ι-mono; mulMono; 0≤P; P-pos; cancelPos)
open import Tensor.Finite CS
open import Tensor.Legwise using (Zip; unpair; module Ops)
open Ops CS using (kron; power)
import Algebra.Solver.CommutativeMonoid (CommutativeRing.*-commutativeMonoid QP.+-*-commutativeRing) as MulS

private
  variable
    ds es fs : Shape

------------------------------------------------------------------------
-- The hypothesis

-- Every entry is m / 2^a with |m| ≤ 2^β.
Bounded : ℕ → ℕ → Tensor ds → Set
Bounded a β T = ∀ i → Dy a (2 ^ β) (T i)

-- Integral entries of absolute value at most 2^β.
Integral : ℕ → Tensor ds → Set
Integral β = Bounded 0 β

-- |q| ≤ 2^t.
Mag : ℕ → ℚ → Set
Mag t q = ℚ.∣ q ∣ ℚ.≤ P t

------------------------------------------------------------------------
-- Powers

Dy-power : ∀ {a β} (T : Tensor ds) n → Bounded a β T → Bounded (n ×ₙ a) (n ×ₙ β) (power T n)
Dy-power T zero    bT _ = Ht-1
Dy-power {a = a} {β} T (suc n) bT i =
  Dy-mono (NP.≤-reflexive (sym (NP.^-distribˡ-+-* 2 β (n ×ₙ β))))
    (Dy-* (bT _) (Dy-power T n bT _))

------------------------------------------------------------------------
-- Copies

Dy-copies : ∀ {ds k b} m {T : Tensor ds} → (∀ i → Dy k b (T i)) → ∀ i → Dy k (m ×ₙ b) (copies m T i)
Dy-copies {k = k} zero    dT i = Dy-0 k
Dy-copies {ds} {k} {b} (suc m) {T} dT i =
  Dy-+ {k} {b} {m ×ₙ b}
    (Sel-pres (Dy k b) (Dy-mono ℕ.z≤n (Dy-0 k)) (SelMaps-left (zipSuc ds m)) dT i)
    (Sel-pres (Dy k (m ×ₙ b)) (Dy-mono ℕ.z≤n (Dy-0 k)) (SelMaps-right (zipSuc ds m)) (Dy-copies m dT) i)

------------------------------------------------------------------------
-- Restrictions

private
  arith : ∀ s h R b → 2 ^ s ×ₙ (2 ^ (h +ₙ h) ×ₙ (2 ^ R ×ₙ b)) ≡ 2 ^ ((s +ₙ (h +ₙ h)) +ₙ R) ×ₙ b
  arith s h R b =
    trans (solve 4 (λ x y z b → x :* (y :* (z :* b)) := ((x :* y) :* z) :* b) refl (2 ^ s) (2 ^ (h +ₙ h)) (2 ^ R) b)
    (cong (_×ₙ b) (trans (cong (_×ₙ 2 ^ R) (sym (NP.^-distribˡ-+-* 2 s (h +ₙ h))))
                         (sym (NP.^-distribˡ-+-* 2 (s +ₙ (h +ₙ h)) R))))

-- r legs of height ≤ h, leg dimensions ≤ 2^s.
Dy-act : ∀ {es ds h s k b} {As : Maps es ds} → HtMaps h As → Dims s ds → {T : Tensor ds} →
  (∀ is → Dy k b (T is)) → ∀ js →
  Dy (length ds ×ₙ h +ₙ k) (2 ^ (length ds ×ₙ (s +ₙ (h +ₙ h))) ×ₙ b) (act As T js)
Dy-act {k = k} {b} []        _ dT tt = Dy-mono (NP.≤-reflexive (sym (NP.+-identityʳ b))) (dT tt)
Dy-act {ds = d ∷ ds} {h = h} {s = s} {k = k} {b = b} (_∷_ {A = A} {As = As} hA hAs) (dle ∷ dims) {T} dT (j′ , js) =
  subst (λ e → Dy e (2 ^ (suc (length ds) ×ₙ (s +ₙ (h +ₙ h))) ×ₙ b) (act (A ∷ As) T (j′ , js)))
        (sym (NP.+-assoc h (length ds ×ₙ h) k))
        (Dy-mono bound step)
  where
  R : ℕ
  R = length ds ×ₙ (s +ₙ (h +ₙ h))
  term : ∀ i → Dy (h +ₙ (length ds ×ₙ h +ₙ k)) (2 ^ (h +ₙ h) ×ₙ (2 ^ R ×ₙ b)) (A j′ i ℚ.* act As (tail-at T i) js)
  term i = Dy-* {b = 2 ^ (h +ₙ h)} (hA j′ i) (Dy-act {h = h} {s = s} {k = k} {b = b} hAs dims {tail-at T i} (λ is → dT (i , is)) js)
  step : Dy (h +ₙ (length ds ×ₙ h +ₙ k)) (d ×ₙ (2 ^ (h +ₙ h) ×ₙ (2 ^ R ×ₙ b))) (act (A ∷ As) T (j′ , js))
  step = Dy-sum d {λ i → A j′ i ℚ.* act As (tail-at T i) js} term
  bound : d ×ₙ (2 ^ (h +ₙ h) ×ₙ (2 ^ R ×ₙ b)) ≤ 2 ^ (suc (length ds) ×ₙ (s +ₙ (h +ₙ h))) ×ₙ b
  bound = NP.≤-trans (NP.*-monoˡ-≤ _ dle) (NP.≤-reflexive (arith s h R b))

------------------------------------------------------------------------
-- Magnitude

private
  abs-ι : ∀ z → ℚ.∣ ι z ∣ ≡ ι (ℤ.+ ℤ.∣ z ∣)
  abs-ι z = QP.toℚᵘ-injective (UP.≃-trans (QP.toℚᵘ-homo-∣-∣ (ι z))
    (UP.≃-trans (UP.∣-∣-cong (QP.toℚᵘ-fromℚᵘ (mkℚᵘ z 0)))
      (UP.≃-sym (QP.toℚᵘ-fromℚᵘ (mkℚᵘ (ℤ.+ ℤ.∣ z ∣) 0)))))

  mulMonoʳ : ∀ {r p q} → 0ℚ ℚ.≤ r → p ℚ.≤ q → p ℚ.* r ℚ.≤ q ℚ.* r
  mulMonoʳ {r} 0≤r le = QP.*-monoʳ-≤-nonNeg r {{ℚ.nonNegative 0≤r}} le

  one≤P : ∀ k → 1ℚ ℚ.≤ P k
  one≤P k = subst (1ℚ ℚ.≤_) (ι-P k) (ι-mono {1} {2 ^ k} (NP.m^n>0 2 k))

-- A bounded entry has |q| ≤ 2^t when its numerator bound is at most 2^t.
Mag-Dy : ∀ {k B t q} → B ≤ 2 ^ t → Dy k B q → Mag t q
Mag-Dy {k} {B} {t} {q} le (m , hm , e) =
  QP.≤-trans (QP.≤-trans (QP.≤-reflexive (sym (QP.*-identityˡ ℚ.∣ q ∣))) (mulMonoʳ (QP.0≤∣p∣ q) (one≤P k)))
  (QP.≤-trans (QP.≤-reflexive lhs) (QP.≤-trans (ι-mono hm) (QP.≤-trans (ι-mono le) (QP.≤-reflexive (ι-P t)))))
  where
  lhs : P k ℚ.* ℚ.∣ q ∣ ≡ ι (ℤ.+ ℤ.∣ m ∣)
  lhs = trans (cong (ℚ._* ℚ.∣ q ∣) (sym (QP.0≤p⇒∣p∣≡p (0≤P k))))
        (trans (sym (QP.∣p*q∣≡∣p∣*∣q∣ (P k) q)) (trans (cong ℚ.∣_∣ (sym e)) (abs-ι m)))

------------------------------------------------------------------------
-- The cross-term estimates

-- A ∈ 2^(-k) ℤ and y ∈ 2^(k+j) ℤ give A·y ∈ 2^j ℤ.
Div2-*Dy : ∀ {k B j A y} → Dy k B A → Div2 (k +ₙ j) y → Div2 j (A ℚ.* y)
Div2-*Dy {k} {B} {j} {A} {y} (m , _ , eA) (z , ey) = m ℤ.* z ,
  trans (cong (A ℚ.*_) ey)
  (trans (cong (λ t → A ℚ.* (t ℚ.* ι z)) (P-+ k j))
  (trans (MulS.solve 4 (λ a p q x → (a MulS.⊕ ((p MulS.⊕ q) MulS.⊕ x)) , (q MulS.⊕ ((p MulS.⊕ a) MulS.⊕ x))) refl A (P k) (P j) (ι z))
  (trans (cong (λ t → P j ℚ.* (t ℚ.* ι z)) (sym eA))
         (cong (P j ℚ.*_) (sym (*-homo m z))))))

Div2-*Dyʳ : ∀ {k B j A y} → Dy k B A → Div2 (k +ₙ j) y → Div2 j (y ℚ.* A)
Div2-*Dyʳ {A = A} {y} dA dy = subst (Div2 _) (QP.*-comm A y) (Div2-*Dy dA dy)

-- |A| ≤ 2^t and |y| ≤ 2^-(t+j) give |A·y| ≤ 2^-j.
Small-*Mag : ∀ {t j A y} → Mag t A → Small (t +ₙ j) y → Small j (A ℚ.* y)
Small-*Mag {t} {j} {A} {y} mA sy =
  QP.≤-trans (QP.≤-reflexive (cong (P j ℚ.*_) (QP.∣p*q∣≡∣p∣*∣q∣ A y)))
  (QP.≤-trans (mulMono (0≤P j) (mulMonoʳ (QP.0≤∣p∣ y) mA))
  (QP.≤-trans (QP.≤-reflexive eq) sy))
  where
  eq : P j ℚ.* (P t ℚ.* ℚ.∣ y ∣) ≡ P (t +ₙ j) ℚ.* ℚ.∣ y ∣
  eq = trans (MulS.solve 3 (λ p q x → (p MulS.⊕ (q MulS.⊕ x)) , ((q MulS.⊕ p) MulS.⊕ x)) refl (P j) (P t) ℚ.∣ y ∣)
             (cong (ℚ._* ℚ.∣ y ∣) (sym (P-+ t j)))

Small-*Magʳ : ∀ {t j A y} → Mag t A → Small (t +ₙ j) y → Small j (y ℚ.* A)
Small-*Magʳ {A = A} {y} mA sy = subst (Small _) (QP.*-comm A y) (Small-*Mag mA sy)

------------------------------------------------------------------------
-- Kronecker versions

Div2-kron : ∀ {k B j} (z : Zip _×ₙ_ ds es fs) {P : Tensor ds} {G : Tensor es} →
  (∀ i → Dy k B (P i)) → (∀ i → Div2 (k +ₙ j) (G i)) → ∀ x → Div2 j (kron z P G x)
Div2-kron z dP dG x = Div2-*Dy (dP _) (dG _)

Div2-kronʳ : ∀ {k B j} (z : Zip _×ₙ_ ds es fs) {G : Tensor ds} {X : Tensor es} →
  (∀ i → Div2 (k +ₙ j) (G i)) → (∀ i → Dy k B (X i)) → ∀ x → Div2 j (kron z G X x)
Div2-kronʳ z dG dX x = Div2-*Dyʳ (dX _) (dG _)

Small-kron : ∀ {t j} (z : Zip _×ₙ_ ds es fs) {P : Tensor ds} {L : Tensor es} →
  (∀ i → Mag t (P i)) → (∀ i → Small (t +ₙ j) (L i)) → ∀ x → Small j (kron z P L x)
Small-kron z mP sL x = Small-*Mag (mP _) (sL _)

Small-kronʳ : ∀ {t j} (z : Zip _×ₙ_ ds es fs) {L : Tensor ds} {X : Tensor es} →
  (∀ i → Small (t +ₙ j) (L i)) → (∀ i → Mag t (X i)) → ∀ x → Small j (kron z L X x)
Small-kronʳ z sL mX x = Small-*Magʳ (mX _) (sL _)
