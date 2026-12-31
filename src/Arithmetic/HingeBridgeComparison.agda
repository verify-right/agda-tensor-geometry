{-# OPTIONS --safe --without-K #-}
-- Integer profiles as rational lists.
--
-- For λ : ℕ → ℤ let xs = ι λ₀ , … , ι λ_{r−1} (`casts`). Then
--   `prefix-cast`   P k xs = ι (Σ_{i<min(k,r)} λᵢ),
--   `hinge-cast`    hingeSum (ι h) xs = ι (Σ_{i<r} (λᵢ − h)₊),
-- with P and hingeSum of `Arithmetic.KaramataMajorization`
-- (agda-convex-geometry) and the integer hinge sum of
-- `Arithmetic.HingeComparison`. A nonincreasing λ gives a decreasing list,
-- and prefix domination up to r gives `Dominated` (`casts-dominated`), so the
-- rational majorization theorems apply to integer profiles.
-- `hinge-dominates-ℤ` is the statement of
-- `hinge-dominates` in `Arithmetic.HingeFunctional`, obtained here from
-- `KaramataMajorization.hinge-dominates`.
module Arithmetic.HingeBridgeComparison where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _⊓_)
import Data.Nat.Properties as NP
open import Data.Integer.Base as ℤ using (ℤ; +_)
import Data.Integer.Properties as ZP
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ)
import Data.Rational.Properties as Q
open import Data.List.Base using (List; []; _∷_; applyUpTo)
open import Data.List.Properties using (length-applyUpTo)
open import Data.List.Relation.Unary.All.Properties using (applyUpTo⁺₂)
open import Data.Product.Base using (_,_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Unit.Base using (tt)
open import Function.Base using (_∘_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst₂)
open import Finite.SumZ using (sumZ; sumZ-head)
open import Arithmetic.RationalInclusion using (ι; ι-+)
open import Arithmetic.HingeBridgeCast using (ι-mono; ι-reflect; ι-sub)
open import Arithmetic.HingeComparison using (pos; pos-id; pos-zero; hinge)
import Arithmetic.HingeRepresentationRational as R
open import Arithmetic.KaramataMajorization using (P; sumBy; hingeSum; Decreasing; Dominated; hinge-dominates)

casts : (ℕ → ℤ) → ℕ → List ℚ
casts f r = applyUpTo (ι ∘ f) r

sum-cast : ∀ f r → sumBy (λ x → x) (casts f r) ≡ ι (sumZ r f)
sum-cast f zero = refl
sum-cast f (suc r) = trans (cong (ι (f 0) ℚ.+_) (sum-cast (f ∘ suc) r))
  (trans (sym (ι-+ (f 0) _)) (cong ι (sym (sumZ-head r f))))

-- Summing g over the casts, when g computes h on them.
sumBy-cast : ∀ (g : ℚ → ℚ) (f h : ℕ → ℤ) → (∀ i → g (ι (f i)) ≡ ι (h i)) →
  ∀ r → sumBy g (casts f r) ≡ ι (sumZ r h)
sumBy-cast g f h e zero = refl
sumBy-cast g f h e (suc r) = trans (cong₂ ℚ._+_ (e 0) (sumBy-cast g (f ∘ suc) (h ∘ suc) (e ∘ suc) r))
  (trans (sym (ι-+ (h 0) _)) (cong ι (sym (sumZ-head r h))))

prefix-cast : ∀ f k r → P k (casts f r) ≡ ι (sumZ (k ⊓ r) f)
prefix-cast f zero r = refl
prefix-cast f (suc k) zero = refl
prefix-cast f (suc k) (suc r) = trans (cong (ι (f 0) ℚ.+_) (prefix-cast (f ∘ suc) k r))
  (trans (sym (ι-+ (f 0) _)) (cong ι (sym (sumZ-head (k ⊓ r) f))))

pos-cast : ∀ z → ι (pos z) ≡ R.pos (ι z)
pos-cast z with ZP.≤-total z (+ 0)
... | inj₁ le = trans (cong ι (pos-zero le)) (sym (Q.p≤q⇒p⊔q≡q (ι-mono le)))
... | inj₂ ge = trans (cong ι (pos-id ge)) (sym (Q.p≥q⇒p⊔q≡p (ι-mono ge)))

hinge-cast : ∀ lam h (dec : ∀ {i j} → i ℕ.≤ j → lam j ℤ.≤ lam i) r →
  hingeSum (ι h) (casts lam r) ≡ ι (hinge lam h dec r)
hinge-cast lam h dec = sumBy-cast (λ x → R.pos (x ℚ.- ι h)) lam (λ i → pos (lam i ℤ.- h))
  (λ i → sym (trans (pos-cast (lam i ℤ.- h)) (cong R.pos (ι-sub (lam i) h))))

casts-decreasing : ∀ f → (∀ {i j} → i ℕ.≤ j → f j ℤ.≤ f i) → ∀ r → Decreasing (casts f r)
casts-decreasing f dec zero = tt
casts-decreasing f dec (suc r) =
  applyUpTo⁺₂ (ι ∘ f ∘ suc) r (λ i → ι-mono (dec ℕ.z≤n)) ,
  casts-decreasing (f ∘ suc) (dec ∘ ℕ.s≤s) r

casts-dominated : ∀ mu lam r → (∀ k → k ℕ.≤ r → sumZ k mu ℤ.≤ sumZ k lam) → Dominated (casts mu r) (casts lam r)
casts-dominated mu lam r dom =
  trans (length-applyUpTo (ι ∘ mu) r) (sym (length-applyUpTo (ι ∘ lam) r)) ,
  λ k → subst₂ ℚ._≤_ (sym (prefix-cast mu k r)) (sym (prefix-cast lam k r)) (ι-mono (dom (k ⊓ r) (NP.m⊓n≤n k r)))

hinge-dominates-ℤ : ∀ lam mu (declam : ∀ {i j} → i ℕ.≤ j → lam j ℤ.≤ lam i) (decmu : ∀ {i j} → i ℕ.≤ j → mu j ℤ.≤ mu i) r →
  (∀ k → k ℕ.≤ r → sumZ k mu ℤ.≤ sumZ k lam) → ∀ h → hinge mu h decmu r ℤ.≤ hinge lam h declam r
hinge-dominates-ℤ lam mu declam decmu r dom h =
  ι-reflect (subst₂ ℚ._≤_ (hinge-cast mu h decmu r) (hinge-cast lam h declam r)
    (hinge-dominates (casts mu r) (casts lam r) (casts-decreasing mu decmu r) (casts-dominated mu lam r dom) (ι h)))
