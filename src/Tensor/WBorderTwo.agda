{-# OPTIONS --safe --without-K #-}
-- The tensor W has border rank 2 (Bini–Capovani–Lotti–Romani 1979; Landsberg, Tensors: Geometry
-- and Applications, AMS 2012, §2.4 and §5.4).
--
--   W = e₁⊗e₀⊗e₀ + e₀⊗e₁⊗e₀ + e₀⊗e₀⊗e₁         (shape 2 × 2 × 2, exact rank 3).
--
-- Upper bound, an explicit curve.  In P ⊇ R (polynomials with coefficient extraction,
-- `Tensor.Coefficients.Laws`) put a₀ = 1, a₁ = X.  Then
--   (a⊗a⊗a) + (−e₀⊗e₀⊗e₀) = X·W + X²·(e₁e₁e₀ + e₁e₀e₁ + e₀e₁e₁) + X³·e₁e₁e₁ ,
-- so the coefficient of X¹ in a sum of two pure tensors is W.  This is `W-border : Approx W 1 2`,
-- proved entry by entry from the leading-coefficient calculus `Tensor.Coefficients.Leading`.
-- No limit and no division by ε is involved: the curve is X⁻¹·(…), read as coefficient extraction,
-- and it works over any commutative ring R, in particular over F₂.
--
-- Lower bound.  `Tensor.BorderFlattening.border-cut` applied to the 2 × 2 identity block of the
-- flattening 1 | 23 (rows i, columns (1,0) and (0,0)) shows that every border decomposition of W
-- has at least 2 terms (`W-border-lower`), hence also every exact one (`W-rank-lower`).
-- With the upper bound, the border rank of W is exactly 2 (`W-border-rank`).
--
-- Asymptotic consequence (`W-power`): rank (W^⊠k) ≤ 2^k (k+1)² for all k, by `Tensor.BorderPower`.
-- The lower bound for the asymptotic tier (rank (W^⊠k) ≥ 2^k) is not proved here.
open import Algebra.Bundles using (CommutativeRing)
import Tensor.Coefficients
open import Relation.Nullary using (¬_)
module Tensor.WBorderTwo {c ℓ} (R P : CommutativeRing c ℓ)
  (L : Tensor.Coefficients.Laws (CommutativeRing.commutativeSemiring R) (CommutativeRing.commutativeSemiring P))
  (nontrivial : ¬ CommutativeRing._≈_ R (CommutativeRing.1# R) (CommutativeRing.0# R)) where

open CommutativeRing R hiding (zero)
private
  module S = CommutativeRing P
  RS = CommutativeRing.commutativeSemiring R
  PS = CommutativeRing.commutativeSemiring P
open import Tensor.Finite RS using (Tensor)
open import Tensor.Index using (Shape; Index)
import Tensor.Decomposition PS as D
import Tensor.Decomposition RS as E
open import Tensor.Degeneration RS PS L using (Approx; approx; embed)
open Tensor.Coefficients.Laws L using (coeff; X; C; respect; nil; plus; constant; unit)
open Tensor.Coefficients.Leading RS PS L using (Lead; change; add; times; raise)
import Tensor.BorderFlattening R P L nontrivial as BF
import Tensor.BorderPower RS PS L as BP
open import Algebra.Properties.Ring ring using (-1*x≈-x)
open import Data.Nat.Base as N using (ℕ; _≤_; _≡ᵇ_; s≤s; z≤n)
open import Data.Fin.Base using (Fin; toℕ; zero; suc)
open import Data.Bool.Base using (if_then_else_)
open import Data.List.Base using ([]; _∷_)
open import Data.Product.Base using (_×_; _,_)
open import Data.Unit.Base using (tt)
open import Tensor.Legwise using (module Ops)
open Ops RS using (power)
open import Data.Nat.Base using (_^_) renaming (suc to nsuc)

shape : Shape
shape = 2 ∷ 2 ∷ 2 ∷ []

-- W(i,j,k) = 1 when exactly one index is 1.
W : Tensor shape
W (i , j , k , tt) = if toℕ i N.+ toℕ j N.+ toℕ k ≡ᵇ 1 then 1# else 0#

------------------------------------------------------------------------
-- The curve: (a⊗a⊗a) + (−e₀⊗e₀⊗e₀) with a₀ = 1, a₁ = X.

a : Fin 2 → S.Carrier
a zero = S.1#
a (suc zero) = X S.* S.1#

v w : Fin 2 → S.Carrier
v zero = C (- 1#)
v (suc zero) = S.0#
w zero = S.1#
w (suc zero) = S.0#

terms : Fin 2 → D.Pure shape
terms zero = a D.∷ (a D.∷ (a D.∷ D.[]))
terms (suc zero) = v D.∷ (w D.∷ (w D.∷ D.[]))

private
  lead-a : ∀ i → Lead (toℕ i) (a i) 1#
  lead-a zero = (λ i ()) , unit
  lead-a (suc zero) = raise (lead-a zero)

  -- The first term has leading degree = number of indices equal to 1.
  lead-term : ∀ i j k → Lead (toℕ i N.+ (toℕ j N.+ (toℕ k N.+ 0)))
    (a i S.* (a j S.* (a k S.* S.1#))) (1# * (1# * (1# * 1#)))
  lead-term i j k = times (lead-a i) (times (lead-a j) (times (lead-a k) (lead-a zero)))

  one : 1# * (1# * (1# * 1#)) ≈ 1#
  one = trans (*-identityˡ _) (trans (*-identityˡ _) (*-identityˡ _))

  lead-zero : ∀ {h p} → p S.≈ S.0# → Lead h p 0#
  lead-zero {h} e = (λ i _ → trans (respect e i) (nil i)) , trans (respect e h) (nil h)

  -- Add a second term that vanishes.
  finish : ∀ {p q a b} → Lead 1 p a → q S.≈ S.0# → a ≈ b → Lead 1 (p S.+ (q S.+ S.0#)) b
  finish lp e eq = change S.refl (trans (+-identityʳ _) eq)
    (add lp (lead-zero (S.trans (S.+-cong e S.refl) (S.+-identityˡ S.0#))))

  -- Degree ≥ 2 contributes nothing to the coefficient of X.
  high : ∀ {m p a} → Lead (N.suc (N.suc m)) p a → Lead 1 p 0#
  high (z , _) = (λ { N.zero _ → z 0 (s≤s z≤n) ; (N.suc i) (s≤s ()) }) , z 1 (s≤s (s≤s z≤n))

  -- Entry (0,0,0): 1 + (−1) = 0 coefficientwise.
  one-P : S.1# S.* (S.1# S.* (S.1# S.* S.1#)) S.≈ S.1#
  one-P = S.trans (S.*-identityˡ _) (S.trans (S.*-identityˡ _) (S.*-identityˡ _))

  one-P′ : S.1# S.* (S.1# S.* S.1#) S.≈ S.1#
  one-P′ = S.trans (S.*-identityˡ _) (S.*-identityˡ _)

  cancel : ∀ n → coeff (S.1# S.* (S.1# S.* (S.1# S.* S.1#)) S.+ ((C (- 1#) S.* (S.1# S.* (S.1# S.* S.1#))) S.+ S.0#)) n ≈ 0#
  cancel n = trans (plus _ _ n) (trans (+-cong (respect one-P n) (trans (plus _ _ n)
    (+-cong (trans (constant (- 1#) _ n) (*-cong refl (respect one-P′ n))) (nil n))))
    (trans (+-cong refl (+-identityʳ _))
      (trans (+-cong refl (-1*x≈-x _)) (-‿inverseʳ _))))

private
  zeroMid : ∀ y → C (- 1#) S.* (S.0# S.* y) S.≈ S.0#
  zeroMid y = S.trans (S.*-congˡ (S.zeroˡ y)) (S.zeroʳ _)

terms-sound : ∀ x → Lead 1 (D.eval terms x) (W x)
terms-sound (zero , zero , zero , tt) = (λ n _ → cancel n) , cancel 1
terms-sound (zero , zero , suc zero , tt) = finish (lead-term zero zero (suc zero))
  (S.trans (S.*-congˡ (S.trans (S.*-congˡ (S.zeroˡ _)) (S.zeroʳ _))) (S.zeroʳ _)) one
terms-sound (zero , suc zero , zero , tt) = finish (lead-term zero (suc zero) zero) (zeroMid _) one
terms-sound (zero , suc zero , suc zero , tt) = finish (high (lead-term zero (suc zero) (suc zero))) (zeroMid _) refl
terms-sound (suc zero , zero , zero , tt) = finish (lead-term (suc zero) zero zero) (S.zeroˡ _) one
terms-sound (suc zero , zero , suc zero , tt) = finish (high (lead-term (suc zero) zero (suc zero))) (S.zeroˡ _) refl
terms-sound (suc zero , suc zero , k , tt) = finish (high (lead-term (suc zero) (suc zero) k)) (S.zeroˡ _) refl

------------------------------------------------------------------------
-- Results

-- Border decomposition of W: two terms, order 1.
W-border : Approx W 1 2
W-border = approx terms terms-sound

private
  u : Fin 2 → Index (2 ∷ [])
  u k = k , tt
  vv : Fin 2 → Index (2 ∷ 2 ∷ [])
  vv zero = suc zero , zero , tt
  vv (suc zero) = zero , zero , tt

-- Lower bound: an identity block of size 2 across the cut 1 | 23.
W-border-lower : ∀ {h r} → Approx W h r → 2 ≤ r
W-border-lower ap = BF.border-cut {ds = 2 ∷ []} {es = 2 ∷ 2 ∷ []} ap u vv λ
  { zero zero → refl ; zero (suc zero) → refl ; (suc zero) zero → refl ; (suc zero) (suc zero) → refl }

W-rank-lower : ∀ {r} → E.Exact W r → 2 ≤ r
W-rank-lower e = W-border-lower (embed e)

-- Border rank of W is 2.
W-border-rank : Approx W 1 2 × (∀ {h r} → Approx W h r → 2 ≤ r)
W-border-rank = W-border , W-border-lower

-- rank (W^⊠k) ≤ 2^k (k+1)², the exponential rate is at most 2.
W-power : ∀ k → BP.RankAtMost (power W k) ((2 ^ k) N.* (nsuc (k N.* 1) ^ 2))
W-power = BP.power-bound W-border
