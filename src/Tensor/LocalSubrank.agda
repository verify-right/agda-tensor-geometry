{-# OPTIONS --safe --without-K #-}
-- Local subrank, easy direction, over ℤ_(p).
--
-- Let p be prime, A : r × d and B : s × d matrices over ℤ_(p) whose d columns have left
-- inverses (a common independent set of size d, e.g. integral inverses from
-- `Algebra.ForestIncidence` pushed along `fromℤ`), and let w_e = p^{k_e} · u_e be integer
-- weights with k_e ≤ b and p ∤ u_e (that is, v_p(w_e) ≤ b).  Then
--     T_w  ≥  p^b · Δ_d      over ℤ_(p)            (`local-subrank-easy`).
-- The proof is `Tensor.PowerWeightedDiagonal` with R = ℤ_(p), π = p: an integer prime to p
-- is a unit of ℤ_(p) (`unitℤ`), and the cofactor of w_e is p^{b−k_e}·u_e⁻¹.  Over ℤ the
-- cofactor need not exist (w_e ∤ p^b in general); ℤ_(p) is the smallest standard ring where it does.
-- `local-subrank-easy` is `Tensor.PowerWeightedDiagonal.restricts-power-diagonal` at R = ℤ_(p), π = p,
-- left without a type signature: writing the signature makes Agda normalise the ring of ℚ (heap exhaustion).
-- The converse (largest d with T_w ≥ p^b Δ_d is the size of a largest such common independent
-- set) is not proved here; see `Arithmetic.LocalCauchyBinet` for the ring identities available.
-- Source: Chen–Yuan arXiv:2611.28474v2, the local subrank theorem (Thm 6.2 in the report's numbering), `⇐` direction.
module Tensor.LocalSubrank where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; _^_)
open import Data.Nat.Divisibility using (_∣_; divides)
open import Data.Nat.Primality using (Prime)
open import Data.Fin.Base using (Fin)
open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_])
import Data.Integer.Properties as ℤP
open import Data.Rational.Base as ℚ using (ℚ)
open import Data.Rational.Properties as ℚP using (+-*-commutativeRing)
open import Data.Product.Base using (Σ-syntax; _×_; _,_)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality as ≡ using (_≡_; refl; sym; trans; cong; cong₂)
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Arithmetic.RationalInclusion
open import Arithmetic.LocalInteger
import Algebra.SubcommutativeRing +-*-commutativeRing as Sub
open import Algebra.Bundles using (CommutativeRing)

module _ (p : ℕ) (pp : Prime p) where

  private
    R = ℤ₍ₚ₎ p pp
    module R = CommutativeRing R
    π = fromℤ p pp (+ p)
    open import Tensor.PowerWeightedDiagonal R π as PW using (pow; OrderLe)
    val : R.Carrier → ℚ
    val = Sub.val {S = local-subring p pp}

    val-pow : ∀ k → val (pow k) ≡ ι (+ (p ^ k))
    val-pow zero = refl
    val-pow (suc k) = trans (cong (ι (+ p) ℚ.*_) (val-pow k))
      (sym (trans (cong ι (ℤP.pos-* p (p ^ k))) (ι-* (+ p) (+ (p ^ k)))))

    neg-neg : ∀ x y → (ℚ.- x) ℚ.* (ℚ.- y) ≡ x ℚ.* y
    neg-neg = solve-∀

  -- Integers prime to p are units of ℤ_(p).
  unitℤ : ∀ z → ¬ p ∣ ℤ.∣ z ∣ → Σ[ x ∈ R.Carrier ] (x R.* fromℤ p pp z) R.≈ R.1#
  unitℤ (+ zero) c = ⊥-elim (c (divides 0 refl))
    where open import Data.Empty using (⊥-elim)
  unitℤ (+ suc k) c with unit p pp k c
  ... | x , e = x , e
  unitℤ -[1+ k ] c with unit p pp k c
  ... | x , e = Sub.-ₛ_ (local-subring p pp) x ,
      trans (cong ((ℚ.- val x) ℚ.*_) (ι-neg (+ suc k)))
        (trans (neg-neg (val x) (ι (+ suc k))) e)

  private
    open import Tensor.Finite (CommutativeRing.commutativeSemiring R) using (Matrix; sum; I)
    open import Tensor.Restriction (CommutativeRing.commutativeSemiring R) using (Restricts)
    import Tensor.WeightedDiagonal R as WD

  -- v_p(w) ≤ b for w = p^k · u, k ≤ b, p ∤ u: the weight has order ≤ b in ℤ_(p).
  integer-order : ∀ {b} k u → k ≤ b → ¬ p ∣ ℤ.∣ u ∣ →
    OrderLe b (fromℤ p pp ((+ (p ^ k)) ℤ.* u))
  integer-order k u k≤b c with unitℤ u c
  ... | x , xu = k , fromℤ p pp u , x , k≤b
    , trans (ℚP.*-comm (ι u) (val x)) xu
    , trans (ι-* (+ (p ^ k)) u) (cong (ℚ._* ι u) (sym (val-pow k)))

  -- Easy direction of the local subrank theorem over ℤ_(p): if A, B have left inverses and
  -- every weight has order ≤ b, in particular w_e = p^{k_e} u_e with k_e ≤ b and p ∤ u_e
  -- (`integer-order`), then T_w ≥ p^b Δ.
  local-subrank-easy = PW.restricts-power-diagonal
