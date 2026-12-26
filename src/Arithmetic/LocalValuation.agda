{-# OPTIONS --safe --without-K #-}
-- The p-adic valuation on ℤ_(p).
--
-- Every non-zero x ∈ ℤ_(p) is p^k · u with u a unit of ℤ_(p) (`decompose-local`): write x = m/n with p ∤ n,
-- take m = p^k · u₀ from `Arithmetic.IntegerValuation`, and u = u₀/n.  The generic laws of
-- `Arithmetic.UniformizerOrder` apply to R = ℤ_(p), π = p, because p ≠ 0, p is not a unit (a
-- fraction m/n with p·(m/n) = 1 would give p ∣ n), and ℚ has no zero divisors.  Hence the
-- exponent k = v_p(x) is unique (`order-unique`) and
--     v_p(xy) = v_p(x) + v_p(y)                                     (`order-*`),
--     v_p(x) ≥ b and v_p(y) ≥ b  ⇒  v_p(x + y) ≥ b                  (`order-+-min`).
-- `classify` splits a weight at a bound b: v_p(w) ≤ b (`OrderLe b w`), or w ∈ p^(b+1)·ℤ_(p)
-- (including w = 0), the dichotomy used in `Tensor.LocalSubrankConverse`.
-- Scope: ℤ_(p) only.  The valuation of a fraction is v_p(m) − v_p(n), which is not formalized here.
open import Data.Nat.Base using (ℕ; suc)
open import Data.Nat.Primality using (Prime)
module Arithmetic.LocalValuation (q : ℕ) (pp : Prime (suc (suc q))) where

open import Data.Nat.Base as ℕ using (zero; suc; _≤_; _^_)
open import Data.Nat.Divisibility using (_∣_; divides; ∣-trans; n∣m*n; m∣m*n)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Product.Base using (Σ-syntax; _×_; _,_)
open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_])
import Data.Integer.Properties as ℤP
import Data.Integer.Divisibility.Signed as ℤD
open import Data.Rational.Base as ℚ using (ℚ)
open import Data.Rational.Properties as ℚP using (+-*-commutativeRing)
open import Relation.Nullary using (¬_; yes; no; Dec)
open import Relation.Binary.PropositionalEquality as ≡ using (_≡_; refl; sym; trans; cong; cong₂)
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Algebra.Bundles using (CommutativeRing)
open import Arithmetic.RationalInclusion
open import Arithmetic.LocalInteger
import Algebra.SubcommutativeRing +-*-commutativeRing as Sub
import Arithmetic.IntegerValuation q pp as IV
import Tensor.LocalSubrank as LS
import Data.Nat.Properties as ℕP

open Sub using (_,ₛ_)

private
  p = suc (suc q)
  R = ℤ₍ₚ₎ p pp
  module R = CommutativeRing R
  π = fromℤ p pp (+ p)
  val : R.Carrier → ℚ
  val = Sub.val {S = local-subring p pp}

  ι-inj : ∀ {a b} → ι a ≡ ι b → a ≡ b
  ι-inj = cong (λ x → ℚ.↥ x)

  ι≢0 : ∀ {a} → ¬ a ≡ + 0 → ¬ ι a ≡ ℚ.0ℚ
  ι≢0 a≢0 e = a≢0 (ι-inj e)

  π≉0′ : ¬ val π ≡ ℚ.0ℚ
  π≉0′ = ι≢0 (λ ())

  nonunit′ : ∀ x → R._≈_ (π R.* x) R.1# → ⊥
  nonunit′ (xv ,ₛ (m , n , c , ex)) e = c (ℤD.∣⇒∣ᵤ (ℤD.divides m
    (trans (ι-inj nm) (ℤP.*-comm (+ p) m))))
    where
    nm : ι (+ n) ≡ ι (+ p ℤ.* m)
    nm = trans (sym (ℚP.*-identityˡ (ι (+ n))))
        (trans (cong (ℚ._* ι (+ n)) (sym e))
          (trans (ℚP.*-assoc (ι (+ p)) xv (ι (+ n)))
            (trans (cong (ι (+ p) ℚ.*_) ex) (sym (ι-* (+ p) m)))))

  domain′ : ∀ x y → R._≈_ (x R.* y) R.0# → R._≈_ x R.0# ⊎ R._≈_ y R.0#
  domain′ x y e = ℚP.p*q≡0⇒p≡0∨q≡0 e

open import Arithmetic.UniformizerOrder R π π≉0′ nonunit′ domain′ public
open import Tensor.PowerWeightedDiagonal R π using (pow; OrderLe)

private
  val-pow : ∀ k → val (pow k) ≡ ι (+ (p ^ k))
  val-pow zero = refl
  val-pow (suc k) = trans (cong (ι (+ p) ℚ.*_) (val-pow k))
    (sym (trans (cong ι (ℤP.pos-* p (p ^ k))) (ι-* (+ p) (+ (p ^ k)))))

  rearr : ∀ a b c d → (a ℚ.* b) ℚ.* (c ℚ.* d) ≡ (c ℚ.* a) ℚ.* (b ℚ.* d)
  rearr = solve-∀

  -- x = m/(k+1) with m = p^e · u, p ∤ u, p ∤ k+1.
  decompose-frac : ∀ xv m k (c : ¬ p ∣ suc k) (ex : xv ℚ.* ι (+ suc k) ≡ ι m) (mem : Local p pp xv)
    → ¬ xv ≡ ℚ.0ℚ → Σ[ e ∈ ℕ ] Order e (xv ,ₛ mem)
  decompose-frac xv m k c ex mem nz with IV.decompose m m≢0
    where
    m≢0 : ¬ m ≡ + 0
    m≢0 m0 with ℚP.p*q≡0⇒p≡0∨q≡0 {xv} {ι (+ suc k)} (trans ex (cong ι m0))
    ... | inj₁ x0 = nz x0
    ... | inj₂ n0 = ι≢0 (λ ()) n0
  ... | IV.decomposition e u eq cop with LS.unitℤ p pp u (λ d → cop (ℤD.∣ᵤ⇒∣ {+ p} {u} d)) | unit p pp k c
  ... | ui , uiu | ninv , ninvn = e , fromℤ p pp u R.* ninv , ui R.* fromℤ p pp (+ suc k)
    , trans (rearr (ι u) (val ninv) (val ui) (ι (+ suc k)))
        (trans (cong₂ ℚ._*_ uiu ninvn) (ℚP.*-identityˡ ℚ.1ℚ))
    , trans (sym (ℚP.*-identityʳ xv))
        (trans (cong (xv ℚ.*_) (sym (trans (ℚP.*-comm (ι (+ suc k)) (val ninv)) ninvn)))
          (trans (sym (ℚP.*-assoc xv (ι (+ suc k)) (val ninv)))
            (trans (cong (ℚ._* val ninv) ex)
              (trans (cong (λ t → ι t ℚ.* val ninv) eq)
                (trans (cong (ℚ._* val ninv) (ι-* (+ (p ^ e)) u))
                  (trans (ℚP.*-assoc (ι (+ (p ^ e))) (ι u) (val ninv))
                    (cong (ℚ._* (ι u ℚ.* val ninv)) (sym (val-pow e)))))))))

decompose-local : ∀ x → ¬ R._≈_ x R.0# → Σ[ e ∈ ℕ ] Order e x
decompose-local (xv ,ₛ (m , zero , c , ex)) nz = ⊥-elim (c (divides 0 refl))
decompose-local (xv ,ₛ mem@(m , suc k , c , ex)) nz = decompose-frac xv m k c ex mem nz

-- v_p(w) ≤ b, or w ∈ p^(b+1)·ℤ_(p).
classify : ∀ b x → OrderLe b x ⊎ Σ[ z ∈ R.Carrier ] R._≈_ x (pow (suc b) R.* z)
classify b x with val x ℚP.≟ ℚ.0ℚ
... | yes x0 = inj₂ (R.0# , trans x0 (sym (R.zeroʳ (pow (suc b)))))
... | no nz with decompose-local x nz
...   | k , ord@(u , u′ , uu′ , ex) with k ℕP.≤? b
...     | yes k≤b = inj₁ (k , u , u′ , k≤b , uu′ , ex)
...     | no k≰b = inj₂ (order-divides {suc b} {k} {x} ord (ℕP.≰⇒> k≰b))

-- The data of the uniformizer p in ℤ₍ₚ₎, for clients that apply the generic theory.
uniformizer = π
uniformizer≉0 = π≉0′
uniformizer-nonunit = nonunit′
uniformizer-domain = domain′

zero? : ∀ x → Dec (R._≈_ x R.0#)
zero? x = val x ℚP.≟ ℚ.0ℚ
