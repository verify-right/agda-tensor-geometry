{-# OPTIONS --safe --without-K #-}
-- Minors of a matrix whose rows are scaled unit rows, over a ring with a uniformizer π.
--
-- A `Monomial M Rk` presents M : m × n as follows. There are Rk rows ι a (a : Fin Rk); every other row is zero;
-- row ι a is sₐ·Cₐ with sₐ ≠ 0, and Cₐ has entry 1 at column κ a and 0 at the columns κ b, b ≠ a.
-- Examples: a Smith form (ι = κ = inclusion of the pivots), a direct sum or a Kronecker product of such forms.
-- Write wₐ = v(sₐ) for the π-adic valuation. For g : Fin j → Fin Rk injective:
--   * `leading`: the minor of rows ι∘g and columns κ∘g is ∏ s∘g, of valuation Σᵤ w(g u) (`leading-valuation`);
--   * `divisible`: if d ≤ Σᵤ w(g u) for every injective g, then π^d divides every j-minor of M.
-- The proof of `divisible` is the argument of `Algebra.StackedMinorBound.scaled-minor-divides`, without ordering the
-- rows: a minor with a repeated row or a zero row vanishes (`all-selections`, `zero-row`); otherwise its rows are
-- ι∘g, the scalars sₐ factor out of the rows (`Matrix.Determinant.det-row-scale`) and `pow-∏` applies.
-- Nothing here sorts the weights, see `Algebra.SpecializationProfile.Monomial` for the profile of M.
-- Reference: F. R. Gantmacher, The Theory of Matrices, Vol. 1, Ch. VI §3 (determinantal divisors).
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.UniformizerValuation using (Uniformizer)
module Algebra.MonomialMinors {c ℓ} (R : CommutativeRing c ℓ) (U : Uniformizer R) where

open CommutativeRing R hiding (zero)
open import Level using (_⊔_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_)
import Data.Nat.Properties as ℕP
open import Data.Fin.Base as Fin using (Fin; toℕ)
import Data.Fin.Properties as FP
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂; ∃)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬_; yes; no)
import Relation.Binary.PropositionalEquality as P
open P using (_≡_; _≢_)
open import Relation.Binary.Reasoning.Setoid setoid
open import Matrix.Base semiring using (Matrix; I)
open import Matrix.Determinant R using (det; det-cong; det-row-scale; det-identity; ∏)
open import Algebra.UniformizerValuation R using (Dvd; πpow; valuation; valuation-mul; valuation-dvd; ≤⇒divides; divides⇒≤; *-nz)
open import Algebra.StackedMinorBound R using (all-selections; pow-∏; pow-≤; Dvd-trans)
open import Algebra.SmithDivisors R using (Divides)
open import Fin.InjectiveSum using (initial-sum-≤) renaming (Σ to Σℕ; Σ-cong to Σℕ-cong)

private
  pw = πpow U

------------------------------------------------------------------------
-- The unit matrix and products of nonzero scalars.

I-self : ∀ {n} (a : Fin n) → I a a ≡ 1#
I-self Fin.zero = P.refl
I-self (Fin.suc a) = I-self a

I-other : ∀ {n} {a b : Fin n} → a ≢ b → I a b ≡ 0#
I-other {a = Fin.zero} {Fin.zero} ne = ⊥-elim (ne P.refl)
I-other {a = Fin.zero} {Fin.suc b} ne = P.refl
I-other {a = Fin.suc a} {Fin.zero} ne = P.refl
I-other {a = Fin.suc a} {Fin.suc b} ne = I-other (λ eq → ne (P.cong Fin.suc eq))

-- Injective reindexing preserves the unit matrix.
I-inj : ∀ {j n} (g : Fin j → Fin n) → (∀ u v → g u ≡ g v → u ≡ v) → ∀ u v → I (g u) (g v) ≈ I u v
I-inj g inj u v with u FP.≟ v
... | yes P.refl = reflexive (P.trans (I-self (g u)) (P.sym (I-self u)))
... | no ne = reflexive (P.trans (I-other (λ eq → ne (inj u v eq))) (P.sym (I-other ne)))

val-irrel : ∀ x (p q : ¬ (x ≈ 0#)) → valuation U x p ≡ valuation U x q
val-irrel x p q = ℕP.≤-antisym (valuation-dvd U x x p q (1# , sym (*-identityʳ x))) (valuation-dvd U x x q p (1# , sym (*-identityʳ x)))

∏-nz : ∀ {n} (x : Fin n → Carrier) → (∀ u → ¬ (x u ≈ 0#)) → ¬ (∏ x ≈ 0#)
∏-nz {zero} x nz e = nonunit-zero e
  where
  nonunit-zero : ¬ (1# ≈ 0#)
  nonunit-zero e1 = Uniformizer.π≢0 U (trans (sym (*-identityʳ _)) (trans (*-congˡ e1) (zeroʳ _)))
∏-nz {suc n} x nz = *-nz U (nz Fin.zero) (∏-nz (λ i → x (Fin.suc i)) (λ i → nz (Fin.suc i)))

-- v(∏ x) = Σ v(x u).
∏-valuation : ∀ {n} (x : Fin n → Carrier) (nz : ∀ u → ¬ (x u ≈ 0#)) (p : ¬ (∏ x ≈ 0#)) →
  valuation U (∏ x) p ≡ Σℕ n (λ u → valuation U (x u) (nz u))
∏-valuation {zero} x nz p = P.trans (val-irrel 1# p (∏-nz x nz)) (valuation-one′ (∏-nz x nz))
  where
  open import Algebra.UniformizerValuation R using (valuation-one)
  valuation-one′ = valuation-one U
∏-valuation {suc n} x nz p =
  P.trans (val-irrel _ p (*-nz U (nz Fin.zero) (∏-nz _ (λ i → nz (Fin.suc i)))))
    (P.trans (valuation-mul U (x Fin.zero) (∏ (λ i → x (Fin.suc i))) (nz Fin.zero) (∏-nz _ (λ i → nz (Fin.suc i))))
      (P.cong (valuation U (x Fin.zero) (nz Fin.zero) ℕ.+_) (∏-valuation (λ i → x (Fin.suc i)) (λ i → nz (Fin.suc i)) _)))

-- ∏ x vanishes when some factor does.
∏-zero : ∀ {n} (x : Fin n → Carrier) (u : Fin n) → x u ≈ 0# → ∏ x ≈ 0#
∏-zero x Fin.zero e = trans (*-congʳ e) (zeroˡ _)
∏-zero x (Fin.suc u) e = trans (*-congˡ (∏-zero (λ i → x (Fin.suc i)) u e)) (zeroʳ _)

-- A matrix with a zero row has determinant 0.
zero-row : ∀ {n} (N : Matrix n n) (u : Fin n) → (∀ v → N u v ≈ 0#) → det N ≈ 0#
zero-row {n} N u z = trans (det-cong {M = N} {N = λ i j → x i * N i j} entry)
  (trans (det-row-scale x N) (trans (*-congʳ {det N} (∏-zero x u (x-u))) (zeroˡ _)))
  where
  x : Fin n → Carrier
  x i with i FP.≟ u
  ... | yes _ = 0#
  ... | no _ = 1#
  x-u : x u ≈ 0#
  x-u with u FP.≟ u
  ... | yes _ = refl
  ... | no ne = ⊥-elim (ne P.refl)
  entry : ∀ i j → N i j ≈ x i * N i j
  entry i j with i FP.≟ u
  ... | yes P.refl = trans (z j) (sym (zeroˡ _))
  ... | no _ = sym (*-identityˡ _)

------------------------------------------------------------------------
-- Matrices presented by scaled unit rows.

record Monomial {m n} (M : Matrix m n) (Rk : ℕ) : Set (c ⊔ ℓ) where
  field
    ι : Fin Rk → Fin m
    κ : Fin Rk → Fin n
    s : Fin Rk → Carrier
    s-nz : ∀ a → ¬ (s a ≈ 0#)
    C : Matrix Rk n
    row : ∀ a v → M (ι a) v ≈ s a * C a v
    diag : ∀ a b → C a (κ b) ≈ I a b
    outside : ∀ r → (∀ a → ι a ≢ r) → ∀ v → M r v ≈ 0#

module _ {m n Rk} {M : Matrix m n} (Mo : Monomial M Rk) where
  open Monomial Mo

  -- The valuations of the scalars.
  w : Fin Rk → ℕ
  w a = valuation U (s a) (s-nz a)

  -- The minor with rows ι∘g and columns κ∘g equals ∏ s∘g.
  leading : ∀ {j} (g : Fin j → Fin Rk) → (∀ u v → g u ≡ g v → u ≡ v) →
    det (λ u v → M (ι (g u)) (κ (g v))) ≈ ∏ (λ u → s (g u))
  leading {j} g inj = trans (det-cong {M = λ u v → M (ι (g u)) (κ (g v))} {N = λ u v → s (g u) * I u v} entry)
    (trans (det-row-scale (λ u → s (g u)) I) (trans (*-congˡ (det-identity j)) (*-identityʳ _)))
    where
    entry : ∀ u v → M (ι (g u)) (κ (g v)) ≈ s (g u) * I u v
    entry u v = trans (row (g u) (κ (g v))) (*-congˡ (trans (diag (g u) (g v)) (I-inj g inj u v)))

  leading-nonzero : ∀ {j} (g : Fin j → Fin Rk) (inj : ∀ u v → g u ≡ g v → u ≡ v) →
    ¬ (det (λ u v → M (ι (g u)) (κ (g v))) ≈ 0#)
  leading-nonzero g inj e = ∏-nz (λ u → s (g u)) (λ u → s-nz (g u)) (trans (sym (leading g inj)) e)

  -- A power π^d dividing the leading minor has d ≤ Σ w(g u).
  leading-valuation : ∀ {j} (g : Fin j → Fin Rk) (inj : ∀ u v → g u ≡ g v → u ≡ v) d →
    Dvd (pw d) (det (λ u v → M (ι (g u)) (κ (g v)))) → d ≤ Σℕ j (λ u → w (g u))
  leading-valuation {j} g inj d (x , eq) = P.subst (d ≤_) (∏-valuation (λ u → s (g u)) (λ u → s-nz (g u)) nz)
    (divides⇒≤ U (∏ (λ u → s (g u))) nz d (x , trans (sym (leading g inj)) eq))
    where nz = ∏-nz (λ u → s (g u)) (λ u → s-nz (g u))

  -- If d ≤ Σ w(g u) for every injective g, then π^d divides every j-minor.
  divisible : ∀ j d → (∀ (g : Fin j → Fin Rk) → (∀ u v → g u ≡ g v → u ≡ v) → d ≤ Σℕ j (λ u → w (g u))) →
    Divides M j (pw d)
  divisible j d low f k = all-selections (λ r v → M r (k v)) {pw d} inj-case f (λ v → v)
    where
    inj-case : ∀ f (kk : Fin j → Fin j) → (∀ u v → f u ≡ f v → u ≡ v) →
      Dvd (pw d) (det (λ u v → M (f u) (k (kk v))))
    inj-case f kk finj with FP.all? (λ u → FP.any? (λ a → ι a FP.≟ f u))
    ... | yes allin = Dvd-trans U (pow-≤ U (low g ginj)) (mul-det (pow-∏ U j (λ u → w (g u)) (λ u → s (g u)) (λ u → ≤⇒divides U (s (g u)) (s-nz (g u)) (w (g u)) ℕP.≤-refl)))
      where
      g : Fin j → Fin Rk
      g u = proj₁ (allin u)
      eq : ∀ u → ι (g u) ≡ f u
      eq u = proj₂ (allin u)
      ginj : ∀ u v → g u ≡ g v → u ≡ v
      ginj u v e = finj u v (P.trans (P.sym (eq u)) (P.trans (P.cong ι e) (eq v)))
      Cm : Matrix j j
      Cm u v = C (g u) (k (kk v))
      entry : ∀ u v → M (f u) (k (kk v)) ≈ s (g u) * Cm u v
      entry u v = trans (reflexive (P.cong (λ r → M r (k (kk v))) (P.sym (eq u)))) (row (g u) (k (kk v)))
      mul-det : Dvd (pw (Σℕ j (λ u → w (g u)))) (∏ (λ u → s (g u))) → Dvd (pw (Σℕ j (λ u → w (g u)))) (det (λ u v → M (f u) (k (kk v))))
      mul-det (p , e) = p * det Cm , trans (det-cong {M = λ u v → M (f u) (k (kk v))} {N = λ u v → s (g u) * Cm u v} entry)
        (trans (det-row-scale (λ u → s (g u)) Cm) (trans (*-congʳ e) (*-assoc _ _ _)))
    ... | no ¬all with FP.¬∀⟶∃¬ j _ (λ u → FP.any? (λ a → ι a FP.≟ f u)) ¬all
    ...   | u , ¬in = 0# , trans (zero-row (λ i v → M (f i) (k (kk v))) u
        (λ v → outside (f u) (λ a eq → ¬in (a , eq)) (k (kk v)))) (sym (zeroʳ _))
