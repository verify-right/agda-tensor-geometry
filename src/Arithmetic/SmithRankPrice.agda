{-# OPTIONS --safe --without-K #-}
-- The rational two-site normalized price of an integer matrix is its number of
-- Smith pivots.
--
-- Fix an integer matrix A and a Smith result s for it
-- (`Integer.Smith.Result`): a matrix D in Smith form together with invertible
-- integer U, V satisfying U·A·V = D. The rank used here is
--
--   r = Arithmetic.Saturation.pivots (Integer.Smith.Result.normal s),
--
-- the number of `pivot` constructors in the Smith derivation; `zeros`,
-- `no-rows` and `no-cols` contribute none. This is the rank of
-- `Arithmetic.SmithMinor.Certificate.r`, hence the one used by
-- `Arithmetic.RankLossThreshold`. No entry of the matrix is inspected.
--
-- Over ℚ, along ι : ℤ → ℚ, z ↦ z/1, the factorization becomes an equivalence
-- ι A ∼ ι D (`Arithmetic.SmithChangeOfScalars.smith-over-ℚ`). The image ι D is
-- the rectangular diagonal whose a-th entry is ι (+ suc dₐ) for the a-th pivot
-- dₐ (`shape`), so each diagonal entry has the reciprocal 1/(dₐ+1) in ℚ.
-- Row scaling by those reciprocals turns it into the r × r identity block
-- (`Arithmetic.SmithRationalBlock.Scaling.corner`). Composing the two
-- invertible sandwiches gives
--
--   to-block : Equivalent (ι A) (block r≤m r≤n),
--
-- and `Arithmetic.TwoSiteNormalPrice.Transport.normal-price` reads off
--
--   price (asTensor (ι A)) ≈ r × 1#
--
-- for any normalized price of arity 2 with an antisymmetric comparison. Those
-- two remain hypotheses, as in `Transport`. For r = 0 both sides are the zero
-- matrix and the price is 0 × 1#.
--
-- The Smith divisibility chain is not used: over a field each nonzero invariant
-- factor is a unit, and only the inverses of the individual pivots are needed.
-- No width is cancelled, so this is one half of Eto, Proposition 5.5
-- (https://hexagonmath.org/pdf/2612.04265v1#page=22), not the whole of it.
module Arithmetic.SmithRankPrice where

open import Algebra.Bundles using (CommutativeRing; CommutativeSemiring)
open import Data.Nat.Base as N using (ℕ; _≤_; z≤n; s≤s)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Integer.Base using (ℤ; +_)
import Data.Integer.Properties as Z
open import Data.Rational.Base
  using (ℚ; 0ℚ; 1ℚ; _*_; _+_; 1/_; NonZero; ≢-nonZero)
import Data.Rational.Properties as Q
open import Relation.Binary.PropositionalEquality as P using (_≡_; _≢_)

open import Arithmetic.IntegerRational using (ι; injective)
open import Integer.Smith using (Smith; no-rows; no-cols; zeros; pivot; Result)
open import Arithmetic.Saturation using (pivots)
open import Arithmetic.SmithPivotValuation using (values)
open import Arithmetic.SmithChangeOfScalars using (ιM; smith-over-ℚ)
open import Arithmetic.SmithRationalBlock using (module Scaling)

-- The scalars: the same commutative semiring that
-- `Arithmetic.SmithRationalBlock` uses, so that its `block` and the matrices
-- below are the same types. Clients must instantiate the matrix semiring of
-- `Arithmetic.TwoSiteNormalPrice` with it.
QS : CommutativeSemiring _ _
QS = CommutativeRing.commutativeSemiring Q.+-*-commutativeRing

import Matrix.Base (CommutativeRing.semiring Z.+-*-commutativeRing) as MZ
import Matrix.Base (CommutativeSemiring.semiring QS) as MQ
open import Matrix.Equivalence Q.+-*-commutativeRing as EQ
  using (Equivalent; Invertible; eq-trans; equivalent-≋)
open import Arithmetic.TwoSiteSplitFactors QS using (block; incl)

------------------------------------------------------------------------
-- The rank fits inside both dimensions

-- Every `pivot` removes one row and one column, and the other constructors
-- contribute no pivot at all.
rank≤rows : ∀ {m n} {A : MZ.Matrix m n} (s : Smith A) → pivots s ≤ m
rank≤rows (no-rows _)      = z≤n
rank≤rows (no-cols _)      = z≤n
rank≤rows (zeros _ _)      = z≤n
rank≤rows (pivot _ _ _ _ s) = s≤s (rank≤rows s)

rank≤cols : ∀ {m n} {A : MZ.Matrix m n} (s : Smith A) → pivots s ≤ n
rank≤cols (no-rows _)      = z≤n
rank≤cols (no-cols _)      = z≤n
rank≤cols (zeros _ _)      = z≤n
rank≤cols (pivot _ _ _ _ s) = s≤s (rank≤cols s)

------------------------------------------------------------------------
-- The rational invariant factors and their reciprocals

-- The a-th invariant factor, read in ℚ. `Arithmetic.SmithPivotValuation.values`
-- returns dₐ for the a-th pivot, whose invariant factor is + suc dₐ.
factor : ∀ {m n} {A : MZ.Matrix m n} (s : Smith A) → Fin (pivots s) → ℚ
factor s a = ι (+ N.suc (values s a))

private
  -- ι (+ 0) is 0ℚ definitionally, so injectivity of ι rules out ι (+ suc k) = 0ℚ.
  ι-suc≢0 : ∀ k → ι (+ N.suc k) ≢ 0ℚ
  ι-suc≢0 k e = absurd (injective {+ N.suc k} { + 0} e)
    where
    absurd : + N.suc k ≢ + 0
    absurd ()

  nonzero : ∀ {m n} {A : MZ.Matrix m n} (s : Smith A) (a : Fin (pivots s))
          → NonZero (factor s a)
  nonzero s a = ≢-nonZero (ι-suc≢0 (values s a))

-- The reciprocal in ℚ, with its two inverse laws.
recip : ∀ {m n} {A : MZ.Matrix m n} (s : Smith A) → Fin (pivots s) → ℚ
recip s a = 1/_ (factor s a) {{nonzero s a}}

recip-left : ∀ {m n} {A : MZ.Matrix m n} (s : Smith A) a
           → recip s a * factor s a ≡ 1ℚ
recip-left s a = Q.*-inverseˡ (factor s a) {{nonzero s a}}

recip-right : ∀ {m n} {A : MZ.Matrix m n} (s : Smith A) a
            → factor s a * recip s a ≡ 1ℚ
recip-right s a = Q.*-inverseʳ (factor s a) {{nonzero s a}}

-- The rectangular rational diagonal carrying those factors.
diagonal : ∀ {m n} {A : MZ.Matrix m n} (s : Smith A) → MQ.Matrix m n
diagonal s =
  Scaling.D (rank≤rows s) (rank≤cols s) (factor s) (recip s) (recip-left s) (recip-right s)

------------------------------------------------------------------------
-- The image of a Smith form is that diagonal

private
  -- One pivot step of `Scaling.D`: the leading entry sits in the corner and the
  -- remaining block is the diagonal of the tail. Both sums are unfolded at the
  -- head index, and the off-corner identity entries vanish.
  module Step {m n r : ℕ} (r≤m : r ≤ m) (r≤n : r ≤ n)
    (d dinv : Fin (N.suc r) → ℚ)
    (inv-left  : ∀ a → dinv a * d a ≡ 1ℚ)
    (inv-right : ∀ a → d a * dinv a ≡ 1ℚ)
    where

    Big : MQ.Matrix (N.suc m) (N.suc n)
    Big = Scaling.D (s≤s r≤m) (s≤s r≤n) d dinv inv-left inv-right

    Small : MQ.Matrix m n
    Small = Scaling.D r≤m r≤n (λ a → d (suc a)) (λ a → dinv (suc a))
              (λ a → inv-left (suc a)) (λ a → inv-right (suc a))

    private
      -- A sum of products whose second factor vanishes.
      vanish : (f g : Fin r → ℚ) → (∀ a → g a ≡ 0ℚ) → MQ.sum {r} (λ a → f a * g a) ≡ 0ℚ
      vanish f g e = P.trans
        (MQ.sum-cong-≋ {r} (λ a → P.trans (P.cong (f a *_) (e a)) (Q.*-zeroʳ (f a))))
        (MQ.sum-zero r)

    corner-head : Big zero zero ≡ d zero
    corner-head = P.trans (P.cong₂ _+_ head tail) (Q.+-identityʳ (d zero))
      where
      head : d zero * (1ℚ * 1ℚ) ≡ d zero
      head = P.trans (P.cong (d zero *_) (Q.*-identityʳ 1ℚ)) (Q.*-identityʳ (d zero))
      tail : MQ.sum {r} (λ a → d (suc a) * (0ℚ * 0ℚ)) ≡ 0ℚ
      tail = vanish (λ a → d (suc a)) (λ _ → 0ℚ * 0ℚ) (λ _ → Q.*-zeroʳ 0ℚ)

    corner-row : ∀ j → Big zero (suc j) ≡ 0ℚ
    corner-row j = P.trans (P.cong₂ _+_ head tail) (Q.+-identityʳ 0ℚ)
      where
      head : d zero * (1ℚ * 0ℚ) ≡ 0ℚ
      head = P.trans (P.cong (d zero *_) (Q.*-zeroʳ 1ℚ)) (Q.*-zeroʳ (d zero))
      tail : MQ.sum {r} (λ a → d (suc a) * (0ℚ * MQ.I (incl r≤n a) j)) ≡ 0ℚ
      tail = vanish (λ a → d (suc a)) (λ a → 0ℚ * MQ.I (incl r≤n a) j)
                    (λ a → Q.*-zeroˡ (MQ.I (incl r≤n a) j))

    corner-col : ∀ i → Big (suc i) zero ≡ 0ℚ
    corner-col i = P.trans (P.cong₂ _+_ head tail) (Q.+-identityʳ 0ℚ)
      where
      head : d zero * (0ℚ * 1ℚ) ≡ 0ℚ
      head = P.trans (P.cong (d zero *_) (Q.*-zeroˡ 1ℚ)) (Q.*-zeroʳ (d zero))
      tail : MQ.sum {r} (λ a → d (suc a) * (MQ.I (incl r≤m a) i * 0ℚ)) ≡ 0ℚ
      tail = vanish (λ a → d (suc a)) (λ a → MQ.I (incl r≤m a) i * 0ℚ)
                    (λ a → Q.*-zeroʳ (MQ.I (incl r≤m a) i))

    corner-block : ∀ i j → Big (suc i) (suc j) ≡ Small i j
    corner-block i j =
      P.trans (P.cong (_+ Small i j) head) (Q.+-identityˡ (Small i j))
      where
      head : d zero * (0ℚ * 0ℚ) ≡ 0ℚ
      head = P.trans (P.cong (d zero *_) (Q.*-zeroʳ 0ℚ)) (Q.*-zeroʳ (d zero))

-- ι applied entrywise to a Smith form is the rational diagonal of its
-- invariant factors. Induction on the Smith derivation: the empty shapes and
-- `zeros` give the zero matrix, and a pivot adds one corner entry.
shape : ∀ {m n} {A : MZ.Matrix m n} (s : Smith A) → ιM A MQ.≋ diagonal s
shape (no-rows _) ()
shape (no-cols _) i ()
shape (zeros _ e) i j = P.cong ι (e i j)
shape {A = A} (pivot dd Dm e dv t) = go
  where
  s : Smith A
  s = pivot dd Dm e dv t
  module Sc = Step (rank≤rows t) (rank≤cols t)
                   (factor s) (recip s) (recip-left s) (recip-right s)
  go : ιM A MQ.≋ diagonal s
  go zero zero = P.trans (P.cong ι (e zero zero)) (P.sym Sc.corner-head)
  go zero (suc j) = P.trans (P.cong ι (e zero (suc j))) (P.sym (Sc.corner-row j))
  go (suc i) zero = P.trans (P.cong ι (e (suc i) zero)) (P.sym (Sc.corner-col i))
  go (suc i) (suc j) = P.trans (P.cong ι (e (suc i) (suc j)))
    (P.trans (shape t i j) (P.sym (Sc.corner-block i j)))

------------------------------------------------------------------------
-- The composed sandwich: invertible rational factors carry ι A to the block

module _ {m n} {A : MZ.Matrix m n} (s : Result A) where
  private
    normal = Result.normal s

  -- The rank: the number of Smith pivots.
  rank : ℕ
  rank = pivots normal

  rows : rank ≤ m
  rows = rank≤rows normal

  cols : rank ≤ n
  cols = rank≤cols normal

  private
    module Sc = Scaling rows cols
      (factor normal) (recip normal) (recip-left normal) (recip-right normal)

    -- Row scaling, as a certified equivalence.
    scaling : Equivalent (diagonal normal) (block rows cols)
    scaling = record
      { left-factor = Sc.P
      ; right-factor = Sc.Q
      ; left-invertible = record { inverse = Sc.Pinv ; left = Sc.P-left ; right = Sc.P-right }
      ; right-invertible = record { inverse = Sc.Qinv ; left = Sc.Q-left ; right = Sc.Q-right }
      ; certificate = Sc.corner
      }

  to-block : Equivalent (ιM A) (block rows cols)
  to-block = eq-trans (equivalent-≋ (smith-over-ℚ s) (shape normal)) scaling

------------------------------------------------------------------------
-- The price

module Price {cv ℓv o} (Pr : CommutativeSemiring cv ℓv)
  (_≤ᵥ_ : CommutativeSemiring.Carrier Pr → CommutativeSemiring.Carrier Pr → Set o)
  where

  open CommutativeSemiring Pr using (_≈_; 1#)
  open import Algebra.Properties.Semiring.Mult (CommutativeSemiring.semiring Pr)
    using (_×_)
  open import Arithmetic.NormalizedPrice QS Pr _≤ᵥ_ using (Normalized)
  import Arithmetic.TwoSiteNormalForm QS as NF
  import Arithmetic.TwoSiteNormalPrice QS Pr _≤ᵥ_ as NP

  -- `Normalized 2` and antisymmetry of the comparison stay hypotheses, exactly
  -- as in `Arithmetic.TwoSiteNormalPrice.Transport`.
  module Of {m n} {A : MZ.Matrix m n} (s : Result A)
    (Pn : Normalized 2)
    (anti : ∀ {a b} → a ≤ᵥ b → b ≤ᵥ a → a ≈ b)
    where

    open Normalized Pn using (price)

    private
      eq = to-block s
      Li = EQ.left-invertible eq
      Ri = EQ.right-invertible eq

      open NP.Transport (rows s) (cols s)
        (EQ.left-factor eq) (EQ.inverse Li) (EQ.right-factor eq) (EQ.inverse Ri)
        (EQ.left Li) (EQ.right Li) (EQ.left Ri) (EQ.right Ri)
        (ιM A) (EQ.certificate eq) Pn anti
        using (normal-price)

    -- The rational two-site normalized price of ι A is its Smith pivot count.
    rank-price : price (NF.asTensor (ιM A)) ≈ (rank s × 1#)
    rank-price = normal-price
