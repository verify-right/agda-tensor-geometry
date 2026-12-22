{-# OPTIONS --safe --without-K #-}
-- Normalizing a rectangular rational diagonal matrix to an identity block by
-- row scaling.
--
-- Fix r ≤ m, r ≤ n and r rationals d 0, …, d (r−1), each supplied with a
-- two-sided multiplicative inverse dinv a. Let D be the m × n matrix carrying
-- d a at the diagonal position (a, a) for a < r and 0ℚ everywhere else. Scaling
-- row a by dinv a for every a < r, and leaving the remaining rows untouched,
-- turns D into
--
--   block r≤m r≤n : the m × n matrix that is the r × r identity in the leading
--   corner and 0ℚ elsewhere (Arithmetic.TwoSiteSplitFactors.block).
--
-- The row transformation P is the diagonal matrix of those scalars, Pinv the
-- diagonal matrix of the d a, and no column operation is needed: Q = Qinv = I.
-- `Scaling` proves the four inverse laws and the corner equation
-- P · D · Q ≋ block r≤m r≤n, which are exactly the hypotheses of
-- `Arithmetic.TwoSiteSplitFactors.Factors`.
--
-- The inverses are arguments. Nothing here searches for an inverse or decides
-- which entry is nonzero, so the development stays constructive and applies
-- verbatim to r = 0, where D and block are both the zero matrix and P, Q are
-- identities.
--
-- This is elementary linear algebra over ℚ: a diagonal matrix with invertible
-- entries is invertible, and its inverse rescales rows. It is not the integer
-- Smith normal form algorithm and assumes no divisibility structure.
module Arithmetic.SmithRationalBlock where

open import Data.Nat.Base using (ℕ; _≤_; _<_)
open import Data.Nat.Properties using (_<?_)
open import Data.Fin.Base using (Fin; toℕ; inject≤; fromℕ<)
open import Data.Fin.Properties using (_≟_; toℕ-injective; toℕ-fromℕ<; toℕ-inject≤
                                     ; toℕ<n; inject≤-injective)
open import Data.Rational.Base using (ℚ)
open import Data.Rational.Properties using (+-*-commutativeRing)
open import Algebra.Bundles using (CommutativeRing; CommutativeSemiring)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no)
import Relation.Binary.PropositionalEquality as P
open P using (_≡_; _≢_)

private
  S : CommutativeSemiring _ _
  S = CommutativeRing.commutativeSemiring +-*-commutativeRing

open CommutativeSemiring S
  using (_≈_; _*_; 0#; 1#; refl; sym; trans; *-assoc; *-comm; *-cong
        ; *-identityˡ; *-identityʳ; zeroˡ; zeroʳ; semiring)
open import Matrix.Base semiring
  using (Matrix; _·_; _≋_; I; sum; sum-zero; sum-cong-≋; *-distribˡ-sum
        ; delta-left; delta-right; ≋-trans; ·-identityˡ; ·-identityʳ)
open import Matrix.IdentityBlocks semiring using (I-same; I-off)
open import Arithmetic.TwoSiteSplitFactors S using (block; incl)

private
  -- ℚ multiplication is defined by pattern matching, so a congruence whose
  -- fixed factor is implicit leaves an uninvertible constraint. These wrappers
  -- take that factor explicitly.
  ≈-refl : ∀ x → x ≈ x
  ≈-refl _ = refl

  *-congL : ∀ x {u v} → u ≈ v → x * u ≈ x * v
  *-congL x = *-cong (≈-refl x)

  *-congR : ∀ {u v} → u ≈ v → ∀ x → u * x ≈ v * x
  *-congR e x = *-cong e (≈-refl x)

-- A diagonal matrix: the scalar f i multiplies row i.
diag : ∀ {m} → (Fin m → ℚ) → Matrix m m
diag f i k = f i * I i k

-- Multiplying by a diagonal matrix on the left scales each row.
diag-· : ∀ {m n} (f : Fin m → ℚ) (A : Matrix m n) i j
       → (diag f · A) i j ≈ f i * A i j
diag-· {m} f A i j =
  trans (sum-cong-≋ {m} (λ l → *-assoc (f i) (I i l) (A l j)))
        (trans (sym (*-distribˡ-sum {m} (f i) (λ l → I i l * A l j)))
               (*-congL (f i) (delta-left i (λ l → A l j))))

-- Two diagonal matrices whose scalars are mutually inverse multiply to I.
diag-diag : ∀ {m} (f g : Fin m → ℚ) → (∀ i → f i * g i ≈ 1#)
          → diag f · diag g ≋ I
diag-diag f g inv i j =
  trans (diag-· f (diag g) i j)
        (trans (sym (*-assoc (f i) (g i) (I i j)))
               (trans (*-congR (inv i) (I i j)) (*-identityˡ (I i j))))

private
  -- The identity restricted along an inclusion is the identity.
  I-incl : ∀ {p q} (p≤q : p ≤ q) (a b : Fin p) → I (incl p≤q a) (incl p≤q b) ≈ I a b
  I-incl p≤q a b with a ≟ b
  ... | yes P.refl = trans (I-same (incl p≤q a)) (sym (I-same a))
  ... | no a≢b = trans (I-off (incl p≤q a) (incl p≤q b)
                              (λ e → a≢b (inject≤-injective p≤q p≤q a b e)))
                       (sym (I-off a b a≢b))

  -- The row of a weighted leading-corner sum at the a-th block row: the delta
  -- in the row index collapses the sum to its a-th summand.
  scaled-row : ∀ {m n r} (r≤m : r ≤ m) (r≤n : r ≤ n) (c : Fin r → ℚ) (a : Fin r) l
             → sum {r} (λ b → c b * (I (incl r≤m b) (incl r≤m a) * I (incl r≤n b) l))
             ≈ c a * I (incl r≤n a) l
  scaled-row {r = r} r≤m r≤n c a l =
    trans (sum-cong-≋ {r} (λ b → *-congL (c b) (*-congR (I-incl r≤m b a) (I (incl r≤n b) l))))
          (trans (sum-cong-≋ {r} (λ b →
                   trans (*-congL (c b) (*-comm (I b a) (I (incl r≤n b) l)))
                         (sym (*-assoc (c b) (I (incl r≤n b) l) (I b a)))))
                 (delta-right a (λ b → c b * I (incl r≤n b) l)))

  -- The same row computation for `block`, whose summands carry no weight.
  block-row : ∀ {m n r} (r≤m : r ≤ m) (r≤n : r ≤ n) (a : Fin r) l
            → block r≤m r≤n (incl r≤m a) l ≈ I (incl r≤n a) l
  block-row {r = r} r≤m r≤n a l =
    trans (sum-cong-≋ {r} (λ b → sym (*-identityˡ
            (I (incl r≤m b) (incl r≤m a) * I (incl r≤n b) l))))
          (trans (scaled-row r≤m r≤n (λ _ → 1#) a l)
                 (*-identityˡ (I (incl r≤n a) l)))

  -- A row outside the leading block is zero in `block`.
  block-row-zero : ∀ {m n r} (r≤m : r ≤ m) (r≤n : r ≤ n) k
                 → (∀ a → incl r≤m a ≢ k) → ∀ l → block r≤m r≤n k l ≈ 0#
  block-row-zero {r = r} r≤m r≤n k off l =
    trans (sum-cong-≋ {r} (λ a → trans (*-congR (I-off (incl r≤m a) k (off a)) (I (incl r≤n a) l))
                                       (zeroˡ (I (incl r≤n a) l))))
          (sum-zero r)

module Scaling {m n r : ℕ} (r≤m : r ≤ m) (r≤n : r ≤ n)
  (d dinv : Fin r → ℚ)
  (inv-left  : ∀ a → dinv a * d a ≈ 1#)
  (inv-right : ∀ a → d a * dinv a ≈ 1#)
  where

  -- The m × n matrix with d a at the diagonal position (a, a) for every a < r
  -- and 0ℚ at every other position. The summands are pairwise disjoint
  -- because `incl` is injective, so at most one of them is nonzero.
  D : Matrix m n
  D k l = sum {r} (λ a → d a * (I (incl r≤m a) k * I (incl r≤n a) l))

  -- The a-th row of D, and then the r leading diagonal entries.
  D-row : ∀ a l → D (incl r≤m a) l ≈ d a * I (incl r≤n a) l
  D-row = scaled-row r≤m r≤n d

  D-diag : ∀ a → D (incl r≤m a) (incl r≤n a) ≈ d a
  D-diag a =
    trans (D-row a (incl r≤n a))
          (trans (*-congL (d a) (trans (I-incl r≤n a a) (I-same a))) (*-identityʳ (d a)))

  -- The rows outside the leading block vanish.
  D-row-zero : ∀ k → (∀ a → incl r≤m a ≢ k) → ∀ l → D k l ≈ 0#
  D-row-zero k off l =
    trans (sum-cong-≋ {r} (λ a → *-congL (d a)
                                   (trans (*-congR (I-off (incl r≤m a) k (off a)) (I (incl r≤n a) l))
                                          (zeroˡ (I (incl r≤n a) l)))))
          (trans (sum-cong-≋ {r} (λ a → zeroʳ (d a))) (sum-zero r))

  -- The scalar applied to row i: x a when i is the a-th row of the leading
  -- block, and 1ℚ for a row outside it. The decision is an explicit argument
  -- so that the laws below reduce without a `with` on a computed index.
  scaleAt : (Fin r → ℚ) → (i : Fin m) → Dec (toℕ i < r) → ℚ
  scaleAt x i (yes i<r) = x (fromℕ< i<r)
  scaleAt x i (no  _)   = 1#

  scale : (Fin r → ℚ) → Fin m → ℚ
  scale x i = scaleAt x i (toℕ i <? r)

  P Pinv : Matrix m m
  P    = diag (scale dinv)
  Pinv = diag (scale d)
  Q Qinv : Matrix n n
  Q    = I
  Qinv = I

  private
    -- Mutually inverse scalars, one decision at a time.
    scaleAt-inv : (x y : Fin r → ℚ) → (∀ a → x a * y a ≈ 1#)
                → ∀ i (dec : Dec (toℕ i < r)) → scaleAt x i dec * scaleAt y i dec ≈ 1#
    scaleAt-inv x y inv i (yes i<r) = inv (fromℕ< i<r)
    scaleAt-inv x y inv i (no  _)   = *-identityˡ 1#

  P-left : Pinv · P ≋ I
  P-left = diag-diag (scale d) (scale dinv)
                     (λ i → scaleAt-inv d dinv inv-right i (toℕ i <? r))

  P-right : P · Pinv ≋ I
  P-right = diag-diag (scale dinv) (scale d)
                      (λ i → scaleAt-inv dinv d inv-left i (toℕ i <? r))

  Q-left : Qinv · Q ≋ I
  Q-left = ·-identityˡ I

  Q-right : Q · Qinv ≋ I
  Q-right = ·-identityˡ I

  private
    -- The a-th block row: dinv a cancels d a and leaves the identity row.
    row-eq : ∀ a l → dinv a * D (incl r≤m a) l ≈ block r≤m r≤n (incl r≤m a) l
    row-eq a l =
      trans (*-congL (dinv a) (D-row a l))
            (trans (sym (*-assoc (dinv a) (d a) (I (incl r≤n a) l)))
                   (trans (*-congR (inv-left a) (I (incl r≤n a) l))
                          (trans (*-identityˡ (I (incl r≤n a) l))
                                 (sym (block-row r≤m r≤n a l)))))

    -- Every row of P · D, decided row by row.
    scaled-entry : ∀ k (dec : Dec (toℕ k < r)) l
                 → scaleAt dinv k dec * D k l ≈ block r≤m r≤n k l
    scaled-entry k (yes k<r) l =
      P.subst (λ z → dinv (fromℕ< k<r) * D z l ≈ block r≤m r≤n z l)
              (toℕ-injective (P.trans (toℕ-inject≤ (fromℕ< k<r) r≤m) (toℕ-fromℕ< k<r)))
              (row-eq (fromℕ< k<r) l)
    scaled-entry k (no ¬k<r) l =
      trans (*-identityˡ (D k l))
            (trans (D-row-zero k off l)
                   (sym (block-row-zero r≤m r≤n k off l)))
      where
      off : ∀ a → incl r≤m a ≢ k
      off a e = ¬k<r (P.subst (λ z → toℕ z < r) e
                      (P.subst (λ z → z < r) (P.sym (toℕ-inject≤ a r≤m)) (toℕ<n a)))

  row-scaling : P · D ≋ block r≤m r≤n
  row-scaling k l = trans (diag-· (scale dinv) D k l) (scaled-entry k (toℕ k <? r) l)

  -- The corner equation, in the shape required by TwoSiteSplitFactors.Factors.
  corner : P · D · Q ≋ block r≤m r≤n
  corner = ≋-trans (·-identityʳ (P · D)) row-scaling
