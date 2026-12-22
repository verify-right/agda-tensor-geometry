{-# OPTIONS --safe --without-K #-}
-- From invertible row and column transformations to a rectangular identity
-- block, the two-site factors required by `Arithmetic.TwoSiteNormalForm.Factors`.
--
-- Given P, Q invertible and P · X · Q equal to the m × n matrix that is the
-- r × r identity on the first r rows and columns and 0# elsewhere (`block`),
-- set
--   L = the top r rows of P,      U = the first r columns of Pinv,
--   V = the top r rows of Qinv,   Rgt = the first r columns of Q.
-- Then L · U ≋ I, V · Rgt ≋ I and X ≋ U · V: the hypotheses of
-- `TwoSiteNormalForm.Factors U V L Rgt`.
--
-- This is elementary matrix algebra over a commutative semiring, derived
-- from the given inverses; no further structure (a field, or a Smith/rank
-- normal form) is assumed. Not a port of an external source.
open import Algebra.Bundles using (CommutativeSemiring)
module Arithmetic.TwoSiteSplitFactors {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R
open import Data.Nat.Base using (ℕ; _≤_)
open import Data.Fin.Base using (Fin; inject≤)
open import Data.Fin.Properties using (_≟_; inject≤-injective)
open import Relation.Nullary using (yes; no)
open import Relation.Binary.PropositionalEquality using () renaming (refl to ≡-refl)
open import Matrix.Base semiring
  using (Matrix; _·_; _≋_; I; sum; sum-cong-≋; ∑-comm; *-distribˡ-sum; *-distribʳ-sum
        ; delta-left; ≋-refl; ≋-sym; ≋-trans; ·-cong; ·-assoc; ·-identityˡ; ·-identityʳ)
open import Matrix.IdentityBlocks semiring using (I-same; I-off)

-- The inclusions used to read off the top r rows and the first r columns.
incl : ∀ {p q} → p ≤ q → Fin p → Fin q
incl p≤q a = inject≤ a p≤q

-- The m × n matrix that is the r × r identity on the first r rows and
-- columns, and 0# elsewhere: the sum has at most one nonzero term, by
-- injectivity of `incl`.
block : ∀ {m n r} → r ≤ m → r ≤ n → Matrix m n
block {r = r} r≤m r≤n k l = sum {r} (λ a → I (incl r≤m a) k * I (incl r≤n a) l)

-- The identity restricted along an inclusion is the identity: a corner lemma
-- for `block`, proved from `I-same`/`I-off` and injectivity of `incl`.
private
  I-incl : ∀ {p q} (p≤q : p ≤ q) (a b : Fin p) → I (incl p≤q a) (incl p≤q b) ≈ I a b
  I-incl p≤q a b with a ≟ b
  ... | yes ≡-refl = trans (I-same (incl p≤q a)) (sym (I-same a))
  ... | no a≢b   = trans (I-off (incl p≤q a) (incl p≤q b) (λ e → a≢b (inject≤-injective p≤q p≤q a b e)))
                          (sym (I-off a b a≢b))

module Factors {m n r : ℕ} (r≤m : r ≤ m) (r≤n : r ≤ n)
  (P Pinv : Matrix m m) (Q Qinv : Matrix n n)
  (P-left  : Pinv · P ≋ I) (P-right : P · Pinv ≋ I)
  (Q-left  : Qinv · Q ≋ I) (Q-right : Q · Qinv ≋ I)
  (X : Matrix m n) (corner : P · X · Q ≋ block r≤m r≤n)
  where

  L : Matrix r m
  L a j = P (incl r≤m a) j

  U : Matrix m r
  U i a = Pinv i (incl r≤m a)

  V : Matrix r n
  V a j = Qinv (incl r≤n a) j

  Rgt : Matrix n r
  Rgt i a = Q i (incl r≤n a)

  -- (L · U) a b is definitionally (P · Pinv) (incl r≤m a) (incl r≤m b).
  leftInv : L · U ≋ I
  leftInv a b = trans (P-right (incl r≤m a) (incl r≤m b)) (I-incl r≤m a b)

  -- (V · Rgt) a b is definitionally (Qinv · Q) (incl r≤n a) (incl r≤n b).
  rightInv : V · Rgt ≋ I
  rightInv a b = trans (Q-left (incl r≤n a) (incl r≤n b)) (I-incl r≤n a b)

  private
    -- Cancel Pinv against P and Q against Qinv around X.
    cancelled : Pinv · block r≤m r≤n · Qinv ≋ X
    cancelled = ≋-trans
      (·-cong (·-cong (≋-refl {A = Pinv}) (≋-sym corner)) (≋-refl {A = Qinv}))
      (≋-trans
        (·-cong (≋-trans (≋-sym (·-assoc Pinv (P · X) Q))
                          (·-cong (≋-trans (≋-sym (·-assoc Pinv P X))
                                            (≋-trans (·-cong P-left (≋-refl {A = X})) (·-identityˡ X)))
                                  (≋-refl {A = Q})))
                (≋-refl {A = Qinv}))
        (≋-trans (·-assoc X Q Qinv)
                 (≋-trans (·-cong (≋-refl {A = X}) Q-right) (·-identityʳ X))))

    -- Σ_k Pinv i k * (Σ_a I (incl r≤m a) k * I (incl r≤n a) l)
    --   ≈ Σ_a Pinv i (incl r≤m a) * I (incl r≤n a) l.
    innerK : ∀ i l → sum (λ k → Pinv i k * sum {r} (λ a → I (incl r≤m a) k * I (incl r≤n a) l))
                   ≈ sum {r} (λ a → Pinv i (incl r≤m a) * I (incl r≤n a) l)
    innerK i l = trans (sum-cong-≋ (λ k → *-distribˡ-sum (Pinv i k) (λ a → I (incl r≤m a) k * I (incl r≤n a) l)))
      (trans (∑-comm (λ k a → Pinv i k * (I (incl r≤m a) k * I (incl r≤n a) l)))
        (sum-cong-≋ {r} (λ a →
          trans (sum-cong-≋ (λ k → sym (*-assoc (Pinv i k) (I (incl r≤m a) k) (I (incl r≤n a) l))))
            (trans (sym (*-distribʳ-sum (I (incl r≤n a) l) (λ k → Pinv i k * I (incl r≤m a) k)))
              (*-cong (trans (sum-cong-≋ (λ k → *-comm (Pinv i k) (I (incl r≤m a) k)))
                              (delta-left (incl r≤m a) (λ k → Pinv i k)))
                      refl)))))

    -- Pinv · block r≤m r≤n · Qinv ≋ U · V, by the same delta computation once
    -- more, over the l-sum.
    expand : Pinv · block r≤m r≤n · Qinv ≋ U · V
    expand i j = trans (sum-cong-≋ (λ l → *-cong (innerK i l) refl))
      (trans (sum-cong-≋ (λ l → *-distribʳ-sum (Qinv l j) (λ a → Pinv i (incl r≤m a) * I (incl r≤n a) l)))
        (trans (∑-comm (λ l a → (Pinv i (incl r≤m a) * I (incl r≤n a) l) * Qinv l j))
          (sum-cong-≋ {r} (λ a →
            trans (sum-cong-≋ (λ l → *-assoc (Pinv i (incl r≤m a)) (I (incl r≤n a) l) (Qinv l j)))
              (trans (sym (*-distribˡ-sum (Pinv i (incl r≤m a)) (λ l → I (incl r≤n a) l * Qinv l j)))
                (*-cong refl (delta-left (incl r≤n a) (λ l → Qinv l j))))))))

  factors : X ≋ U · V
  factors = ≋-trans (≋-sym cancelled) expand
