{-# OPTIONS --safe --without-K #-}
-- Rank and subrank bounds for a Strassen preorder (Strassen 1988, "The asymptotic spectrum of
-- tensors", §2; Lean: AsymptoticTensorRankSemicontinuity/Prerequisites/AsymptoticSpectrumDuality/
-- RankSubrank.lean, `rank_mul_le`, `le_subrank_mul`, `subrank_le_rank`).
-- The Lean rank is Nat.find and the subrank is sSup, which need decidability of ≲.  Constructively
-- we state the bounds as witnesses: `RankLe a n` is a ≲ n and `SubrankGe a n` is n ≲ a.
-- Then rank(a) ≤ n ⇔ RankLe a n and n ≤ subrank(a) ⇔ SubrankGe a n, and each Lean inequality
-- becomes a map between witnesses.
module Algebra.RankSubrank where

open import Algebra.Bundles using (CommutativeSemiring)
open import Algebra.StrassenPreorder
open import Algebra.AsymptoticComparison using (natCast-+; natCast-*)
open import Relation.Binary.Core using (Rel)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Product.Base using (∃)

module _ {c ℓ ℓ′} (R : CommutativeSemiring c ℓ) {_≲_ : Rel (CommutativeSemiring.Carrier R) ℓ′}
         (P : IsStrassenPreorder R _≲_) where
  open CommutativeSemiring R
  open IsStrassenPreorder P
  private nat = natCast R

  RankLe SubrankGe : Carrier → ℕ → Set ℓ′
  RankLe a n = a ≲ nat n
  SubrankGe a n = nat n ≲ a

  rank-mono : ∀ {a b n} → a ≲ b → RankLe b n → RankLe a n
  rank-mono = ≲-trans

  subrank-mono : ∀ {a b n} → a ≲ b → SubrankGe a n → SubrankGe b n
  subrank-mono p q = ≲-trans q p

  rank-weaken : ∀ {a m n} → m ℕ.≤ n → RankLe a m → RankLe a n
  rank-weaken m≤n p = ≲-trans p (natCast-monotone m≤n)

  subrank-weaken : ∀ {a m n} → m ℕ.≤ n → SubrankGe a n → SubrankGe a m
  subrank-weaken m≤n p = ≲-trans (natCast-monotone m≤n) p

  rank-nat : ∀ n → RankLe (nat n) n
  rank-nat _ = ≲-refl

  subrank-nat : ∀ n → SubrankGe (nat n) n
  subrank-nat _ = ≲-refl

  rank-add : ∀ {a b m n} → RankLe a m → RankLe b n → RankLe (a + b) (m ℕ.+ n)
  rank-add {m = m} {n} p q = ≲-trans (add-mono p q) (≲-reflexive (sym (natCast-+ R m n)))

  subrank-add : ∀ {a b m n} → SubrankGe a m → SubrankGe b n → SubrankGe (a + b) (m ℕ.+ n)
  subrank-add {m = m} {n} p q = ≲-trans (≲-reflexive (natCast-+ R m n)) (add-mono p q)

  rank-mul : ∀ {a b m n} → RankLe a m → RankLe b n → RankLe (a * b) (m ℕ.* n)
  rank-mul {m = m} {n} p q = ≲-trans (mul-mono p q) (≲-reflexive (sym (natCast-* R m n)))

  subrank-mul : ∀ {a b m n} → SubrankGe a m → SubrankGe b n → SubrankGe (a * b) (m ℕ.* n)
  subrank-mul {m = m} {n} p q = ≲-trans (≲-reflexive (natCast-* R m n)) (mul-mono p q)

  -- subrank ≤ rank.
  subrank-le-rank : ∀ {a m n} → SubrankGe a m → RankLe a n → m ℕ.≤ n
  subrank-le-rank p q = natCast-reflects (≲-trans p q)

  rank-pow : ∀ {a} {m : ℕ} n → RankLe a m → RankLe (pow R a n) (m ℕ.^ n)
  rank-pow zero _ = ≲-reflexive (sym (+-identityʳ 1#))
  rank-pow {m = m} (suc n) p = rank-mul {m = m} {n = m ℕ.^ n} p (rank-pow n p)

  subrank-pow : ∀ {a} {m : ℕ} n → SubrankGe a m → SubrankGe (pow R a n) (m ℕ.^ n)
  subrank-pow zero _ = ≲-reflexive (+-identityʳ 1#)
  subrank-pow {m = m} (suc n) p = subrank-mul {m = m} {n = m ℕ.^ n} p (subrank-pow n p)

  -- Every element has a rank bound (the Strassen "bounded" axiom).
  rank-exists : ∀ a → ∃ (RankLe a)
  rank-exists = bounded
