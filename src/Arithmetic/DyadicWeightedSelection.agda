{-# OPTIONS --safe --without-K #-}
-- Weighted selections acting on direct copies.
--
-- Let T be a tensor with legs d ∷ ds and let `copies m T` be the direct sum of m copies of T.  Fix a pivot index
-- s = (u₀ , us) of T and, for every leg, a map r : Fin m → Fin d that says to which output row the copy c writes.
-- The leg matrix
--     A[j , (c , u)] = I (r c) j · w c · I u₀ u         (j : Fin d, (c , u) : Fin m × Fin d ≅ Fin (m·d))
-- keeps, in copy c, the pivot row u₀ and sends it to row r c with weight w c.  `weighted-act` computes the
-- action of one such matrix per leg on `copies m T`:
--     act (A₁ ∷ … ∷ Aₙ) (copies m T) j = Σ_c κ c j · T s ,        κ c j = Π_l I (r_l c) j_l · w_l c.
-- The proof goes leg by leg.  After the first leg splits off a block number c′, the remaining tensor is
-- `eqQ c′ · T′` (the block-diagonal shape of `copies`), and `rest` acts on any tensor of that form with a scalar.
-- When the row maps determine the copy (`dec`, `enc` mutually inverse, `one-copy-restriction`), exactly one copy
-- contributes:
--     act (oneCopyMaps dec s ρ) (copies m T) j = ρ (enc j) · T s,
-- where ρ is the weight on the first leg and every other leg has weight 1.
-- This is the weighted counterpart of `Arithmetic.IndexSelection.act-sel`; with ρ = 1 it is the selection by
-- the pivot composed with the copy numbering.
-- Use: step "one copy per output index" in the proof of Lemma 5.2 of "Arithmetic tensor geometry" (OpenAI,
-- Dec. 2026, https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf).
-- Entries have height ≤ the height of ρ (`oneCopyMaps-Ht`).
module Arithmetic.DyadicWeightedSelection where

open import Data.Nat.Base as ℕ using (ℕ) renaming (_*_ to _×ₙ_)
open import Data.List.Base using (List; []; _∷_; map)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (⊤; tt)
open import Data.Empty using (⊥-elim)
open import Data.Maybe.Base using (nothing)
open import Algebra.Bundles using (CommutativeSemiring)
open import Data.Fin.Base as Fin using (Fin; combine; remQuot)
import Data.Fin.Properties as FP
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; 1ℚ)
import Data.Rational.Properties as QP
open import Relation.Nullary.Decidable.Core using (yes; no)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality as ≡ using (_≡_; refl; sym; trans; cong; cong₂)
open import Tactic.RingSolver.Core.AlmostCommutativeRing using (fromCommutativeRing)
open import Tactic.RingSolver.NonReflective (fromCommutativeRing QP.+-*-commutativeRing (λ _ → nothing)) using (solve; _⊜_; _⊗_)
open import Arithmetic.HeightBoundedRestrictionEntry
open import Arithmetic.HeightBoundedRestriction
open import Arithmetic.DyadicRestriction using (copies)
open import Arithmetic.DyadicRestrictionCopiesKron using (eqQ; nf; ite; copies-nf)
open import Tensor.Finite CS
open import Matrix.IdentityBlocks (CommutativeSemiring.semiring CS) using (I-same; I-off)
open import Matrix.Kronecker CS using (sum-combine)

------------------------------------------------------------------------
-- The identity matrix as a Boolean

ite-I : ∀ {n} (a b : Fin n) (x : ℚ) → ite (a FP.≟ b) x 0ℚ ≡ I a b ℚ.* x
ite-I a b x with a FP.≟ b
... | yes refl = sym (trans (cong (ℚ._* x) (I-same a)) (QP.*-identityˡ x))
... | no ¬p    = sym (trans (cong (ℚ._* x) (I-off a b ¬p)) (QP.*-zeroˡ x))

-- A sum supported at one point.
sum-at : ∀ {n} (e : Fin n) (f : Fin n → ℚ) → (∀ c → ¬ (c ≡ e) → f c ≡ 0ℚ) → sum {n} f ≡ f e
sum-at {n} e f z = trans (sum-cong-≋ {n} pt) (delta-left e f)
  where
  pt : ∀ c → f c ≡ I e c ℚ.* f c
  pt c with c FP.≟ e
  ... | yes refl = sym (trans (cong (ℚ._* f c) (I-same c)) (QP.*-identityˡ (f c)))
  ... | no ¬p    = trans (z c ¬p) (sym (trans (cong (ℚ._* f c) (I-off e c (λ q → ¬p (sym q)))) (QP.*-zeroˡ (f c))))

------------------------------------------------------------------------
-- Leg data and the maps they define

-- Per leg: the output row of each copy, the pivot position and the weight of each copy.
data LegData (m : ℕ) : List ℕ → Set where
  nil  : LegData m []
  cons : ∀ {d ds} → (Fin m → Fin d) → Fin d → (Fin m → ℚ) → LegData m ds → LegData m (d ∷ ds)

wentry : ∀ {m d} → (Fin m → Fin d) → Fin d → (Fin m → ℚ) → Fin d → Fin m × Fin d → ℚ
wentry r u₀ w j (c , u) = I (r c) j ℚ.* (w c ℚ.* I u₀ u)

wmat : ∀ {m} d → (Fin m → Fin d) → Fin d → (Fin m → ℚ) → Matrix d (m ×ₙ d)
wmat {m} d r u₀ w j i = wentry r u₀ w j (remQuot {m} d i)

wmat-combine : ∀ {m d} (r : Fin m → Fin d) u₀ w j c u → wmat d r u₀ w j (combine c u) ≡ wentry r u₀ w j (c , u)
wmat-combine r u₀ w j c u = cong (wentry r u₀ w j) (FP.remQuot-combine c u)

wmaps : ∀ {m ds} → LegData m ds → Maps ds (map (m ×ₙ_) ds)
wmaps nil = []
wmaps (cons {d} r u₀ w ld) = wmat d r u₀ w ∷ wmaps ld

piv : ∀ {m ds} → LegData m ds → Index ds
piv nil = tt
piv (cons r u₀ w ld) = u₀ , piv ld

-- the coefficient of copy c in the output entry j
κ : ∀ {m ds} → LegData m ds → Fin m → Index ds → ℚ
κ nil c tt = 1ℚ
κ (cons r u₀ w ld) c (j , js) = I (r c) j ℚ.* (w c ℚ.* κ ld c js)

------------------------------------------------------------------------
-- Action on a tensor `l · eqQ c · T′`

rest : ∀ {m} ds (ld : LegData m ds) (c : Fin m) (l : ℚ) (T : Tensor ds) (Tc : Tensor (map (m ×ₙ_) ds)) →
  (∀ as ss → Tc (nf m ds as ss) ≡ l ℚ.* (eqQ c ds as ℚ.* T ss)) →
  ∀ js → act (wmaps ld) Tc js ≡ l ℚ.* (κ ld c js ℚ.* T (piv ld))
rest []       nil c l T Tc h tt = h tt tt
rest {m} (d ∷ ds) (cons r u₀ w ld) c l T Tc h (j , js) =
  trans (sum-combine m {d} F)
  (trans (sum-cong-≋ {m} (λ c′ → trans (sum-cong-≋ {d} (term c′)) (delta-left u₀ (λ u → I c c′ ℚ.* H c′ u))))
  (trans (delta-left c (λ c′ → H c′ u₀))
  (solve 5 (λ a b k t l′ → (l′ ⊗ ((a ⊗ b) ⊗ (k ⊗ t))) ⊜ (l′ ⊗ ((a ⊗ (b ⊗ k)) ⊗ t))) refl
     (I (r c) j) (w c) (κ ld c js) (T (u₀ , piv ld)) l)))
  where
  F : Fin (m ×ₙ d) → ℚ
  F i = wmat d r u₀ w j i ℚ.* act (wmaps ld) (tail-at Tc i) js
  H : Fin m → Fin d → ℚ
  H c′ u = l ℚ.* ((I (r c′) j ℚ.* w c′) ℚ.* (κ ld c js ℚ.* T (u , piv ld)))
  tailh : ∀ c′ u as ss → tail-at Tc (combine c′ u) (nf m ds as ss) ≡ (l ℚ.* I c c′) ℚ.* (eqQ c ds as ℚ.* tail-at T u ss)
  tailh c′ u as ss = trans (h (c′ , as) (u , ss))
    (trans (cong (λ x → l ℚ.* (x ℚ.* T (u , ss))) (ite-I c c′ (eqQ c ds as)))
      (solve 4 (λ l′ i e t → (l′ ⊗ ((i ⊗ e) ⊗ t)) ⊜ ((l′ ⊗ i) ⊗ (e ⊗ t))) refl l (I c c′) (eqQ c ds as) (T (u , ss))))
  term : ∀ c′ u → F (combine c′ u) ≡ I u₀ u ℚ.* (I c c′ ℚ.* H c′ u)
  term c′ u = trans
    (cong₂ ℚ._*_ (wmat-combine r u₀ w j c′ u)
      (rest ds ld c (l ℚ.* I c c′) (tail-at T u) (tail-at Tc (combine c′ u)) (tailh c′ u) js))
    (solve 7 (λ a b e l′ f k t → ((a ⊗ (b ⊗ e)) ⊗ ((l′ ⊗ f) ⊗ (k ⊗ t))) ⊜ (e ⊗ (f ⊗ (l′ ⊗ ((a ⊗ b) ⊗ (k ⊗ t))))))
      refl (I (r c′) j) (w c′) (I u₀ u) l (I c c′) (κ ld c js) (T (u , piv ld)))

------------------------------------------------------------------------
-- Action on direct copies

weighted-act : ∀ {m d ds} (ld : LegData m (d ∷ ds)) (T : Tensor (d ∷ ds)) → ∀ j →
  act (wmaps ld) (copies m T) j ≡ sum {m} (λ c → κ ld c j ℚ.* T (piv ld))
weighted-act {m} {d} (cons r u₀ w ld) T (j , js) =
  trans (sum-combine m {d} F)
  (sum-cong-≋ {m} (λ c → trans (sum-cong-≋ {d} (term c)) (delta-left u₀ (λ u → G c u))))
  where
  F : Fin (m ×ₙ d) → ℚ
  F i = wmat d r u₀ w j i ℚ.* act (wmaps ld) (tail-at (copies m T) i) js
  G : Fin m → Fin d → ℚ
  G c u = (I (r c) j ℚ.* (w c ℚ.* κ ld c js)) ℚ.* T (u , piv ld)
  tailh : ∀ c u as ss → tail-at (copies m T) (combine c u) (nf m _ as ss) ≡ 1ℚ ℚ.* (eqQ c _ as ℚ.* tail-at T u ss)
  tailh c u as ss = trans (copies-nf m _ T (c , as) (u , ss)) (sym (QP.*-identityˡ _))
  term : ∀ c u → F (combine c u) ≡ I u₀ u ℚ.* G c u
  term c u = trans
    (cong₂ ℚ._*_ (wmat-combine r u₀ w j c u)
      (rest _ ld c 1ℚ (tail-at T u) (tail-at (copies m T) (combine c u)) (tailh c u) js))
    (trans (cong (λ x → (I (r c) j ℚ.* (w c ℚ.* I u₀ u)) ℚ.* x) (QP.*-identityˡ _))
      (solve 5 (λ a b e k t → ((a ⊗ (b ⊗ e)) ⊗ (k ⊗ t)) ⊜ (e ⊗ ((a ⊗ (b ⊗ k)) ⊗ t))) refl
        (I (r c) j) (w c) (I u₀ u) (κ ld c js) (T (u , piv ld))))
