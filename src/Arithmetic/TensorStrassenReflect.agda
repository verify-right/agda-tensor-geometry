{-# OPTIONS --safe --without-K #-}
-- Natural numbers reflect the restriction order: over a nontrivial commutative ring,
-- if the unit tensor ⟨m⟩ restricts to ⟨n⟩, then n ≤ m.
--
-- A restriction ⟨m⟩ ≥ ⟨n⟩ is given by matrices A, B, C of size n × m with
--   Σ_s A(i,s) B(j,s) C(k,s) = δ(i,j) δ(i,k)       (`act-PT`).
-- At (i,j,j) this reads  A·D = Iₙ  with D(s,j) = B(j,s) C(j,s), because δ² = δ.
-- If m < n, pad A with zero columns and D with zero rows to n × n matrices.  The padded A has a zero
-- column, so det A = 0, while det(A·D) = det Iₙ = 1 by multiplicativity (`no-factor`).  Hence 1 = 0.
-- The comparison m < n or n ≤ m is the only decision, and it is on natural numbers.
-- Source: the rank-one determinant argument for the diagonal tensors in Strassen, "The asymptotic
-- spectrum of tensors", J. reine angew. Math. 384 (1988), §2, https://doi.org/10.1515/crll.1988.384.102;
-- the factorization Iₙ = A·D with m < n is impossible over any nonzero commutative ring.
open import Algebra.Bundles using (CommutativeRing)
open import Relation.Nullary using (¬_)
module Arithmetic.TensorStrassenReflect {c ℓ} (R : CommutativeRing c ℓ) (nontrivial : ¬ (CommutativeRing._≈_ R (CommutativeRing.1# R) (CommutativeRing.0# R))) where

open CommutativeRing R hiding (zero)
open import Data.Nat.Base as N using (ℕ; _≤_)
open import Data.Nat.Properties using (m≤n⇒∃[o]m+o≡n; +-suc; ≰⇒>; _≤?_)
open import Data.Fin.Base as F using (Fin; _↑ˡ_; _↑ʳ_; splitAt)
open import Data.Fin.Properties using (splitAt-↑ˡ; splitAt-↑ʳ; _≟_)
open import Data.Sum.Base using ([_,_]′)
open import Data.Product.Base using (_,_; ∃)
open import Data.Unit.Base using (tt)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary using (Dec; yes; no)
import Relation.Binary.PropositionalEquality as P
open import Relation.Binary.Reasoning.Setoid setoid
open import Matrix.Base semiring using (Matrix; _·_; I; sum; sum-cong-≋; sum-zero)
open import Matrix.Determinant R using (det; det-mul; det-identity; det-cong; det-column-scale; ∏)
open import Matrix.CauchyBinet R using (I-diag; I-off)
open import Freyd.Cokernel semiring using (sum-split)
open import Tensor.Finite commutativeSemiring using (Maps; _∷_; [])
open import Tensor.Restriction commutativeSemiring using (Restricts; restricts)
open import Arithmetic.TensorRestrictionSemiring commutativeSemiring 3 using (PTensor; tensor)
open import Arithmetic.TensorStrassenNat commutativeSemiring using (PT; act-PT; ent)

------------------------------------------------------------------------
-- A matrix with a zero column has determinant 0

∏-zero : ∀ {n} (x : Fin n → Carrier) k → x k ≈ 0# → ∏ x ≈ 0#
∏-zero {N.suc n} x F.zero z = trans (*-congʳ z) (zeroˡ _)
∏-zero {N.suc n} x (F.suc k) z = trans (*-congˡ (∏-zero (λ i → x (F.suc i)) k z)) (zeroʳ _)

private
  neg0 : - 0# ≈ 0#
  neg0 = trans (sym (+-identityˡ (- 0#))) (-‿inverseʳ 0#)

det-zero-column : ∀ {n} (M : Matrix n n) (j0 : Fin n) → (∀ i → M i j0 ≈ 0#) → det M ≈ 0#
det-zero-column {n} M j0 z = begin
  det M                      ≈⟨ det-cong {n} (λ i j → sym (scale-id i j (j0 ≟ j))) ⟩
  det (λ i j → M i j * x j)  ≈⟨ det-column-scale x M ⟩
  det M * ∏ x                ≈⟨ *-congˡ (∏-zero x j0 x-j0) ⟩
  det M * 0#                 ≈⟨ zeroʳ _ ⟩
  0#                         ∎
  where
  x : Fin n → Carrier
  x j = 1# + - I j0 j

  x-j0 : x j0 ≈ 0#
  x-j0 = trans (+-congˡ (-‿cong (I-diag j0))) (-‿inverseʳ 1#)

  scale-id : ∀ i j → Dec (j0 P.≡ j) → M i j * x j ≈ M i j
  scale-id i j (yes P.refl) = trans (*-congˡ x-j0) (trans (zeroʳ _) (sym (z i)))
  scale-id i j (no ne) =
    trans (*-congˡ (trans (+-congˡ (trans (-‿cong (I-off ne)) neg0)) (+-identityʳ 1#))) (*-identityʳ _)

------------------------------------------------------------------------
-- No factorization of the identity through fewer dimensions

no-factor : ∀ m p (A : Matrix (m N.+ N.suc p) m) (Dm : Matrix m (m N.+ N.suc p)) →
  (∀ i j → (A · Dm) i j ≈ I i j) → ⊥
no-factor m p A Dm h = nontrivial (trans (sym (det-identity n)) (trans (sym (det-cong {n} prod-I)) (trans (det-mul A′ D′) (trans (*-congʳ det-A′) (zeroˡ _)))))
  where
  n = m N.+ N.suc p

  A′ : Matrix n n
  A′ i s = [ (λ t → A i t) , (λ _ → 0#) ]′ (splitAt m s)

  D′ : Matrix n n
  D′ s j = [ (λ t → Dm t j) , (λ _ → 0#) ]′ (splitAt m s)

  A′-l : ∀ i t → A′ i (t ↑ˡ N.suc p) ≈ A i t
  A′-l i t rewrite splitAt-↑ˡ m t (N.suc p) = refl

  A′-r : ∀ i r → A′ i (m ↑ʳ r) ≈ 0#
  A′-r i r rewrite splitAt-↑ʳ m (N.suc p) r = refl

  D′-l : ∀ t j → D′ (t ↑ˡ N.suc p) j ≈ Dm t j
  D′-l t j rewrite splitAt-↑ˡ m t (N.suc p) = refl

  prod : ∀ i j → (A′ · D′) i j ≈ (A · Dm) i j
  prod i j = trans (sum-split m (N.suc p) _)
    (trans (+-cong (sum-cong-≋ {m} (λ t → *-cong (A′-l i t) (D′-l t j)))
                   (sum-zero-r i j))
           (+-identityʳ _))
    where
    sum-zero-r : ∀ i j → sum {N.suc p} (λ r → A′ i (m ↑ʳ r) * D′ (m ↑ʳ r) j) ≈ 0#
    sum-zero-r i j = trans (sum-cong-≋ {N.suc p} {λ r → A′ i (m ↑ʳ r) * D′ (m ↑ʳ r) j} {λ _ → 0#} (λ r → trans (*-congʳ (A′-r i r)) (zeroˡ _))) (sum-zero (N.suc p))

  prod-I : ∀ i j → (A′ · D′) i j ≈ I i j
  prod-I i j = trans (prod i j) (h i j)

  det-A′ : det A′ ≈ 0#
  det-A′ = det-zero-column A′ (m ↑ʳ F.zero) (λ i → A′-r i F.zero)

------------------------------------------------------------------------
-- Reflection

private
  I-idem : ∀ {n} (a b : Fin n) → I a b * (I a b * 1#) ≈ I a b
  I-idem F.zero F.zero = trans (*-identityˡ _) (*-identityˡ _)
  I-idem F.zero (F.suc b) = zeroˡ _
  I-idem (F.suc a) F.zero = zeroˡ _
  I-idem (F.suc a) (F.suc b) = I-idem a b

-- Restriction ⟨m⟩ ≥ ⟨n⟩ factors Iₙ as A·D.
factor : ∀ {m n} → Restricts (tensor (PT m)) (tensor (PT n)) →
  ∃ λ (A : Matrix n m) → ∃ λ (Dm : Matrix m n) → ∀ i j → (A · Dm) i j ≈ I i j
factor {m} {n} (restricts (A ∷ (B ∷ (C ∷ []))) w) = A , (λ s j → B j s * C j s) , λ i j →
  trans (sum-cong-≋ {m} (λ s → *-congˡ (*-congˡ (sym (*-identityʳ _)))))
    (trans (sym (act-PT A B C i j j))
      (trans (w (i , j , j , tt)) (trans (ent i j j) (I-idem i j))))

no-factor′ : ∀ m n p → n P.≡ m N.+ N.suc p → (A : Matrix n m) (Dm : Matrix m n) →
  (∀ i j → (A · Dm) i j ≈ I i j) → ⊥
no-factor′ m n p P.refl = no-factor m p

-- Restriction ⟨m⟩ ≥ ⟨n⟩ gives n ≤ m.
reflect : ∀ {m n} → Restricts (tensor (PT m)) (tensor (PT n)) → n ≤ m
reflect {m} {n} r with n ≤? m
... | yes n≤m = n≤m
... | no ¬n≤m with factor r | m≤n⇒∃[o]m+o≡n (≰⇒> ¬n≤m)
...   | A , Dm , h | o , eq = ⊥-elim (no-factor′ m n o (P.trans (P.sym eq) (P.sym (+-suc m o))) A Dm h)
