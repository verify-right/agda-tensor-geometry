{-# OPTIONS --safe --without-K #-}
-- Two-sector cleaning identity for CSS codes over 𝔽_q, and the erasure criterion it gives.
-- H_X : a × n, H_Z : b × n with H_X·H_Zᵀ = 0, and n = e + o split into an erased block E (first e coordinates)
-- and its complement Ē. With `LinearAlgebra.LogicalSupport.Certificate` (agda-linear-algebra):
--   ℓ_X(E): X-type logical operators supported on E (cycles of H_Zᵀ on E modulo H_X-boundaries on E);
--   ℓ_Z(Ē): Z-type logical operators supported on Ē (same certificate with the roles of H_X, H_Z swapped and the
--            columns reordered so that Ē comes first).
-- `cleaning`: ℓ_X(E) + ℓ_Z(Ē) + rank H_X + rank H_Z = n, i.e. ℓ_X(E) + ℓ_Z(Ē) = k, the number of logical qudits.
-- Its two sector laws are `support-rank-law`; the cross terms cancel because the restricted check matrix of one
-- sector is the transposed outside stabilizer matrix of the other (`rank-transpose`, `reindex-rank`).
-- `erasure-criterion`: no X-logical is supported on E iff all k Z-logicals can be supported on Ē.
-- Reference: S. Bravyi, B. Terhal, "A no-go theorem for a two-dimensional self-correcting quantum memory based on
-- stabilizer codes", New J. Phys. 11 (2009) 043029 (the cleaning lemma, stated there for qubit stabilizer codes; lemma number not checked).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module QEC.CSSCleaning {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Base using (_+_; _≤_)
open import Data.Nat.Properties using (≤-antisym; +-cancelʳ-≡)
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.Fin.Base using (_↑ˡ_; _↑ʳ_; splitAt)
open import Data.Fin.Properties using (_≟_; splitAt-↑ˡ; splitAt-↑ʳ; join-splitAt)
open import Data.Sum.Base using (inj₁; inj₂; [_,_])
open import Data.Product.Base using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂; subst)
open import Algebra.Bundles using (CommutativeRing)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; Row; Field; dot; module Solve)
open CommutativeRing Field using (0#) renaming (_+_ to _⊞_; +-comm to ⊞-comm)
open import Freyd.Cokernel (CommutativeRing.semiring Field) using (sum-split)
open import Algebra.Properties.CommutativeMonoid.Sum (CommutativeRing.+-commutativeMonoid Field) using (sum-cong-≋)
open import LinearAlgebra.ImageCount isField inverse nontrivial using (_∙_; module Product)
open import LinearAlgebra.TensorKernel isField inverse nontrivial using (_≈_; Id-right)
open import LinearAlgebra.RankTranspose isField inverse nontrivial using (Id; _ᵀ; dot-sym; rank-transpose)
open import LinearAlgebra.RankPreimage isField inverse nontrivial using (rank-cong)
import LinearAlgebra.LogicalSupport isField inverse nontrivial as LS

------------------------------------------------------------------------
-- Column reindexing preserves rank.

reindex-≤ : ∀ {m n k} (M : Matrix m n) (π : Fin k → Fin n) → Solve.rank (λ i j → M i (π j)) ≤ Solve.rank M
reindex-≤ {n = n} M π = subst (_≤ Solve.rank M) (rank-cong P-eq) (Product.rank-productʳ M P)
  where
  P : Matrix n _
  P l j = Id n l (π j)
  P-eq : (M ∙ P) ≈ (λ i j → M i (π j))
  P-eq i j = Id-right M i (π j)

reindex-rank : ∀ {m n k} (M : Matrix m n) (π : Fin k → Fin n) (ρ : Fin n → Fin k) → (∀ j → π (ρ j) ≡ j) →
  Solve.rank (λ i j → M i (π j)) ≡ Solve.rank M
reindex-rank M π ρ πρ = ≤-antisym (reindex-≤ M π)
  (subst (_≤ _) (rank-cong (λ i j → cong (M i) (πρ j))) (reindex-≤ (λ i j → M i (π j)) ρ))

------------------------------------------------------------------------
-- Swapping the two column blocks.

module _ (e o : ℕ) where
  swap : Fin (o + e) → Fin (e + o)
  swap k = [ (e ↑ʳ_) , (_↑ˡ o) ] (splitAt o k)
  unswap : Fin (e + o) → Fin (o + e)
  unswap k = [ (o ↑ʳ_) , (_↑ˡ e) ] (splitAt e k)

  swap-left : ∀ i → swap (i ↑ˡ e) ≡ e ↑ʳ i
  swap-left i = cong [ (e ↑ʳ_) , (_↑ˡ o) ] (splitAt-↑ˡ o i e)
  swap-right : ∀ j → swap (o ↑ʳ j) ≡ j ↑ˡ o
  swap-right j = cong [ (e ↑ʳ_) , (_↑ˡ o) ] (splitAt-↑ʳ o e j)

  swap-unswap : ∀ k → swap (unswap k) ≡ k
  swap-unswap k with splitAt e k in eq
  ... | inj₁ l = trans (swap-right l) (trans (cong [ (_↑ˡ o) , (e ↑ʳ_) ] (sym eq)) (join-splitAt e o k))
  ... | inj₂ l = trans (swap-left l) (trans (cong [ (_↑ˡ o) , (e ↑ʳ_) ] (sym eq)) (join-splitAt e o k))

  dot-swap : (u v : Row (e + o)) → dot (λ k → u (swap k)) (λ k → v (swap k)) ≡ dot u v
  dot-swap u v = trans (sum-split o e _)
    (trans (cong₂ _⊞_ (sum-cong-≋ (λ i → cong₂ _⊗_ (cong u (swap-left i)) (cong v (swap-left i))))
                      (sum-cong-≋ (λ j → cong₂ _⊗_ (cong u (swap-right j)) (cong v (swap-right j)))))
    (trans (⊞-comm _ _) (sym (sum-split e o _))))

------------------------------------------------------------------------
-- The two sectors.

module CSS {a b e o : ℕ} (HX : Matrix a (e + o)) (HZ : Matrix b (e + o))
  (orthogonal : ∀ i j → dot (HX i) (HZ j) ≡ 0#) where

  private
    dX : Matrix (e + o) b
    dX k j = HZ j k
    chainX : ∀ i j → (HX ∙ dX) i j ≡ 0#
    chainX = orthogonal

    dZ : Matrix (o + e) a
    dZ k j = HX j (swap e o k)
    BZ : Matrix b (o + e)
    BZ i k = HZ i (swap e o k)
    chainZ : ∀ i j → (BZ ∙ dZ) i j ≡ 0#
    chainZ i j = trans (dot-swap e o (HZ i) (HX j)) (trans (dot-sym (HZ i) (HX j)) (orthogonal j i))

  module X = LS.Certificate {e} {o} dX HX chainX
  module Z = LS.Certificate {o} {e} dZ BZ chainZ

  private
    rank-BZ : Solve.rank BZ ≡ Solve.rank HZ
    rank-BZ = reindex-rank HZ (swap e o) (unswap e o) (swap-unswap e o)

    -- Z's restricted checks are the transpose of X's outside stabilizers, and vice versa.
    cross₁ : Solve.rank Z.restrictedBoundary ≡ Solve.rank X.outsideBoundaries
    cross₁ = trans (rank-cong (λ i j → cong (HX j) (swap-left e o i))) (rank-transpose X.outsideBoundaries)
    cross₂ : Solve.rank Z.outsideBoundaries ≡ Solve.rank X.restrictedBoundary
    cross₂ = trans (rank-cong (λ i j → cong (HZ i) (swap-right e o j))) (rank-transpose X.restrictedBoundary)

    arith : ∀ lx ly ix ox hx hz → (lx + ix) + hx ≡ e + ox → (ly + ox) + hz ≡ o + ix →
      ((lx + ly) + (hx + hz)) + (ix + ox) ≡ (e + o) + (ix + ox)
    arith lx ly ix ox hx hz p q = trans (shuffle lx ly ix ox hx hz) (trans (cong₂ _+_ p q) (shuffle₂ e o ox ix))
      where
      shuffle : ∀ lx ly ix ox hx hz → ((lx + ly) + (hx + hz)) + (ix + ox) ≡ ((lx + ix) + hx) + ((ly + ox) + hz)
      shuffle = solve-∀
      shuffle₂ : ∀ e o ox ix → (e + ox) + (o + ix) ≡ (e + o) + (ix + ox)
      shuffle₂ = solve-∀

  cleaning : (X.logicalDimension + Z.logicalDimension) + (Solve.rank HX + Solve.rank HZ) ≡ e + o
  cleaning = +-cancelʳ-≡ (Solve.rank X.restrictedBoundary + Solve.rank X.outsideBoundaries) _ _
    (arith X.logicalDimension Z.logicalDimension _ _ (Solve.rank HX) (Solve.rank HZ) X.support-rank-law
      (subst₃ Z.support-rank-law))
    where
    subst₃ : (Z.logicalDimension + Solve.rank Z.restrictedBoundary) + Solve.rank BZ ≡ o + Solve.rank Z.outsideBoundaries →
      (Z.logicalDimension + Solve.rank X.outsideBoundaries) + Solve.rank HZ ≡ o + Solve.rank X.restrictedBoundary
    subst₃ h = trans (cong₂ _+_ (cong (Z.logicalDimension +_) (sym cross₁)) (sym rank-BZ)) (trans h (cong (o +_) cross₂))

  -- k = n − rank H_X − rank H_Z, stated subtraction-free.
  erasure-criterion : ∀ k → k + (Solve.rank HX + Solve.rank HZ) ≡ e + o →
    (X.logicalDimension ≡ 0 → Z.logicalDimension ≡ k) × (Z.logicalDimension ≡ k → X.logicalDimension ≡ 0)
  erasure-criterion k hk = to , from
    where

    base : X.logicalDimension + Z.logicalDimension ≡ k
    base = +-cancelʳ-≡ (Solve.rank HX + Solve.rank HZ) _ _ (trans cleaning (sym hk))
    to : X.logicalDimension ≡ 0 → Z.logicalDimension ≡ k
    to h = trans (sym (cong (_+ Z.logicalDimension) h)) base
    from : Z.logicalDimension ≡ k → X.logicalDimension ≡ 0
    from h = Data.Nat.Properties.+-cancelʳ-≡ k _ _ (trans (cong (X.logicalDimension +_) (sym h)) base)
      where import Data.Nat.Properties
