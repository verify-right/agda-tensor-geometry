{-# OPTIONS --safe --without-K #-}
-- The splitting defect of an element across two complementary elements.
--
-- In a lattice with a bottom ⊥ and a modular ℕ-valuation ρ, let A, B satisfy A ∧ B ≤ ⊥ (complementary pieces; the join
-- is not used). For S put U = S ∧ A, V = S ∧ B. Then U ∧ V ≈ ⊥, so modularity gives ρ(U ∨ V) + ρ ⊥ = ρ U + ρ V, and
-- U ∨ V ≤ S. Hence
--     ρ S + ρ ⊥ = ρ(S∧A) + ρ(S∧B) + δ(S),   δ(S) = ρ S ∸ ρ(U ∨ V) ≥ 0           (`defect-equation`)
-- with δ(S) = ρ S + ρ ⊥ − ρ(S∧A) − ρ(S∧B). If ρ is strict (ρ x = ρ y and x ≤ y imply x ≈ y), then
--     δ(S) = 0  iff  S ≈ (S∧A) ∨ (S∧B),                                      (`split⇔defect-zero`)
-- i.e. iff S splits across A and B. In a subspace lattice, δ(S) is the dimension of S modulo its two projections' sum.
-- Source: RationalAbc/LocalEstimate/FiltrationOpposition.lean (alpoge-lean-deobfuscated), finite counterpart.
open import Relation.Binary.Lattice.Bundles using (Lattice)
module Lattice.Splitting {c ℓ₁ ℓ₂} (L : Lattice c ℓ₁ ℓ₂) where

open Lattice L renaming (Carrier to A)
open import Data.Nat.Base as ℕ using (ℕ; _+_; _∸_) renaming (_≤_ to _≤ₙ_)
import Data.Nat.Properties as NP
open import Data.Product.Base using (_×_; _,_)
open import Relation.Binary.PropositionalEquality as PE using (_≡_)
open import Lattice.Valued L using (Valuation; Strict; module Valuation)

module _ (V : Valuation) (⊥ : A) (bot : ∀ x → ⊥ ≤ x) (a b : A) (disjoint : (a ∧ b) ≤ ⊥) (s : A) where
  open Valuation V

  U V′ : A
  U = s ∧ a
  V′ = s ∧ b

  U∨V≤s : (U ∨ V′) ≤ s
  U∨V≤s = ∨-least (x∧y≤x s a) (x∧y≤x s b)

  U∧V≤⊥ : (U ∧ V′) ≤ ⊥
  U∧V≤⊥ = trans (∧-greatest (trans (x∧y≤x U V′) (x∧y≤y s a)) (trans (x∧y≤y U V′) (x∧y≤y s b))) disjoint

  val-U∧V : val (U ∧ V′) ≡ val ⊥
  val-U∧V = NP.≤-antisym (val-mono U∧V≤⊥) (val-mono (bot _))

  defect : ℕ
  defect = val s ∸ val (U ∨ V′)

  defect-equation : val s + val ⊥ ≡ val (s ∧ a) + val (s ∧ b) + defect
  defect-equation = PE.trans (PE.cong₂ _+_ (PE.sym (NP.m∸n+n≡m (val-mono U∨V≤s))) (PE.sym val-U∧V))
    (PE.trans (NP.+-assoc defect (val (U ∨ V′)) (val (U ∧ V′)))
      (PE.trans (PE.cong (λ t → defect + t) (modular U V′)) (NP.+-comm defect (val U + val V′))))

  module _ (strict : Strict V) where
    split⇒defect-zero : s ≈ (U ∨ V′) → defect ≡ 0
    split⇒defect-zero e = PE.trans (PE.cong (λ t → t ∸ val (U ∨ V′)) (NP.≤-antisym (val-mono (reflexive e)) (val-mono U∨V≤s)))
      (NP.n∸n≡0 (val (U ∨ V′)))

    defect-zero⇒split : defect ≡ 0 → s ≈ (U ∨ V′)
    defect-zero⇒split z = Eq.sym (strict U∨V≤s (NP.≤-antisym (val-mono U∨V≤s) (NP.m∸n≡0⇒m≤n z)))

    split⇔defect-zero : (s ≈ (U ∨ V′) → defect ≡ 0) × (defect ≡ 0 → s ≈ (U ∨ V′))
    split⇔defect-zero = split⇒defect-zero , defect-zero⇒split
