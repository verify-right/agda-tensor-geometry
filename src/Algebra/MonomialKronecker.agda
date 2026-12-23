{-# OPTIONS --safe --without-K #-}
-- The Kronecker product of matrices presented by scaled unit rows is presented by scaled unit rows.
--
-- If A : m × n has Rk_A scaled rows and B : p × q has Rk_B, then A ⊗ B has Rk_A · Rk_B: the rows ι a ⊗ ι b with scalar
-- sₐ·sᵦ, which is nonzero since the ring is a domain (the uniformizer is prime). Row-scaled unit rows tensor to
-- row-scaled unit rows: (sₐCₐ) ⊗ (sᵦCᵦ) = (sₐsᵦ)(Cₐ ⊗ Cᵦ), and Cₐ ⊗ Cᵦ has the unit entries at κ a ⊗ κ b.
-- Index convention: Fin (m * p) ≅ Fin m × Fin p by `combine`/`remQuot` (`Matrix.Kronecker`).
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.UniformizerValuation using (Uniformizer)
module Algebra.MonomialKronecker {c ℓ} (R : CommutativeRing c ℓ) (U : Uniformizer R) where

open CommutativeRing R hiding (zero)
open import Algebra.MonomialMinors R U using (Monomial)
open import Algebra.UniformizerValuation R using (*-nz)
open import Matrix.Base semiring using (Matrix; I)
open import Matrix.Kronecker commutativeSemiring using (_⊗_; entry; by-pairs; I-combine)
open import Level
open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Fin.Base as Fin using (Fin; combine; remQuot)
import Data.Fin.Properties as FP
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬_; yes; no)
import Relation.Binary.PropositionalEquality as P
open P using (_≡_; _≢_)
open import Relation.Binary.Reasoning.Setoid setoid

private
  swap-middle : ∀ a b c d → (a * b) * (c * d) ≈ (a * c) * (b * d)
  swap-middle a b c d = begin
    (a * b) * (c * d)  ≈⟨ *-assoc a b _ ⟩
    a * (b * (c * d))  ≈⟨ *-cong refl (*-assoc b c d) ⟨
    a * ((b * c) * d)  ≈⟨ *-cong refl (*-cong (*-comm b c) refl) ⟩
    a * ((c * b) * d)  ≈⟨ *-cong refl (*-assoc c b d) ⟩
    a * (c * (b * d))  ≈⟨ *-assoc a c _ ⟨
    (a * c) * (b * d)  ∎

module _ {m n p q RA RB} {A : Matrix m n} {B : Matrix p q} (MA : Monomial A RA) (MB : Monomial B RB) where
  private
    module MA = Monomial MA
    module MB = Monomial MB

  -- A scaled row of A ⊗ B is a pair of scaled rows.
  index : Fin (RA ℕ.* RB) → Fin RA × Fin RB
  index x = remQuot {RA} RB x

  kron-monomial : Monomial (A ⊗ B) (RA ℕ.* RB)
  kron-monomial = record
    { ι = λ x → combine (MA.ι (proj₁ (index x))) (MB.ι (proj₂ (index x)))
    ; κ = λ x → combine (MA.κ (proj₁ (index x))) (MB.κ (proj₂ (index x)))
    ; s = λ x → MA.s (proj₁ (index x)) * MB.s (proj₂ (index x))
    ; s-nz = λ x → *-nz U (MA.s-nz (proj₁ (index x))) (MB.s-nz (proj₂ (index x)))
    ; C = MA.C ⊗ MB.C
    ; row = row
    ; diag = diag
    ; outside = outside
    }
    where
    cases : ∀ {k l lv} (P′ : Fin (k ℕ.* l) → Set lv) → (∀ a b → P′ (combine a b)) → ∀ x → P′ x
    cases {k} {l} P′ h x = P.subst P′ (FP.combine-remQuot {k} l x) (h (proj₁ (remQuot {k} l x)) (proj₂ (remQuot {k} l x)))

    at-index : ∀ a b (Q : Fin RA × Fin RB → Set ℓ) → Q (a , b) → Q (index (combine a b))
    at-index a b Q = P.subst Q (P.sym (FP.remQuot-combine {RA} {RB} a b))

    row : ∀ x v → (A ⊗ B) (combine (MA.ι (proj₁ (index x))) (MB.ι (proj₂ (index x)))) v ≈
      (MA.s (proj₁ (index x)) * MB.s (proj₂ (index x))) * (MA.C ⊗ MB.C) x v
    row = cases _ λ a b → cases _ λ c d → helper a b c d
      where
      helper : ∀ a b c d → (A ⊗ B) (combine (MA.ι (proj₁ (index (combine a b)))) (MB.ι (proj₂ (index (combine a b))))) (combine c d) ≈
        (MA.s (proj₁ (index (combine a b))) * MB.s (proj₂ (index (combine a b)))) * (MA.C ⊗ MB.C) (combine a b) (combine c d)
      helper a b c d = at-index a b (λ z → (A ⊗ B) (combine (MA.ι (proj₁ z)) (MB.ι (proj₂ z))) (combine c d) ≈
        (MA.s (proj₁ z) * MB.s (proj₂ z)) * (MA.C ⊗ MB.C) (combine a b) (combine c d)) core
        where
        core : (A ⊗ B) (combine (MA.ι a) (MB.ι b)) (combine c d) ≈ (MA.s a * MB.s b) * (MA.C ⊗ MB.C) (combine a b) (combine c d)
        core = begin
          (A ⊗ B) (combine (MA.ι a) (MB.ι b)) (combine c d) ≡⟨ entry A B (MA.ι a) c (MB.ι b) d ⟩
          A (MA.ι a) c * B (MB.ι b) d ≈⟨ *-cong (MA.row a c) (MB.row b d) ⟩
          (MA.s a * MA.C a c) * (MB.s b * MB.C b d) ≈⟨ swap-middle _ _ _ _ ⟩
          (MA.s a * MB.s b) * (MA.C a c * MB.C b d) ≈⟨ *-congˡ (reflexive (P.sym (entry MA.C MB.C a c b d))) ⟩
          (MA.s a * MB.s b) * (MA.C ⊗ MB.C) (combine a b) (combine c d) ∎

    diag : ∀ x y → (MA.C ⊗ MB.C) x (combine (MA.κ (proj₁ (index y))) (MB.κ (proj₂ (index y)))) ≈ I x y
    diag = cases _ λ a b → cases _ λ a′ b′ → helper a b a′ b′
      where
      helper : ∀ a b a′ b′ → (MA.C ⊗ MB.C) (combine a b) (combine (MA.κ (proj₁ (index (combine a′ b′)))) (MB.κ (proj₂ (index (combine a′ b′))))) ≈
        I (combine a b) (combine a′ b′)
      helper a b a′ b′ = at-index a′ b′ (λ z → (MA.C ⊗ MB.C) (combine a b) (combine (MA.κ (proj₁ z)) (MB.κ (proj₂ z))) ≈ I (combine a b) (combine a′ b′)) core
        where
        core : (MA.C ⊗ MB.C) (combine a b) (combine (MA.κ a′) (MB.κ b′)) ≈ I (combine a b) (combine a′ b′)
        core = begin
          (MA.C ⊗ MB.C) (combine a b) (combine (MA.κ a′) (MB.κ b′)) ≡⟨ entry MA.C MB.C a (MA.κ a′) b (MB.κ b′) ⟩
          MA.C a (MA.κ a′) * MB.C b (MB.κ b′) ≈⟨ *-cong (MA.diag a a′) (MB.diag b b′) ⟩
          I a a′ * I b b′ ≈⟨ sym (I-combine a a′ b b′) ⟩
          I (combine a b) (combine a′ b′) ∎

    outside : ∀ r → (∀ x → combine (MA.ι (proj₁ (index x))) (MB.ι (proj₂ (index x))) ≢ r) → ∀ v → (A ⊗ B) r v ≈ 0#
    outside = cases _ λ i k → cases′ i k
      where
      cases′ : ∀ i k → (∀ x → combine (MA.ι (proj₁ (index x))) (MB.ι (proj₂ (index x))) ≢ combine i k) → ∀ v → (A ⊗ B) (combine i k) v ≈ 0#
      cases′ i k ne = cases _ λ c d → go (FP.any? (λ a → MA.ι a FP.≟ i)) (FP.any? (λ b → MB.ι b FP.≟ k)) c d
        where
        go : _ → _ → ∀ c d → (A ⊗ B) (combine i k) (combine c d) ≈ 0#
        go (no ¬a) _ c d = trans (reflexive (entry A B i c k d)) (trans (*-congʳ (MA.outside i (λ a eq → ¬a (a , eq)) c)) (zeroˡ _))
        go (yes _) (no ¬b) c d = trans (reflexive (entry A B i c k d)) (trans (*-congˡ (MB.outside k (λ b eq → ¬b (b , eq)) d)) (zeroʳ _))
        go (yes (a , eqa)) (yes (b , eqb)) c d = ⊥-elim (ne (combine a b)
          (P.subst (λ z → combine (MA.ι (proj₁ z)) (MB.ι (proj₂ z)) ≡ combine i k) (P.sym (FP.remQuot-combine {RA} {RB} a b))
            (P.cong₂ combine eqa eqb)))
