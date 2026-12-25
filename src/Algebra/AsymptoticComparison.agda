{-# OPTIONS --safe --without-K #-}
-- Strassen's asymptotic comparison a ≲ᵃ b: aⁿ ≲ f(n)·bⁿ for n ≥ 1 with f subexponential
-- (Strassen 1988, "The asymptotic spectrum of tensors", §2; Lean:
-- PaperLib/Algebra/Semiring/AsymptoticSpectrum.lean).  Constructive part only: reflexivity and
-- transitivity (witnesses compose by pointwise product, using Algebra.SubexponentialSequence),
-- over any semiring preorder compatible with multiplication.
module Algebra.AsymptoticComparison where

open import Algebra.Bundles using (CommutativeSemiring)
open import Algebra.StrassenPreorder using (natCast; pow)
open import Algebra.SubexponentialSequence
open import Level using (_⊔_)
open import Relation.Binary.Core using (Rel)
open import Relation.Binary.Structures using (IsPreorder)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Product.Base using (_×_; _,_; Σ; proj₁; proj₂)

module _ {c ℓ} (R : CommutativeSemiring c ℓ) where
  open CommutativeSemiring R
  private
    nat = natCast R
  open import Relation.Binary.Reasoning.Setoid setoid

  natCast-+ : ∀ m n → nat (m ℕ.+ n) ≈ (nat m + nat n)
  natCast-+ zero n = sym (+-identityˡ (nat n))
  natCast-+ (suc m) n = trans (+-cong refl (natCast-+ m n)) (sym (+-assoc 1# (nat m) (nat n)))

  natCast-* : ∀ m n → nat (m ℕ.* n) ≈ (nat m * nat n)
  natCast-* zero n = sym (zeroˡ (nat n))
  natCast-* (suc m) n = begin
    nat (n ℕ.+ m ℕ.* n)          ≈⟨ natCast-+ n (m ℕ.* n) ⟩
    nat n + nat (m ℕ.* n)        ≈⟨ +-cong refl (natCast-* m n) ⟩
    nat n + nat m * nat n        ≈⟨ +-cong (sym (*-identityˡ (nat n))) refl ⟩
    1# * nat n + nat m * nat n   ≈⟨ sym (distribʳ (nat n) 1# (nat m)) ⟩
    (1# + nat m) * nat n         ∎

module _ {c ℓ ℓ′} (R : CommutativeSemiring c ℓ) {_≲_ : Rel (CommutativeSemiring.Carrier R) ℓ′}
         (pre : IsPreorder (CommutativeSemiring._≈_ R) _≲_)
         (mul-mono : ∀ {a b a′ b′} → a ≲ b → a′ ≲ b′ → (CommutativeSemiring._*_ R a a′) ≲ (CommutativeSemiring._*_ R b b′)) where
  open CommutativeSemiring R
  open IsPreorder pre using () renaming (refl to ≲-refl; trans to ≲-trans; reflexive to ≲-reflexive)
  private nat = natCast R ; p^ = pow R

  AsymptoticLe : Carrier → Carrier → Set ℓ′
  AsymptoticLe a b = Σ (ℕ → ℕ) λ f → Subexp f × (∀ n → 1 ℕ.≤ n → p^ a n ≲ (nat (f n) * p^ b n))

  asymptotic-refl : ∀ {a} → AsymptoticLe a a
  asymptotic-refl {a} = (λ _ → 1) , subexp-one , λ n _ →
    ≲-reflexive (sym (*-identityˡ' (p^ a n)))
    where
    *-identityˡ' : ∀ x → (nat 1 * x) ≈ x
    *-identityˡ' x = trans (*-congˡ' (+-identityʳ 1#)) (*-identityˡ x)
      where *-congˡ' : ∀ {u v} → u ≈ v → (u * x) ≈ (v * x)
            *-congˡ' p = *-cong p refl

  asymptotic-trans : ∀ {a b d} → AsymptoticLe a b → AsymptoticLe b d → AsymptoticLe a d
  asymptotic-trans {a} {b} {d} (f , sf , hf) (g , sg , hg) =
    (λ n → f n ℕ.* g n) , subexp-mul {f} {g} sf sg , λ n n≥1 →
    ≲-trans (hf n n≥1)
      (≲-trans (mul-mono ≲-refl (hg n n≥1))
        (≲-reflexive (trans (sym (*-assoc (nat (f n)) (nat (g n)) (p^ d n)))
                          (*-cong (sym (natCast-* R (f n) (g n))) refl))))

-- Lean IsGoodPreorder: a Strassen preorder containing the asymptotic comparison it induces.
module _ {c ℓ ℓ′} (R : CommutativeSemiring c ℓ) (_≲_ : Rel (CommutativeSemiring.Carrier R) ℓ′) where
  open import Algebra.StrassenPreorder using (IsStrassenPreorder)
  record IsGoodPreorder : Set (c ⊔ ℓ ⊔ ℓ′) where
    field isStrassen : IsStrassenPreorder R _≲_
    open IsStrassenPreorder isStrassen public
    field of-asymptoticLe : ∀ {a b} → AsymptoticLe R isPreorder mul-mono a b → a ≲ b

  -- Every Strassen preorder has transitive asymptotic comparison.
  module _ (S : IsStrassenPreorder R _≲_) where
    open IsStrassenPreorder S
    asymptotic-trans′ : ∀ {a b d} → AsymptoticLe R isPreorder mul-mono a b → AsymptoticLe R isPreorder mul-mono b d
                      → AsymptoticLe R isPreorder mul-mono a d
    asymptotic-trans′ = asymptotic-trans R isPreorder mul-mono
