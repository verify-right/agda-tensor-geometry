{-# OPTIONS --safe --without-K #-}
-- A Smith form is a matrix with scaled unit rows: its Rk = `rk` nonzero pivots are the scaled rows.
--
-- By `Algebra.SmithEntries.smith-entry`, D i j = dᵢ·[i = j] with dᵢ = `factor`, zero from the rank on.
-- So D is presented by `Algebra.MonomialMinors.Monomial` with ι = κ = inclusion of Fin (rk s), scalars dᵢ, C = [i = j].
-- The t-orders of the scalars are the `σ` of the Smith form (`σ-valuation`).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Relation.Binary.Definitions using (DecidableEquality)
module Algebra.SpecializationProfile.SmithMonomial {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (_≟_ : DecidableEquality A)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (1≢0 : 𝟙 ≢ 𝟘)
  where

open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Polynomial.Base isField using (polyRing)
open import Algebra.SpecializationProfile isField _≟_ inverse 1≢0
open import Algebra.MonomialMinors polyRing T using (Monomial; w; I-self; I-other)
open import Algebra.SmithEntries polyRing using (smith-entry) renaming (δ to δ₀)
open import Algebra.SmithDivisors polyRing using (factor)
import Algebra.SmithShape polyRing as S
open S using (Smith)
open import Matrix.Base (CommutativeRing.semiring polyRing) using (Matrix; I)
open import Data.Nat.Base as ℕ using (ℕ; suc; _≤_; _<_)
import Data.Nat.Properties as ℕP
open import Data.Fin.Base as Fin using (Fin; toℕ; inject≤; fromℕ<)
import Data.Fin.Properties as FP
open import Data.Bool.Base using (if_then_else_)
open import Relation.Nullary.Decidable using (does; yes; no; Dec)
open import Relation.Nullary using (¬_)
open import Data.Empty using (⊥-elim)
import Relation.Binary.PropositionalEquality as P

open CommutativeRing polyRing using (_≈_; 0#; 1#; _*_; refl; sym; trans; reflexive; *-congʳ; *-congˡ; zeroˡ; zeroʳ)

-- Pivots from the rank on vanish.
factor-beyond : ∀ {m n} {B : Matrix m n} (s : Smith B) i → rk s ≤ i → factor s i ≈ 0#
factor-beyond (S.pivot _ _ _ _ _ s) (suc i) (ℕ.s≤s le) = factor-beyond s i le
factor-beyond (S.no-rows _) _ _ = refl
factor-beyond (S.no-cols _) _ _ = refl
factor-beyond (S.zeros _ _) _ _ = refl

-- The unit matrix of `smith-entry` restricted to the pivots is I.
if-yes : ∀ {P : Set} (d : Dec P) → P → (if does d then 1# else 0#) P.≡ 1#
if-yes (yes _) _ = P.refl
if-yes (no ¬p) p = ⊥-elim (¬p p)

if-no : ∀ {P : Set} (d : Dec P) → ¬ P → (if does d then 1# else 0#) P.≡ 0#
if-no (yes p) ¬p = ⊥-elim (¬p p)
if-no (no _) _ = P.refl

δ-I : ∀ {k m n} (f : Fin k → Fin m) (g : Fin k → Fin n) (a b : Fin k) →
  toℕ (f a) P.≡ toℕ a → toℕ (g b) P.≡ toℕ b → δ₀ (f a) (g b) ≈ I a b
δ-I f g a b fa gb with a FP.≟ b
... | yes P.refl = reflexive (P.trans (if-yes (toℕ (f a) ℕP.≟ toℕ (g a)) (P.trans fa (P.sym gb))) (P.sym (I-self a)))
... | no ne = reflexive (P.trans (if-no (toℕ (f a) ℕP.≟ toℕ (g b)) (λ eq → ne (FP.toℕ-injective (P.trans (P.sym fa) (P.trans eq gb)))))
    (P.sym (I-other ne)))

smith-monomial : ∀ {m n} {D : Matrix m n} (s : Smith D) → Monomial D (rk s)
smith-monomial {m} {n} {D} s = record
  { ι = ι ; κ = κ ; s = λ a → factor s (toℕ a) ; s-nz = λ a → factor-nz s (toℕ a) (FP.toℕ<n a)
  ; C = λ a v → δ₀ (ι a) v
  ; row = row ; diag = λ a b → δ-I ι κ a b (FP.toℕ-inject≤ a (rk≤rows s)) (FP.toℕ-inject≤ b (rk≤cols s))
  ; outside = outside }
  where
  ι : Fin (rk s) → Fin m
  ι a = inject≤ a (rk≤rows s)
  κ : Fin (rk s) → Fin n
  κ a = inject≤ a (rk≤cols s)
  row : ∀ a v → D (ι a) v ≈ factor s (toℕ a) * δ₀ (ι a) v
  row a v = trans (smith-entry s (ι a) v) (*-congʳ (reflexive (P.cong (factor s) (FP.toℕ-inject≤ a (rk≤rows s)))))
  outside : ∀ r → (∀ a → ι a P.≢ r) → ∀ v → D r v ≈ 0#
  outside r ne v with toℕ r ℕP.<? rk s
  ... | yes lt = ⊥-elim (ne (fromℕ< lt) (FP.toℕ-injective (P.trans (FP.toℕ-inject≤ (fromℕ< lt) (rk≤rows s)) (FP.toℕ-fromℕ< lt))))
  ... | no ¬lt = trans (smith-entry s r v) (trans (*-congʳ (factor-beyond s (toℕ r) (ℕP.≮⇒≥ ¬lt))) (zeroˡ (δ₀ r v)))

-- The scalars have the t-orders σ of the Smith form.
smith-orders : ∀ {m n} {D : Matrix m n} (s : Smith D) a → w (smith-monomial s) a P.≡ σ s (toℕ a)
smith-orders s a = P.sym (σ-valuation s (toℕ a) (FP.toℕ<n a))
