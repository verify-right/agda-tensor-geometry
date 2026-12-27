{-# OPTIONS --safe --without-K #-}

-- The permutation module on tabloids.
--
-- M is the group of integer functions f on the tabloids Fin n → Fin ℓ that respect pointwise
-- equality; f r is the coordinate of f at the tabloid r.  A permutation acts by
-- (σ · f) r = f (r ∘ σ), and the vector of a tabloid s is δ s, with coordinate 1 at s and 0 at every
-- other tabloid, so that σ · δ s = δ (s ∘ σ⁻¹).  The tabloids of all shapes with at
-- most ℓ rows occur; the tabloids of shape λ span the submodule M^λ.
-- Reference: G. D. James, The Representation Theory of the Symmetric Groups, LNM 682
-- (1978), §4.

open import Data.Nat.Base using (ℕ)

module Arithmetic.TabloidModule (n ℓ : ℕ) where

open import Algebra.Bundles using (AbelianGroup)
open import Data.Empty using (⊥-elim)
open import Data.Fin.Base using (Fin)
import Data.Fin.Permutation as FP
open import Data.Integer.Base using (ℤ; +_; _+_; _*_; -_; -[1+_])
import Data.Integer.Properties as ZP
open import Data.Nat.Base using (zero; suc)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂)
open import Function.Bundles using (Inverse)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Relation.Nullary using (Dec; yes; no)

open import Arithmetic.PolytabloidTriangular using (_≈T_; _≈T?_; pick)
open import Arithmetic.SignedEndomorphismSum using (module Signed)
open import Arithmetic.SignedPermutationAction
open import Arithmetic.SignedPermutationList using (_≈ₛ_)
open import Arithmetic.SignedRepresentation
open import Arithmetic.TabloidDominance using (Tabloid)
open import Arithmetic.TorsionFreeCancellation using (TorsionFree)
open import Arithmetic.ZActionModule using (ZAction)

open SPerm

Vector : Set
Vector = Σ (Tabloid ℓ n → ℤ) (λ f → ∀ {r s} → r ≈T s → f r ≡ f s)

group : AbelianGroup _ _
group = record
  { Carrier = Vector
  ; _≈_     = λ f g → ∀ r → proj₁ f r ≡ proj₁ g r
  ; _∙_     = λ f g → (λ r → proj₁ f r + proj₁ g r) , λ e → cong₂ _+_ (proj₂ f e) (proj₂ g e)
  ; ε       = (λ _ → + 0) , λ _ → refl
  ; _⁻¹     = λ f → (λ r → - proj₁ f r) , λ e → cong -_ (proj₂ f e)
  ; isAbelianGroup = record
    { isGroup = record
      { isMonoid = record
        { isSemigroup = record
          { isMagma = record
            { isEquivalence = record
              { refl = λ r → refl ; sym = λ e r → sym (e r) ; trans = λ e e′ r → trans (e r) (e′ r) }
            ; ∙-cong = λ e e′ r → cong₂ _+_ (e r) (e′ r) }
          ; assoc = λ f g h r → ZP.+-assoc (proj₁ f r) (proj₁ g r) (proj₁ h r) }
        ; identity = (λ f r → ZP.+-identityˡ (proj₁ f r)) , (λ f r → ZP.+-identityʳ (proj₁ f r)) }
      ; inverse = (λ f r → ZP.+-inverseˡ (proj₁ f r)) , (λ f r → ZP.+-inverseʳ (proj₁ f r))
      ; ⁻¹-cong = λ e r → cong -_ (e r) }
    ; comm = λ f g r → ZP.+-comm (proj₁ f r) (proj₁ g r) } }

module _ where
  open Inverse

  tabloidModule : Representation n _ _
  tabloidModule = record
    { W      = group
    ; _·_    = λ σ f → (λ r → proj₁ f (λ x → r (to (π σ) x))) , λ e → proj₂ f (λ x → e (to (π σ) x))
    ; ·-cong = λ σ e r → e _
    ; ·-∙    = λ σ f g r → refl
    ; ·-resp = λ e f r → proj₂ f (λ x → cong r (_≈ₛ_.fun≈ e x))
    ; ·-∘    = λ p q f r → refl
    ; ·-id   = λ f r → refl }

------------------------------------------------------------------------
-- The vector of a tabloid

pick-cong : ∀ {P Q : Set} (d : Dec P) (d′ : Dec Q) → (P → Q) → (Q → P) → ∀ a → pick d a ≡ pick d′ a
pick-cong (yes _) (yes _) _ _ a = refl
pick-cong (no _)  (no _)  _ _ a = refl
pick-cong (yes p) (no ¬q) f _ a = ⊥-elim (¬q (f p))
pick-cong (no ¬p) (yes q) _ g a = ⊥-elim (¬p (g q))

δ : Tabloid ℓ n → Vector
δ s = (λ r → pick (s ≈T? r) (+ 1)) , λ {r} {r′} e →
  pick-cong (s ≈T? r) (s ≈T? r′) (λ p x → trans (p x) (e x)) (λ p x → trans (p x) (sym (e x))) (+ 1)

tabloidVectors : TabloidVectors tabloidModule ℓ
tabloidVectors = record
  { vec      = δ
  ; vec-cong = λ {s} {s′} e r → pick-cong (s ≈T? r) (s′ ≈T? r)
      (λ p x → trans (sym (e x)) (p x)) (λ p x → trans (e x) (p x)) (+ 1)
  ; act-vec  = λ σ s r → pick-cong (s ≈T? λ x → r (Inverse.to (π σ) x)) ((λ x → s (Inverse.from (π σ) x)) ≈T? r)
      (λ p x → trans (p (Inverse.from (π σ) x)) (cong r (FP.inverseʳ (π σ))))
      (λ p x → trans (cong s (sym (FP.inverseˡ (π σ)))) (p (Inverse.to (π σ) x)))
      (+ 1) }

------------------------------------------------------------------------
-- The module is torsion-free and carries the pointwise action of ℤ

scalars : ZAction group
scalars = record
  { _·_    = λ k f → (λ r → k * proj₁ f r) , λ e → cong (k *_) (proj₂ f e)
  ; ·-cong = λ k e r → cong (k *_) (e r)
  ; ·-dist = λ k f g r → ZP.*-distribˡ-+ k (proj₁ f r) (proj₁ g r)
  ; ·-zero = λ k r → ZP.*-zeroʳ k
  ; ·-mul  = λ k m f r → ZP.*-assoc k m (proj₁ f r)
  ; ·-one  = λ f r → ZP.*-identityˡ (proj₁ f r)
  ; ·-neg  = λ f r → ZP.-1*i≡-i (proj₁ f r) }

torsionFree-ℤ : TorsionFree ZP.+-0-abelianGroup
torsionFree-ℤ m i e = ZP.*-cancelˡ-≡ (+ suc m) i (+ 0) (trans (sym (rep-* (suc m))) (trans e (sym (ZP.*-zeroʳ (+ suc m)))))
  where
  open Signed ZP.+-0-abelianGroup using (rep)
  rep-* : ∀ k → rep k i ≡ + k * i
  rep-* zero    = sym (ZP.*-zeroˡ i)
  rep-* (suc k) = trans (cong (λ z → i + z) (rep-* k)) (sym (ZP.suc-* (+ k) i))

torsionFree : TorsionFree group
torsionFree m f e r = torsionFree-ℤ m (proj₁ f r) (trans (sym (rep-at (suc m))) (e r))
  where
  module R = Signed group
  module Z = Signed ZP.+-0-abelianGroup
  rep-at : ∀ k → proj₁ (R.rep k f) r ≡ Z.rep k (proj₁ f r)
  rep-at zero    = refl
  rep-at (suc k) = cong (λ z → proj₁ f r + z) (rep-at k)
