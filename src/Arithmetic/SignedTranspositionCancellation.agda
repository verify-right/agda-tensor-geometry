{-# OPTIONS --safe --without-K #-}

-- Signed sums over a set closed under right multiplication by a fixed odd endomorphism.
--
-- Let τ be a signed endomorphism of odd sign (a transposition) with τ v = v, and let the
-- index list be  Q ∪ Qτ = [ q , q∘τ | q ∈ Q ].  The terms sgn q · q v and
-- sgn (qτ) · (qτ) v = − sgn q · q v cancel in pairs, so  N v = Σ sgn p · p v = 0.
-- With v the class of a tabloid {c t} and τ ∈ S_{A∪B} swapping two entries of one row,
-- this is  N {c t} = 0  in the Garnir argument.
-- References: James, LNM 682, §7; Fulton, Young Tableaux, §7.4.

module Arithmetic.SignedTranspositionCancellation where

open import Algebra.Bundles using (AbelianGroup)
open import Data.Bool.Base using (Bool; true; false; _xor_; not)
open import Relation.Binary.PropositionalEquality as Eq using (_≡_)
open import Data.List.Base using (List; []; _∷_; concatMap)
open import Arithmetic.SignedEndomorphismSum using (module Signed)
import Algebra.Properties.Group as GroupProps

module _ {c ℓ} (V : AbelianGroup c ℓ) where
  open AbelianGroup V renaming (Carrier to M)
  open GroupProps group
  open Signed V
  open SEnd
  open import Relation.Binary.Reasoning.Setoid setoid

  sg-⁻¹ : ∀ b x → sg b (x ⁻¹) ≈ sg b x ⁻¹
  sg-⁻¹ false x = refl
  sg-⁻¹ true  x = refl

  -- the index list  Q ∪ Qτ
  _∪τ_ : List SEnd → SEnd → List SEnd
  Q ∪τ τ = concatMap (λ q → q ∷ (q ∘ τ) ∷ []) Q

  term-τ : ∀ q τ v → sgn τ ≡ true → fun τ v ≈ v → term (q ∘ τ) v ≈ term q v ⁻¹
  term-τ q τ v odd fix = begin
    sg (sgn q xor sgn τ) (fun q (fun τ v)) ≈⟨ sg-cong (sgn q xor sgn τ) (fun-cong q fix) ⟩
    sg (sgn q xor sgn τ) (fun q v)         ≈⟨ ≡-sg (sgn q xor sgn τ) (sgn q xor true) (cong (sgn q xor_) odd) _ ⟩
    sg (sgn q xor true) (fun q v)          ≈⟨ sg-xor (sgn q) true _ ⟩
    sg (sgn q) (fun q v ⁻¹)                ≈⟨ sg-⁻¹ (sgn q) _ ⟩
    sg (sgn q) (fun q v) ⁻¹                ∎
    where
    open import Relation.Binary.PropositionalEquality using (cong)
    ≡-sg : ∀ a b → a ≡ b → ∀ x → sg a x ≈ sg b x
    ≡-sg a .a Eq.refl x = refl

  -- N v = 0
  cancel-∪τ : ∀ Q τ v → sgn τ ≡ true → fun τ v ≈ v → signed-sum (Q ∪τ τ) v ≈ ε
  cancel-∪τ [] τ v odd fix = refl
  cancel-∪τ (q ∷ Q) τ v odd fix = begin
    term q v ∙ (term (q ∘ τ) v ∙ signed-sum (Q ∪τ τ) v)
      ≈⟨ ∙-cong refl (∙-cong (term-τ q τ v odd fix) (cancel-∪τ Q τ v odd fix)) ⟩
    term q v ∙ (term q v ⁻¹ ∙ ε)
      ≈⟨ ∙-cong refl (identityʳ _) ⟩
    term q v ∙ term q v ⁻¹
      ≈⟨ inverseʳ _ ⟩
    ε ∎
