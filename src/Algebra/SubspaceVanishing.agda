{-# OPTIONS --safe --without-K #-}
-- Theorem 4.2 over a finite field: for subspaces of Fⁿ presented by constraint matrices
-- (`Presentation.Subspace`, ker R), the arrangement homology vanishes in degrees ≥ max(1, dim X).
--
-- The codes are constraint matrices; meet stacks constraints (intersection is computed, not searched for);
-- the length is the dimension (nullity). The two `Coded` laws:
--   dim = 0 ⇒ ker R = 0  (kernel generators span; with no generators every kernel vector is 0);
--   ker R ⊆ ker S, or dim (R ∧ S) < dim R  (decidable inclusion `_≤?_`; otherwise strictness `strict`
--   rules out equal dimension).
-- `vanishing` is `Algebra.CodedVanishing.vanishing` for this instance.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Algebra.SubspaceVanishing {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → _⊗_ x y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) (n : ℕ) where

open import Algebra.Bundles using (AbelianGroup; CommutativeRing)
open import Data.Nat.Base as ℕ using (zero; suc; _≤_; _<_)
import Data.Nat.Properties as NP
open import Data.Fin.Properties using (_≟_)
open import Data.Product.Base using (Σ; _,_; _×_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂)
open import Level using (0ℓ)
import Algebra.Construct.Pointwise as PW
open import LinearAlgebra.Elimination isField _≟_ inverse using (Field; Matrix; Row; dot; dot-cong; dot-add; dot-scale; Kernel; module Solve)
import LinearAlgebra.KernelBasis isField inverse nontrivial as KB
open import LinearAlgebra.RankMono isField inverse nontrivial using (nullity-mono)
open import LinearAlgebra.TensorKernelNullity isField inverse nontrivial using (stack-top; stack-bottom; stack-kernel)
open import Presentation.Subspace isField inverse nontrivial n using (Sub; _∧_; _≤?_; dim; reverse)
import Algebra.DeletionComplex as DC
import Algebra.CodedVanishing as CV
import Algebra.GradedVanishing as GV

private module F = CommutativeRing Field

Fn : AbelianGroup _ _
Fn = PW.abelianGroup (Fin n) F.+-abelianGroup

private
  open import Algebra.Properties.Ring F.ring using (-1*x≈-x; -0#≈0#)
  import Data.Fin.Base as Fin
  import Algebra.Properties.CommutativeMonoid.Sum as Sum

  dot-comm : ∀ {k} (r x : Row k) → dot r x ≡ dot x r
  dot-comm {k} r x = Sum.sum-cong-≋ F.+-commutativeMonoid {k} (λ i → F.*-comm (r i) (x i))

  dot-0 : ∀ {k} (r : Row k) → dot r (λ _ → F.0#) ≡ F.0#
  dot-0 {zero} r = refl
  dot-0 {suc k} r = trans (cong₂ F._+_ (F.zeroʳ (r Fin.zero)) (dot-0 (λ i → r (Fin.suc i)))) (F.+-identityʳ F.0#)

  dot-+ : ∀ {k} (r x y : Row k) → dot r (λ i → x i F.+ y i) ≡ dot r x F.+ dot r y
  dot-+ r x y = trans (dot-comm r _) (trans (dot-add x y r) (cong₂ F._+_ (dot-comm x r) (dot-comm y r)))

  dot-neg : ∀ {k} (r x : Row k) → dot r (λ i → F.- x i) ≡ F.- dot r x
  dot-neg r x = trans (dot-cong r (λ i → sym (-1*x≈-x (x i))))
    (trans (dot-comm r _) (trans (dot-scale (F.- F.1#) x r) (trans (cong (F.- F.1# F.*_) (dot-comm x r)) (-1*x≈-x _))))

  zero-dot : ∀ {k} → k ≡ 0 → (r y : Row k) → dot r y ≡ F.0#
  zero-dot refl r y = refl

⟦_⟧ : Sub → DC.Subgroup Fn 0ℓ
⟦ _ , R ⟧ = record
  { member = Kernel R
  ; ε-closed = λ i → dot-0 (R i)
  ; ∙-closed = λ a b i → trans (dot-+ (R i) _ _) (trans (cong₂ F._+_ (a i) (b i)) (F.+-identityʳ F.0#))
  ; ⁻¹-closed = λ a i → trans (dot-neg (R i) _) (trans (cong F.-_ (a i)) -0#≈0#)
  ; resp = λ e a i → trans (sym (dot-cong (R i) e)) (a i) }

coded : CV.Coded Fn
coded = record
  { Code = Sub
  ; ⟦_⟧ = ⟦_⟧
  ; _⊓_ = _∧_
  ; ⊓→ = λ (_ , R) (_ , S) {v} k → stack-top R S v k , stack-bottom R S v k
  ; ⊓← = λ (_ , R) (_ , S) {v} a b → stack-kernel R S v a b
  ; len = dim
  ; len-zero = λ (_ , R) e {v} kv j → trans (sym (KB.generators-span R v kv j)) (zero-dot e (KB.K R j) _)
  ; split = split }
  where
  split : ∀ a b → (∀ {x} → DC.member ⟦ a ⟧ x → DC.member ⟦ b ⟧ x) ⊎ (suc (dim (a ∧ b)) ≤ dim a)
  split (m , R) (s , S) with (m , R) ≤? (s , S)
  ... | inj₁ inc = inj₁ (λ {v} k → inc v k)
  ... | inj₂ ¬inc = inj₂ (NP.≤∧≢⇒< (nullity-mono (stack R S) R (λ v k → stack-top R S v k))
      (λ eq → ¬inc (λ v k → stack-bottom R S v (reverse (stack R S) R (λ w k′ → stack-top R S w k′) eq v k))))
    where open import LinearAlgebra.TensorKernelNullity isField inverse nontrivial using (stack)

vanishing : ∀ {m} (X : Sub) (As : Fin m → Sub) → GV.Acyc≥ Fn ⟦ X ⟧ (λ i → ⟦ As i ⟧) (1 ℕ.⊔ dim X)
vanishing X As = CV.vanishing Fn coded X As
