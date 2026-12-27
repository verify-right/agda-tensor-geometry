{-# OPTIONS --safe --without-K #-}
-- The monoid of d-preserving maps acts on tensors of the word basis from the left.
--
-- Setting. A tensor is T : Word a d → ℤ. A map g : ℕ → ℕ acts by (g ⋆ T)(w) = T(w ∘ cl g), where cl g is the
-- clamp to Fin d (`Arithmetic.FinPermExtension`, used by `Arithmetic.PermWordAction.▷`). The laws of
-- `Arithmetic.PermGroupAlgebra.Action` hold for the maps with `Dp g` (g sends {0,…,d-1} into itself), which form a
-- submonoid of ℕ → ℕ containing `ext σ` for every σ ∈ S_d:
--   * `⋆-id`:   id ⋆ T = T;
--   * `⋆-∘`:    Dp g, Dp h ⇒ (g ∘ h) ⋆ T = g ⋆ (h ⋆ T)   (left action);
--   * `⋆-cong`: g ≈ g' and T = T' pointwise ⇒ g ⋆ T = g' ⋆ T';
--   * `⋆-add`, `⋆-scale`: each g ⋆ − is ℤ-linear.
-- `PermWordAction.▷` is the linear extension of ⋆ to ℤ[Perm].
-- Obstruction to the unrestricted `Action` instance: cl is not multiplicative off Dp. For d = 2, h 0 = 5 and
-- g 5 = 1, g 0 = 0 give cl (g ∘ h) 0 = 1 but cl g (cl h 0) = cl g 0 = 0 (cl h 0 = 0 since h 0 ≥ 2).
-- So `Action` needs either the Dp-restricted Perm or `Fin d`-valued ring; both are covered by the laws above.
open import Data.Nat.Base using (ℕ)

module Arithmetic.WordAction (a d : ℕ) where

open import Data.Integer.Base using (ℤ; _+_; _*_)
open import Data.Vec.Base using (lookup; tabulate)
open import Data.Vec.Properties using (tabulate∘lookup; tabulate-cong)
open import Relation.Binary.PropositionalEquality

open import Tensor.WordBasis using (Word)
open import Arithmetic.PermGroupAlgebra using (Perm; _≈_; _∙_)
open import Data.Fin.Base using (fromℕ<)
open import Data.Fin.Properties using (fromℕ<-toℕ)
open import Data.Fin.Properties using (toℕ<n)
open import Arithmetic.FinPermExtension using (cl; clAux-lt)
import Arithmetic.PermWordAction a d as PW
open PW using (Tensor; wd; wd-cong; wd-∘; Dp)

infixr 7 _⋆_
_⋆_ : Perm → Tensor → Tensor
(g ⋆ T) w = T (wd g w)

⋆-id : ∀ T w → ((λ n → n) ⋆ T) w ≡ T w
⋆-id T w = cong T (trans (tabulate-cong (λ i → cong (lookup w) (trans (clAux-lt (toℕ<n i) i) (fromℕ<-toℕ i _)))) (tabulate∘lookup w))

⋆-∘ : ∀ {g h} → Dp g → Dp h → ∀ T w → ((g ∙ h) ⋆ T) w ≡ (g ⋆ (h ⋆ T)) w
⋆-∘ dg dh T w = cong T (wd-∘ dg dh w)

⋆-cong : ∀ {g g' T T'} → g ≈ g' → (∀ w → T w ≡ T' w) → ∀ w → (g ⋆ T) w ≡ (g' ⋆ T') w
⋆-cong {g} {g'} {T} {T'} e eT w = trans (cong T (wd-cong e w)) (eT (wd g' w))

⋆-add : ∀ g T U w → (g ⋆ (λ v → T v + U v)) w ≡ (g ⋆ T) w + (g ⋆ U) w
⋆-add g T U w = refl

⋆-scale : ∀ g k T w → (g ⋆ (λ v → k * T v)) w ≡ k * (g ⋆ T) w
⋆-scale g k T w = refl
