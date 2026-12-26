{-# OPTIONS --safe --without-K #-}
-- The word basis of the tensor power V^{⊗d}, V = ℤ^a, with its orthonormal metric.
--
-- A word w = (w₁, …, w_d) ∈ {1..a}^d (`Word a d = Vec (Fin a) d`) indexes the basis tensor
-- e_w = e_{w₁} ⊗ … ⊗ e_{w_d}. A tensor is a coefficient function x : Word a d → ℤ and
--   ⟨x, y⟩ = Σ_w x(w)·y(w)        (`inner`, summing over all a^d words with `Matrix.Determinant.box`).
-- Results:
--   * `wix`, `wenum`: Word a d ≅ Fin (a ^ d), by `combine`/`remQuot` (`wenum-wix`, `wix-wenum`);
--   * `gram`: the Gram matrix ⟨e_u, e_v⟩ of the tensor-power metric g^{⊗d} with g = identity,
--     g^{⊗d}(u, v) = ∏ᵢ δ(uᵢ, vᵢ), satisfies ⟨e_u, e_v⟩ = gram u v (`inner-basis`),
--     gram u u = 1 (`gram-diag`) and gram u v = 0 for u ≢ v (`gram-off`): the word basis is orthonormal;
--   * `act`: the permutation action (π·w)ᵢ = w_{π i} of a permutation π of the d positions on words
--     preserves the Gram matrix (`gram-act`): it maps the orthonormal basis to the orthonormal basis,
--     so its linear extension is an isometry. (The action on coefficient functions needs a
--     reindexing of word sums by a bijection; it is not formalized here.)
-- This is the elementary setting of the determinant tensor and Specht vectors of
-- Chen–Yuan, arXiv:2611.28474v2 (theorem numbers not checked here).
module Tensor.WordBasis where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _^_)
open import Data.Fin.Base as Fin using (Fin; zero; suc; combine; remQuot)
open import Data.Fin.Properties using (remQuot-combine; combine-remQuot; _≟_)
open import Data.Vec.Base using (Vec; []; _∷_; map; lookup; tabulate)
open import Data.Vec.Properties using (lookup∘tabulate; tabulate-cong; tabulate∘lookup; ≡-dec)
open import Data.Integer.Base as ZB using (ℤ; +_)
import Data.Integer.Properties as Z
open import Data.Product.Base using (_,_; proj₁; proj₂; _×_)
open import Relation.Nullary using (yes; no; ¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)

open import Matrix.Determinant Z.+-*-commutativeRing using (box; term; weighted; weighted-units)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring Z.+-*-commutativeRing) using (I)

Word : ℕ → ℕ → Set
Word a d = Vec (Fin a) d

------------------------------------------------------------------------
-- Words as numbers in base a

wix : ∀ {a d} → Word a d → Fin (a ^ d)
wix [] = zero
wix (x ∷ w) = combine x (wix w)

wenum : ∀ {a} d → Fin (a ^ d) → Word a d
wenum zero _ = []
wenum {a} (suc d) k = proj₁ (remQuot {a} (a ^ d) k) ∷ wenum d (proj₂ (remQuot {a} (a ^ d) k))

wenum-wix : ∀ {a d} (w : Word a d) → wenum d (wix w) ≡ w
wenum-wix [] = refl
wenum-wix {a} {suc d} (x ∷ w) = go (remQuot-combine {a} {a ^ d} x (wix w)) (wenum-wix w)
  where
  go : ∀ {p} → p ≡ (x , wix w) → wenum d (wix w) ≡ w → proj₁ p ∷ wenum d (proj₂ p) ≡ x ∷ w
  go refl h = cong (x ∷_) h

wix-wenum : ∀ {a} d (k : Fin (a ^ d)) → wix (wenum {a} d k) ≡ k
wix-wenum zero zero = refl
wix-wenum {a} (suc d) k = trans (cong (combine (proj₁ r)) (wix-wenum d (proj₂ r))) (combine-remQuot {a} (a ^ d) k)
  where r = remQuot {a} (a ^ d) k

------------------------------------------------------------------------
-- The orthonormal metric

-- ⟨x, y⟩ = Σ_w x(w) y(w).
inner : ∀ {a d} → (Word a d → ℤ) → (Word a d → ℤ) → ℤ
inner {d = d} x y = box (λ w → x w ZB.* y w)

-- g^{⊗d}(u, v) = ∏ᵢ g(uᵢ, vᵢ) for g = identity; the coefficients of e_u are gram u.
gram : ∀ {a d} → Word a d → Word a d → ℤ
gram u v = term (map I u) v

inner-basis : ∀ {a d} (u v : Word a d) → inner (gram u) (gram v) ≡ gram u v
inner-basis u v = weighted-units (gram u) v

I-diag : ∀ {a} (x : Fin a) → I x x ≡ + 1
I-diag zero = refl
I-diag (suc x) = I-diag x

I-off : ∀ {a} {x y : Fin a} → ¬ x ≡ y → I x y ≡ + 0
I-off {x = zero} {zero} ne with ne refl
... | ()
I-off {x = zero} {suc y} ne = refl
I-off {x = suc x} {zero} ne = refl
I-off {x = suc x} {suc y} ne = I-off (λ e → ne (cong suc e))

gram-diag : ∀ {a d} (u : Word a d) → gram u u ≡ + 1
gram-diag [] = refl
gram-diag (x ∷ u) = trans (cong₂ ZB._*_ (I-diag x) (gram-diag u)) refl

gram-off : ∀ {a d} {u v : Word a d} → ¬ u ≡ v → gram u v ≡ + 0
gram-off {u = []} {[]} ne with ne refl
... | ()
gram-off {u = x ∷ u} {y ∷ v} ne with x ≟ y
... | yes refl = trans (cong (I x x ZB.*_) (gram-off (λ e → ne (cong (x ∷_) e)))) (Z.*-zeroʳ (I x x))
... | no x≢y = trans (cong (ZB._* gram u v) (I-off x≢y)) refl

------------------------------------------------------------------------
-- Permutations of positions act on words

record Perm (d : ℕ) : Set where
  field
    π π⁻¹ : Fin d → Fin d
    π⁻¹π : ∀ i → π⁻¹ (π i) ≡ i
    ππ⁻¹ : ∀ i → π (π⁻¹ i) ≡ i

-- (π·w)ᵢ = w_{π i}
act : ∀ {a d} → Perm d → Word a d → Word a d
act p w = tabulate (λ i → lookup w (Perm.π p i))

act-injective : ∀ {a d} (p : Perm d) {u v : Word a d} → act p u ≡ act p v → u ≡ v
act-injective {a} {d} p {u} {v} e =
  trans (sym (tabulate∘lookup u)) (trans (tabulate-cong pt) (tabulate∘lookup v))
  where
  open Perm p
  pt : ∀ i → lookup u i ≡ lookup v i
  pt i = trans (cong (lookup u) (sym (ππ⁻¹ i)))
           (trans (sym (lookup∘tabulate (λ j → lookup u (π j)) (π⁻¹ i)))
             (trans (cong (λ w → lookup w (π⁻¹ i)) e)
               (trans (lookup∘tabulate (λ j → lookup v (π j)) (π⁻¹ i)) (cong (lookup v) (ππ⁻¹ i)))))

-- The permutation action sends the orthonormal basis to the orthonormal basis.
gram-act : ∀ {a d} (p : Perm d) (u v : Word a d) → gram (act p u) (act p v) ≡ gram u v
gram-act p u v with ≡-dec _≟_ u v
... | yes refl = trans (gram-diag (act p u)) (sym (gram-diag u))
... | no ne = trans (gram-off (λ e → ne (act-injective p e))) (sym (gram-off ne))
