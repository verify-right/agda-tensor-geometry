{-# OPTIONS --safe --without-K #-}

-- Tabloid vectors, polytabloids and the Garnir vanishing in tabloid terms.
--
-- Entries are Fin n, rows are Fin ℓ, and a tabloid is a row assignment r : Fin n → Fin ℓ.
-- W is a representation of the signed permutations with tabloid vectors `vec r`, that is
-- σ·vec r = vec (r ∘ σ⁻¹) (Arithmetic.SignedRepresentation).  Only this law is used, so the
-- results hold in the permutation module M^λ (Arithmetic.TabloidModule).
-- For a tableau t with entry positions `pos`, the tabloid {t} is `rowOf pos`, and σ·{t} =
-- {σ t} is `rowIn pos σ` (Arithmetic.GarnirTableau).
--
-- The polytabloid over a column list C is e_t = Σ_{c∈C} sgn c · c·b_t (b_t = vec (rowOf pos)).
--   * act-polytabloid : σ·e_t = sgn σ · Σ_{c∈C} sgn(σc) (σc)·b_t.
--   * polytabloid-acts-by-sign : if σ C is a rearrangement of C then σ·e_t = sgn σ · e_t.
--   * garnir-vanishing-polytabloid : Garnir vanishing for e_t, with the tableau hypotheses
--     (injective pos, A and B in single columns, |A| + |B| > ℓ) discharging `mixed-row`
--     and `swap-fixes` of Arithmetic.GarnirSubset.
-- References: James, LNM 682, §3 (polytabloids), §7 (Garnir relations); Fulton, Young
-- Tableaux, §7.2 and §7.4.

module Arithmetic.PolytabloidVector where

open import Algebra.Bundles using (AbelianGroup)
open import Data.Fin.Base using (Fin)
open import Data.List.Base using (List; map; length)
open import Data.List.Relation.Unary.All using (All)
import Data.List.Relation.Unary.All as All
import Data.List.Relation.Unary.All.Properties as AllP
open import Data.List.Relation.Unary.Any using (Any)
import Data.List.Relation.Unary.Unique.Setoid as UniqueS
import Data.List.Relation.Binary.Permutation.Setoid as Perm
open import Data.Nat.Base using (ℕ; suc; _<_; _+_)
open import Data.Product.Base using (∃; _×_; _,_)
open import Function.Bundles using (Inverse)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl)
import Relation.Binary.PropositionalEquality as Eq

open import Arithmetic.SignedEndomorphismSum using (module Signed)
open import Arithmetic.SignedSumSetoid
open import Arithmetic.SignedPermutationAction
open import Arithmetic.SignedPermutationList using (_≈ₛ_; SPermSetoid; allSPerms)
open import Arithmetic.SignedPermutationExtend using (Emb; module Emb; extend; ι-inj)
open import Arithmetic.TorsionFreeCancellation using (TorsionFree)
open import Arithmetic.GarnirAssemblySetoid
open import Arithmetic.GarnirSubset using (garnir-vanishing-subset)
open import Arithmetic.GarnirTableau
open import Arithmetic.SignedRepresentation using (module Representation; Representation; module TabloidVectors; TabloidVectors)

module _ {c ℓ} {n ℓr : ℕ} (ρ : Representation n c ℓ) (T : TabloidVectors ρ ℓr) where
  open Representation ρ using (W; act; act-cong; act-∘)
  open TabloidVectors T
  private
    X = Fin n
  open Signed W
  open SEnd

  module _ {Col : Set} (pos : X → Fin ℓr × Col) where
    -- b_t, the vector of the tabloid {t}
    b : AbelianGroup.Carrier W
    b = vec (rowOf pos)

    -- σ·b_t = b_{σ t}: the tabloid of σ t is `rowIn pos σ`
    act-b : ∀ σ → AbelianGroup._≈_ W (fun (act σ) b) (vec (rowIn pos σ))
    act-b σ = act-vec σ (rowOf pos)

    -- if σ keeps the rows of k t, then σ·(k·b_t) = k·b_t
    fixes-tabloid : ∀ σ k → (∀ x → rowIn pos k (Inverse.from (SPerm.π σ) x) ≡ rowIn pos k x) →
      AbelianGroup._≈_ W (fun (act σ) (fun (act k) b)) (fun (act k) b)
    fixes-tabloid σ k same = begin
      fun (act σ) (fun (act k) b)      ≈⟨ fun-cong (act σ) (act-b k) ⟩
      fun (act σ) (vec (rowIn pos k))  ≈⟨ act-vec σ (rowIn pos k) ⟩
      vec (λ x → rowIn pos k (Inverse.from (SPerm.π σ) x)) ≈⟨ vec-cong same ⟩
      vec (rowIn pos k)                ≈⟨ act-b k ⟨
      fun (act k) b                    ∎
      where open import Relation.Binary.Reasoning.Setoid (AbelianGroup.setoid W)

    -- e_t = Σ_{c∈C} sgn c · c·b_t
    polytabloid : List (SPerm X) → AbelianGroup.Carrier W
    polytabloid C = signed-sum (map act C) b

    -- σ·e_t = sgn σ · Σ_{c∈C} sgn(σc) (σc)·b_t
    act-polytabloid : ∀ σ C → AbelianGroup._≈_ W (fun (act σ) (polytabloid C))
      (sg (sgn (act σ)) (polytabloid (map (σ ∘ₚ_) C)))
    act-polytabloid σ C =
      AbelianGroup.trans W (fun-signed-sum W (act σ) (map act C) b)
        (sg-cong (sgn (act σ))
          (signed-sum-↭ₛ W (Perm.refl (map-∘-≋ ρ σ C)) b))
      where open import Arithmetic.SignedSumPermutation using (fun-signed-sum)

    -- σ C ↭ C gives σ·e_t = sgn σ · e_t
    polytabloid-acts-by-sign : ∀ σ C → Perm._↭_ (SPermSetoid n) (map (σ ∘ₚ_) C) C →
      AbelianGroup._≈_ W (fun (act σ) (polytabloid C))
                         (sg (sgn (act σ)) (polytabloid C))
    polytabloid-acts-by-sign σ C p =
      acts-by-sign-columnₛ W (act σ) (map act C) b (translate-↭ ρ σ C p)

  -- Garnir vanishing, G·e_t = 0, for the tabloid vector b_t of a tableau with entry positions
  -- `pos`.  Tableau hypotheses: pos injective, A = ι∘jA and B = ι∘jB lie in single columns
  -- cA, cB, ℓr < |A| + |B|, and every member of C preserves columns.  Group-theoretic
  -- hypotheses (C a group, H ⊆ C, `coset`) are as in `garnir-vanishing-subset`.
  module _ {m : ℕ} {Col : Set} (E : Emb m n) (pos : X → Fin ℓr × Col)
           (pos-inj : ∀ {x y} → pos x ≡ pos y → x ≡ y)
           {a b′ : ℕ} (jA : Fin a → Fin m) (jB : Fin b′ → Fin m)
           (disjointJ : ∀ i k → jA i ≢ jB k)
           (cA cB : Col)
           (injA : ∀ i {j} → Emb.ι E (jA i) ≡ Emb.ι E (jA j) → i ≡ j)
           (injB : ∀ i {j} → Emb.ι E (jB i) ≡ Emb.ι E (jB j) → i ≡ j)
           (colA : ∀ i → colOf pos (Emb.ι E (jA i)) ≡ cA)
           (colB : ∀ i → colOf pos (Emb.ι E (jB i)) ≡ cB)
           (big : ℓr < a + b′)
           (C R H : List (SPerm X))
           (C-cols : All (InColumnGroup pos) C)
           (uC : UniqueS.Unique (SPermSetoid n) C)
           (∘-closed : ∀ {x y} → Any (x ≈ₛ_) C → Any (y ≈ₛ_) C → Any ((x ∘ₚ y) ≈ₛ_) C)
           (inv : ∀ {x} → Any (x ≈ₛ_) C → ∃ λ y → Any (y ≈ₛ_) C × (x ∘ₚ y) ≈ₛ idₚ)
           (H⊆C : All (λ h → Any (h ≈ₛ_) C) H)
           (coset : _↭ₑ_ W (map act R ⋆ map act H)
                           (map (λ p → act (extend E p)) (allSPerms m)))
           (H-nonempty : ∃ λ k → length H ≡ suc k)
           where

    garnir-vanishing-polytabloid : TorsionFree W →
      AbelianGroup._≈_ W (signed-sum (map act R) (polytabloid pos C)) (AbelianGroup.ε W)
    garnir-vanishing-polytabloid =
      garnir-vanishing-subset ρ E jA jB disjointJ C R H (b pos) (rowIn pos)
        (mixed-row-All pos pos-inj (λ i → Emb.ι E (jA i)) (λ i → Emb.ι E (jB i)) cA cB injA injB colA colB big C C-cols)
        (λ k i j same → fixes-tabloid pos _ k
           ((swap-tabloid (Emb.ι E (jA i)) (Emb.ι E (jB j))
              (λ eq → disjointJ i j (ι-inj E eq)) pos k same)))
        uC ∘-closed inv H⊆C coset H-nonempty
