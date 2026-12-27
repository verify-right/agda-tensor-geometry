{-# OPTIONS --safe --without-K #-}

-- Tabloid vectors, polytabloids and the Garnir vanishing in tabloid terms.
--
-- Entries are Fin n, rows are Fin ℓ.  Fix an abelian group V and a family e : Fin ℓ → V
-- (a "row basis").  A tabloid is a row assignment r : Fin n → Fin ℓ, and its vector is
-- tab-vec r = (x ↦ e (r x)) in W = (Fin n → V).  The action of SPerm (Fin n) on W,
-- (σ·f) x = f (σ⁻¹ x), permutes tabloids: σ·tab-vec r = tab-vec (r ∘ σ⁻¹), definitionally.
-- For a tableau t with entry positions `pos`, the tabloid {t} is `rowOf pos`, and σ·{t} =
-- {σ t} is `rowIn pos σ` (Arithmetic.GarnirTableau).
--
-- The polytabloid over a column list C is e_t = Σ_{c∈C} sgn c · c·b_t (b_t = tab-vec (rowOf pos)).
--   * act-polytabloid : σ·e_t = sgn σ · Σ_{c∈C} sgn(σc) (σc)·b_t.
--   * polytabloid-acts-by-sign : if σ C is a rearrangement of C then σ·e_t = sgn σ · e_t.
--   * garnir-vanishing-polytabloid : Garnir vanishing for e_t, with the tableau hypotheses
--     (injective pos, A and B in single columns, |A| + |B| > ℓ) discharging `mixed-row`
--     and `swap-fixes` of Arithmetic.GarnirSubset.
-- The model is a function space, not a formal sum of tabloids, so no decidable equality of
-- tabloids is needed.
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
import Algebra.Construct.Pointwise as PW-Ab

open import Arithmetic.SignedEndomorphismSum using (module Signed)
open import Arithmetic.SignedSumSetoid
open import Arithmetic.SignedPermutationAction
open import Arithmetic.SignedPermutationList using (_≈ₛ_; SPermSetoid; allSPerms)
open import Arithmetic.SignedPermutationExtend using (Emb; module Emb; extend; ι-inj)
open import Arithmetic.TorsionFreeCancellation using (TorsionFree)
open import Arithmetic.GarnirAssemblySetoid
open import Arithmetic.GarnirSubset using (garnir-vanishing-subset)
open import Arithmetic.GarnirTableau

module _ {c ℓ} {n ℓr : ℕ} (V : AbelianGroup c ℓ) (e : Fin ℓr → AbelianGroup.Carrier V) where
  private
    X = Fin n
    W = PW-Ab.abelianGroup X V
  open Signed W
  open SEnd

  -- the tabloid vector of a row assignment
  tab-vec : (X → Fin ℓr) → X → AbelianGroup.Carrier V
  tab-vec r x = e (r x)

  -- σ·b_r = b_{r ∘ σ⁻¹}
  act-tab-vec : ∀ σ r → AbelianGroup._≈_ W (fun (actS X V σ) (tab-vec r))
                                           (tab-vec (λ x → r (Inverse.from (SPerm.π σ) x)))
  act-tab-vec σ r x = AbelianGroup.refl V

  module _ {Col : Set} (pos : X → Fin ℓr × Col) where
    -- b_t, the vector of the tabloid {t}
    b : X → AbelianGroup.Carrier V
    b = tab-vec (rowOf pos)

    -- σ·b_t = b_{σ t}: the tabloid of σ t is `rowIn pos σ`
    act-b : ∀ σ → AbelianGroup._≈_ W (fun (actS X V σ) b) (tab-vec (rowIn pos σ))
    act-b σ x = AbelianGroup.refl V

    -- e_t = Σ_{c∈C} sgn c · c·b_t
    polytabloid : List (SPerm X) → X → AbelianGroup.Carrier V
    polytabloid C = signed-sum (map (actS X V) C) b

    -- σ·e_t = sgn σ · Σ_{c∈C} sgn(σc) (σc)·b_t
    act-polytabloid : ∀ σ C → AbelianGroup._≈_ W (fun (actS X V σ) (polytabloid C))
      (sg (sgn (actS X V σ)) (polytabloid (map (σ ∘ₚ_) C)))
    act-polytabloid σ C =
      AbelianGroup.trans W (fun-signed-sum W (actS X V σ) (map (actS X V) C) b)
        (sg-cong (sgn (actS X V σ))
          (signed-sum-↭ₛ W (Perm.refl (map-∘-≋ V σ C)) b))
      where open import Arithmetic.SignedSumPermutation using (fun-signed-sum)

    -- σ C ↭ C gives σ·e_t = sgn σ · e_t
    polytabloid-acts-by-sign : ∀ σ C → Perm._↭_ (SPermSetoid n) (map (σ ∘ₚ_) C) C →
      AbelianGroup._≈_ W (fun (actS X V σ) (polytabloid C))
                         (sg (sgn (actS X V σ)) (polytabloid C))
    polytabloid-acts-by-sign σ C p =
      acts-by-sign-columnₛ W (actS X V σ) (map (actS X V) C) b (translate-↭ V σ C p)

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
           (coset : _↭ₑ_ W (map (actS X V) R ⋆ map (actS X V) H)
                           (map (λ p → actS X V (extend E p)) (allSPerms m)))
           (H-nonempty : ∃ λ k → length H ≡ suc k)
           where

    garnir-vanishing-polytabloid : TorsionFree W →
      AbelianGroup._≈_ W (signed-sum (map (actS X V) R) (polytabloid pos C)) (AbelianGroup.ε W)
    garnir-vanishing-polytabloid =
      garnir-vanishing-subset V E jA jB disjointJ C R H (b pos) (rowIn pos)
        (mixed-row-All pos pos-inj (λ i → Emb.ι E (jA i)) (λ i → Emb.ι E (jB i)) cA cB injA injB colA colB big C C-cols)
        (λ k i j same x → AbelianGroup.reflexive V (Eq.cong e
           (swap-tabloid (Emb.ι E (jA i)) (Emb.ι E (jB j))
              (λ eq → disjointJ i j (ι-inj E eq)) pos k same x)))
        uC ∘-closed inv H⊆C coset H-nonempty
