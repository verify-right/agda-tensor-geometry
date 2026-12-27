{-# OPTIONS --safe --without-K #-}

-- Left translation of a polytabloid is a polytabloid of the translated tableau over the
-- conjugated column list.
--
-- For a permutation r of the entries and c in the column list C of t,
--     r c = (r c r⁻¹) r,   so   (r c)·b_t = (r c r⁻¹)·(r·b_t) = (r c r⁻¹)·b_{r t},
-- and sgn(r c r⁻¹) = sgn c.  Hence
--     r·e_t = Σ_{c∈C} sgn c · (r c r⁻¹)·b_{rt} = e_{rt} over the list r C r⁻¹ = map (conj r) C
--   * act-polytabloid-conj : the identity above (pos′ is the position data of r t);
--   * polytabloid-reorder  : e_t over C equals e_t over any rearrangement of C;
--   * act-polytabloid-column-group : if r C r⁻¹ is a rearrangement of a list D (e.g. the column
--     group of r t), then r·e_t = e_{rt} computed over D.
-- The conjugate keeps the sign of c (`conj` is a sign-preserving conjugation, as a signed
-- permutation carries its sign as data).  The right translation C∘σ ↭ C of
-- Arithmetic.PolytabloidColumnSign then identifies e_{rt} with ± e_{colstd (rt)}.
-- References: James, LNM 682, §3 (π e_t = e_{πt}) and Lemma 8.1; Fulton, Young Tableaux, §7.4.

module Arithmetic.PolytabloidConjugation where

open import Algebra.Bundles using (AbelianGroup)
import Data.Bool.Properties as BoolP
open import Data.Fin.Base using (Fin)
open import Data.List.Base using (List; []; _∷_; map)
import Data.List.Relation.Binary.Pointwise as PW
import Data.List.Relation.Binary.Permutation.Setoid as Perm
open import Data.Nat.Base using (ℕ)
open import Data.Bool.Base using (Bool)
open import Data.List.Relation.Unary.All using (All)
import Data.List.Relation.Unary.All as All
import Data.List.Relation.Unary.All.Properties as AllP
open import Data.Product.Base using (_×_; ∃; _,_)
open import Arithmetic.SignedPermutationList using (SPermSetoid; mk≈)
open import Arithmetic.GarnirAssemblySetoid using (map-act-↭)
open import Arithmetic.GarnirWiring using (ColumnFixing)
open import Function.Bundles using (Inverse)
open import Function.Properties.Inverse using (↔-sym)
open import Relation.Binary.PropositionalEquality using (_≡_)
import Relation.Binary.PropositionalEquality as Eq
import Data.Fin.Permutation as FP

open import Arithmetic.SignedEndomorphismSum using (module Signed)
open import Arithmetic.SignedSumSetoid
open import Arithmetic.SignedPermutationAction
open import Arithmetic.GarnirTableau using (rowOf; rowIn)
open import Arithmetic.PolytabloidVector
open import Arithmetic.SignedRepresentation using (module Representation; Representation; module TabloidVectors; TabloidVectors)
open import Arithmetic.PolytabloidColumnSign using (signed-sum-∘ʳ; signed-sum-cong-v)

open SPerm

invₚ : ∀ {X} → SPerm X → SPerm X
π    (invₚ p) = ↔-sym (π p)
sign (invₚ p) = sign p

-- r c r⁻¹ with the sign of c
conj : ∀ {X} → SPerm X → SPerm X → SPerm X
π    (conj r c) = π ((r ∘ₚ c) ∘ₚ invₚ r)
sign (conj r c) = sign c

module _ {c ℓ} {n ℓr : ℕ} (ρ : Representation n c ℓ) where
  open Representation ρ using (W; act; act-cong; act-∘)
  private
    X = Fin n
  open Signed W
  open SEnd

  -- r c = (r c r⁻¹) r
  act-conj : ∀ r c → _≈ₑ_ W (act (r ∘ₚ c)) (act (conj r c) ∘ act r)
  act-conj r c = ≈ₑ-trans W
    (act-cong (mk≈ (λ x → Eq.cong (λ y → to r (to c y)) (Eq.sym (FP.inverseˡ (π r))))
                   (BoolP.xor-comm (sign r) (sign c))))
    (act-∘ (conj r c) r)
    where
    to : SPerm X → X → X
    to p = Inverse.to (π p)

  conj-≋ : ∀ r C → PW.Pointwise (_≈ₑ_ W) (map act (map (r ∘ₚ_) C))
                     (map (_∘ act r) (map act (map (conj r) C)))
  conj-≋ r []      = PW.[]
  conj-≋ r (c ∷ C) = act-conj r c PW.∷ conj-≋ r C

  -- r·e_t = e_{rt} over the conjugated list; pos′ is the position data of r t
  act-polytabloid-conj : ∀ {Col : Set} (T : TabloidVectors ρ ℓr)
    (pos pos′ : X → Fin ℓr × Col) r C →
    (∀ x → rowOf pos′ x ≡ rowIn pos r x) →
    AbelianGroup._≈_ W (fun (act r) (polytabloid ρ T pos C))
                       (polytabloid ρ T pos′ (map (conj r) C))
  act-polytabloid-conj T pos pos′ r C rows = begin
    fun (act r) (polytabloid ρ T pos C)
      ≈⟨ act-polytabloid ρ T pos r C ⟩
    sg (sign r) (polytabloid ρ T pos (map (r ∘ₚ_) C))
      ≈⟨ sg-cong (sign r) (signed-sum-↭ₛ W (Perm.refl (conj-≋ r C)) (b ρ T pos)) ⟩
    sg (sign r) (signed-sum (map (_∘ act r) G) (b ρ T pos))
      ≈⟨ sg-cong (sign r) (signed-sum-∘ʳ W G (act r) (b ρ T pos)) ⟩
    sg (sign r) (sg (sign r) (signed-sum G (fun (act r) (b ρ T pos))))
      ≈⟨ sg-sg (sign r) _ ⟩
    signed-sum G (fun (act r) (b ρ T pos))
      ≈⟨ signed-sum-cong-v W G (AbelianGroup.trans W (act-vec r (rowOf pos)) (vec-cong (λ x → Eq.sym (rows x)))) ⟩
    signed-sum G (b ρ T pos′) ∎
    where
    open TabloidVectors T
    G = map act (map (conj r) C)
    open import Relation.Binary.Reasoning.Setoid (AbelianGroup.setoid W)

  -- e_t over C equals e_t over any rearrangement C′ of C
  polytabloid-reorder : ∀ {Col : Set} (T : TabloidVectors ρ ℓr)
    (pos : X → Fin ℓr × Col) {C C′} → Perm._↭_ (SPermSetoid n) C C′ →
    AbelianGroup._≈_ W (polytabloid ρ T pos C) (polytabloid ρ T pos C′)
  polytabloid-reorder T pos p = signed-sum-↭ₛ W (map-act-↭ ρ p) (b ρ T pos)

  -- r·e_t = e_{rt} over any rearrangement D of the conjugated list r C r⁻¹
  -- (for instance D = the column group of r t)
  act-polytabloid-column-group : ∀ {Col : Set} (T : TabloidVectors ρ ℓr)
    (pos pos′ : X → Fin ℓr × Col) r C {D} →
    (∀ x → rowOf pos′ x ≡ rowIn pos r x) →
    Perm._↭_ (SPermSetoid n) (map (conj r) C) D →
    AbelianGroup._≈_ W (fun (act r) (polytabloid ρ T pos C)) (polytabloid ρ T pos′ D)
  act-polytabloid-column-group T pos pos′ r C rows p =
    AbelianGroup.trans W (act-polytabloid-conj T pos pos′ r C rows)
                         (polytabloid-reorder T pos′ p)

  -- r·e_t = ± wv (the sign bit sb), computed through some tableau pos′ of r t and some bag D
  -- equal to the conjugated list
  ConjFixesAt : ∀ {Col : Set} → TabloidVectors ρ ℓr → (X → Fin ℓr × Col) →
    List (SPerm X) → SPerm X → Bool → AbelianGroup.Carrier W → Set _
  ConjFixesAt {Col} T pos C r sb wv = ∃ λ (pos′ : X → Fin ℓr × Col) → ∃ λ D →
      (∀ x → rowOf pos′ x ≡ rowIn pos r x)
    × Perm._↭_ (SPermSetoid n) (map (conj r) C) D
    × AbelianGroup._≈_ W (polytabloid ρ T pos′ D) (sg sb wv)

  -- the same with the sign and vector given as functions of the action of r
  ConjFixes : ∀ {Col : Set} → TabloidVectors ρ ℓr → (X → Fin ℓr × Col) →
    List (SPerm X) → (SEnd → Bool) → (SEnd → AbelianGroup.Carrier W) → SPerm X → Set _
  ConjFixes T pos C s w r = ConjFixesAt T pos C r (s (act r)) (w (act r))

  conj-fixes-step : ∀ {Col : Set} (T : TabloidVectors ρ ℓr)
    (pos : X → Fin ℓr × Col) C {r sb wv} → ConjFixesAt T pos C r sb wv →
    AbelianGroup._≈_ W (fun (act r) (polytabloid ρ T pos C)) (sg sb wv)
  conj-fixes-step T pos C {r} (pos′ , D , rows , p , q) =
    AbelianGroup.trans W (act-polytabloid-column-group T pos pos′ r C rows p) q

  -- Column fixing of the Garnir terms, as required by Arithmetic.GarnirWiring.expansion-split
  column-fixing-conj : ∀ {Col : Set} (T : TabloidVectors ρ ℓr)
    (pos : X → Fin ℓr × Col) C R (s : SEnd → Bool) (w : SEnd → AbelianGroup.Carrier W) →
    All (ConjFixes T pos C s w) R →
    ColumnFixing W (polytabloid ρ T pos C) s w (map act R)
  column-fixing-conj T pos C R s w hyp = AllP.map⁺ {f = act} (All.map (λ {r} h → conj-fixes-step T pos C {r} {s (act r)} {w (act r)} h) hyp)
