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
open import Arithmetic.SignedPermutationList using (SPermSetoid)
open import Arithmetic.GarnirAssemblySetoid using (map-actS-↭)
open import Arithmetic.GarnirWiring using (ColumnFixing)
open import Function.Bundles using (Inverse)
open import Function.Properties.Inverse using (↔-sym)
open import Relation.Binary.PropositionalEquality using (_≡_)
import Relation.Binary.PropositionalEquality as Eq
import Algebra.Construct.Pointwise as PW-Ab
import Data.Fin.Permutation as FP

open import Arithmetic.SignedEndomorphismSum using (module Signed)
open import Arithmetic.SignedSumSetoid
open import Arithmetic.SignedPermutationAction
open import Arithmetic.GarnirTableau using (rowOf; rowIn)
open import Arithmetic.PolytabloidVector
open import Arithmetic.PolytabloidColumnSign using (signed-sum-∘ʳ; signed-sum-cong-v)

open SPerm

invₚ : ∀ {X} → SPerm X → SPerm X
π    (invₚ p) = ↔-sym (π p)
sign (invₚ p) = sign p

-- r c r⁻¹ with the sign of c
conj : ∀ {X} → SPerm X → SPerm X → SPerm X
π    (conj r c) = π ((r ∘ₚ c) ∘ₚ invₚ r)
sign (conj r c) = sign c

module _ {c ℓ} {n ℓr : ℕ} (V : AbelianGroup c ℓ) where
  private
    X = Fin n
    W = PW-Ab.abelianGroup X V
  open Signed W
  open SEnd

  -- r c = (r c r⁻¹) r
  actS-conj : ∀ r c → _≈ₑ_ W (actS X V (r ∘ₚ c)) (actS X V (conj r c) ∘ actS X V r)
  actS-conj r c = mk≈ₑ (λ f x → AbelianGroup.reflexive V (Eq.cong f (path x)))
                       (BoolP.xor-comm (sign r) (sign c))
    where
    path : ∀ x → Inverse.from (π (r ∘ₚ c)) x ≡ Inverse.from (π r) (Inverse.from (π (conj r c)) x)
    path x = Eq.sym (FP.inverseˡ (π r))

  conj-≋ : ∀ r C → PW.Pointwise (_≈ₑ_ W) (map (actS X V) (map (r ∘ₚ_) C))
                     (map (_∘ actS X V r) (map (actS X V) (map (conj r) C)))
  conj-≋ r []      = PW.[]
  conj-≋ r (c ∷ C) = actS-conj r c PW.∷ conj-≋ r C

  -- r·e_t = e_{rt} over the conjugated list; pos′ is the position data of r t
  act-polytabloid-conj : ∀ {Col : Set} (e : Fin ℓr → AbelianGroup.Carrier V)
    (pos pos′ : X → Fin ℓr × Col) r C →
    (∀ x → rowOf pos′ x ≡ rowIn pos r x) →
    AbelianGroup._≈_ W (fun (actS X V r) (polytabloid V e pos C))
                       (polytabloid V e pos′ (map (conj r) C))
  act-polytabloid-conj e pos pos′ r C rows = begin
    fun (actS X V r) (polytabloid V e pos C)
      ≈⟨ act-polytabloid V e pos r C ⟩
    sg (sign r) (polytabloid V e pos (map (r ∘ₚ_) C))
      ≈⟨ sg-cong (sign r) (signed-sum-↭ₛ W (Perm.refl (conj-≋ r C)) (b V e pos)) ⟩
    sg (sign r) (signed-sum (map (_∘ actS X V r) G) (b V e pos))
      ≈⟨ sg-cong (sign r) (signed-sum-∘ʳ W G (actS X V r) (b V e pos)) ⟩
    sg (sign r) (sg (sign r) (signed-sum G (fun (actS X V r) (b V e pos))))
      ≈⟨ sg-sg (sign r) _ ⟩
    signed-sum G (fun (actS X V r) (b V e pos))
      ≈⟨ signed-sum-cong-v W G (λ x → AbelianGroup.reflexive V (Eq.cong e (Eq.sym (rows x)))) ⟩
    signed-sum G (b V e pos′) ∎
    where
    G = map (actS X V) (map (conj r) C)
    open import Relation.Binary.Reasoning.Setoid (AbelianGroup.setoid W)

  -- e_t over C equals e_t over any rearrangement C′ of C
  polytabloid-reorder : ∀ {Col : Set} (e : Fin ℓr → AbelianGroup.Carrier V)
    (pos : X → Fin ℓr × Col) {C C′} → Perm._↭_ (SPermSetoid n) C C′ →
    AbelianGroup._≈_ W (polytabloid V e pos C) (polytabloid V e pos C′)
  polytabloid-reorder e pos p = signed-sum-↭ₛ W (map-actS-↭ V p) (b V e pos)

  -- r·e_t = e_{rt} over any rearrangement D of the conjugated list r C r⁻¹
  -- (for instance D = the column group of r t)
  act-polytabloid-column-group : ∀ {Col : Set} (e : Fin ℓr → AbelianGroup.Carrier V)
    (pos pos′ : X → Fin ℓr × Col) r C {D} →
    (∀ x → rowOf pos′ x ≡ rowIn pos r x) →
    Perm._↭_ (SPermSetoid n) (map (conj r) C) D →
    AbelianGroup._≈_ W (fun (actS X V r) (polytabloid V e pos C)) (polytabloid V e pos′ D)
  act-polytabloid-column-group e pos pos′ r C rows p =
    AbelianGroup.trans W (act-polytabloid-conj e pos pos′ r C rows)
                         (polytabloid-reorder e pos′ p)

  -- r·e_t = ± wv (the sign bit sb), computed through some tableau pos′ of r t and some bag D
  -- equal to the conjugated list
  ConjFixesAt : ∀ {Col : Set} → (Fin ℓr → AbelianGroup.Carrier V) → (X → Fin ℓr × Col) →
    List (SPerm X) → SPerm X → Bool → AbelianGroup.Carrier W → Set _
  ConjFixesAt {Col} e pos C r sb wv = ∃ λ (pos′ : X → Fin ℓr × Col) → ∃ λ D →
      (∀ x → rowOf pos′ x ≡ rowIn pos r x)
    × Perm._↭_ (SPermSetoid n) (map (conj r) C) D
    × AbelianGroup._≈_ W (polytabloid V e pos′ D) (sg sb wv)

  -- the same with the sign and vector given as functions of the action of r
  ConjFixes : ∀ {Col : Set} → (Fin ℓr → AbelianGroup.Carrier V) → (X → Fin ℓr × Col) →
    List (SPerm X) → (SEnd → Bool) → (SEnd → AbelianGroup.Carrier W) → SPerm X → Set _
  ConjFixes e pos C s w r = ConjFixesAt e pos C r (s (actS X V r)) (w (actS X V r))

  conj-fixes-step : ∀ {Col : Set} (e : Fin ℓr → AbelianGroup.Carrier V)
    (pos : X → Fin ℓr × Col) C {r sb wv} → ConjFixesAt e pos C r sb wv →
    AbelianGroup._≈_ W (fun (actS X V r) (polytabloid V e pos C)) (sg sb wv)
  conj-fixes-step e pos C {r} (pos′ , D , rows , p , q) =
    AbelianGroup.trans W (act-polytabloid-column-group e pos pos′ r C rows p) q

  -- Column fixing of the Garnir terms, as required by Arithmetic.GarnirWiring.expansion-split
  column-fixing-conj : ∀ {Col : Set} (e : Fin ℓr → AbelianGroup.Carrier V)
    (pos : X → Fin ℓr × Col) C R (s : SEnd → Bool) (w : SEnd → AbelianGroup.Carrier W) →
    All (ConjFixes e pos C s w) R →
    ColumnFixing W (polytabloid V e pos C) s w (map (actS X V) R)
  column-fixing-conj e pos C R s w hyp = AllP.map⁺ {f = actS X V} (All.map (λ {r} h → conj-fixes-step e pos C {r} {s (actS X V r)} {w (actS X V r)} h) hyp)
