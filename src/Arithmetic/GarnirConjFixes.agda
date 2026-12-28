{-# OPTIONS --safe --without-K #-}

-- The `ConjFixesAt` data of the Garnir terms.
--
-- For a tableau t and any permutation r of the entries, r·e_t = ± e_{colstd (r t)}, where
-- e_u is the polytabloid of u over its own column group.  Proof:
--   1. r·e_t = e_{rt} over the column group of r t (Arithmetic.PolytabloidConjugation,
--      Arithmetic.ColumnGroupConjugation.conj-ColumnGroup);
--   2. e_{colstd (rt)} = sgn c₀ · e_{rt} over the column group of r t
--      (Arithmetic.ColumnGroupStandardise.colstd-polytabloid);
--   3. the column group of colstd u has the same members as that of u, since colstd keeps
--      every entry in its column, and e_u depends only on the rows of u and on the bag C.
-- Reference: James, LNM 682, Lemma 8.1 and Thm 8.4.

module Arithmetic.GarnirConjFixes where

open import Algebra.Bundles using (AbelianGroup)
open import Data.Fin.Base using (Fin)
import Data.Fin.Permutation as FP
open import Data.Bool.Base using (Bool)
open import Data.List.Base using (List; map)
import Data.List.Membership.Setoid as Membership
import Data.List.Membership.Setoid.Properties as MemP
import Data.List.Relation.Binary.Permutation.Setoid as Perm
open import Data.Nat.Base using (ℕ)
open import Data.Nat.Properties using (_≟_)
open import Data.Product.Base using (∃; _×_; _,_; proj₁; proj₂)
open import Function.Bundles using (Inverse)
open import Relation.Binary.PropositionalEquality

open import Arithmetic.SignedEndomorphismSum using (module Signed)
open import Arithmetic.SignedPermutationAction using (SPerm)
open SPerm
open import Arithmetic.SignedPermutationList using (SPermSetoid)
open import Arithmetic.GarnirTableau using (colOf; rowOf; rowIn)
open import Arithmetic.ColumnReadOrder using (Shape; size; cell; module Tableaux)
open import Arithmetic.TableauBlocks using (cell-inj)
open import Arithmetic.TableauColumnStandardise using (colstd; colstdW)
import Arithmetic.TableauPosBridge as TPB
open import Arithmetic.ColumnGroup using (ColumnGroup; ColumnGroup-unique; ColumnGroup-∈; ∈-ColumnGroup)
open import Arithmetic.ColumnGroupConjugation using (conj-ColumnGroup)
open import Arithmetic.ColumnGroupStandardise using (σ₀; σ₀-cols; σ₀-word; pos-word; colstd-polytabloid)
open import Arithmetic.UniqueListPermutation using (bag⇒↭)
open import Arithmetic.PolytabloidVector using (polytabloid)
open import Arithmetic.SignedRepresentation using (module Representation; Representation; module TabloidVectors; TabloidVectors)
open import Arithmetic.PolytabloidColumnSign using (signed-sum-cong-v)
open import Arithmetic.PolytabloidConjugation using (ConjFixesAt; polytabloid-reorder; conj)

-- For any two position functions p, q with the same columns. The tableaux enter only below: with
-- variables here, the positions of a tableau are not normalised.
module _ {n ℓ : ℕ} where
  private
    S = SPermSetoid n

    CG : (Fin n → Fin ℓ × ℕ) → List (SPerm (Fin n))
    CG = ColumnGroup _≟_

  -- two position functions with the same columns have the same column group
  ColumnGroup-cols-↭ : ∀ (p q : Fin n → Fin ℓ × ℕ) → (∀ x → colOf p x ≡ colOf q x) → Perm._↭_ S (CG p) (CG q)
  ColumnGroup-cols-↭ p q eq = bag⇒↭ S (ColumnGroup-unique _≟_ p) (ColumnGroup-unique _≟_ q)
    (λ {z} m → go p q eq m) (λ {z} m → go q p (λ x → sym (eq x)) m)
    where
    go : ∀ (p q : Fin n → Fin ℓ × ℕ) → (∀ x → colOf p x ≡ colOf q x) → ∀ {z} →
         Membership._∈_ S z (CG p) → Membership._∈_ S z (CG q)
    go p q eq {z} m = let h , c = ColumnGroup-∈ _≟_ p m in
      ∈-ColumnGroup _≟_ q {z} (h , λ x → trans (sym (eq (Inverse.from (π z) x))) (trans (c x) (eq x)))

  module _ {c ℓv} (ρ : Representation n c ℓv) (T : TabloidVectors ρ ℓ) where
    open Representation ρ using (W; act)
    open TabloidVectors T using (vec-cong)
    open Signed W
    private
      module W = AbelianGroup W

    -- the polytabloid of p over its own column group depends only on the values of p
    polytabloid-cong : ∀ (p q : Fin n → Fin ℓ × ℕ) → (∀ x → p x ≡ q x) →
      polytabloid ρ T p (CG p) W.≈ polytabloid ρ T q (CG q)
    polytabloid-cong p q eq = W.trans
      (signed-sum-cong-v W (map act (CG p)) (vec-cong (λ x → cong proj₁ (eq x))))
      (polytabloid-reorder ρ T q (ColumnGroup-cols-↭ p q (λ x → cong proj₂ (eq x))))

    -- p′: positions of r t; q: positions of its column standardisation; q′: another copy of q
    conj-fixes-positions : ∀ (p p′ q q′ : Fin n → Fin ℓ × ℕ) (r : SPerm (Fin n)) (sb : Bool) →
      (∀ x → rowOf p′ x ≡ rowIn p r x) → Perm._↭_ S (map (conj r) (CG p)) (CG p′) →
      (∀ x → colOf q x ≡ colOf p′ x) → (∀ x → q′ x ≡ q x) →
      polytabloid ρ T q (CG p′) W.≈ sg sb (polytabloid ρ T p′ (CG p′)) →
      ConjFixesAt ρ T p (CG p) r sb (polytabloid ρ T q′ (CG q′))
    conj-fixes-positions p p′ q q′ r sb rows conj↭ cols same h =
      p′ , CG p′ , rows , conj↭ ,
      W.trans (W.sym (sg-sg sb _))
        (sg-cong sb (W.trans (W.sym h)
          (W.trans (polytabloid-reorder ρ T q (ColumnGroup-cols-↭ p′ q (λ x → sym (cols x))))
                   (W.sym (polytabloid-cong q′ q same)))))

module _ (cs : Shape) {ℓ : ℕ} (rowBound : ∀ i → proj₂ (cell cs i) Data.Nat.Base.< ℓ) where
  open Tableaux (cell cs)

  private
    n = size cs
    pos = TPB.pos (cell cs) rowBound (cell-inj cs)
    tact = TPB.act (cell cs) rowBound (cell-inj cs)
    CG : Tableau → _
    CG t = ColumnGroup _≟_ (pos t)

  -- colstd keeps every entry in its column
  colstd-col : ∀ t x → colOf (pos (colstd cs t)) x ≡ colOf (pos t) x
  colstd-col t x =
    trans (cong proj₂ (pos-word cs rowBound (colstd cs t) (tact (σ₀ cs rowBound t) t) (σ₀-word cs rowBound t) x))
      (trans (TPB.cols-act (cell cs) rowBound (cell-inj cs) (σ₀ cs rowBound t) t x)
             (σ₀-cols cs rowBound t x))

  module _ {c ℓv} (ρ : Representation n c ℓv) (T : TabloidVectors ρ ℓ) where
    open Representation ρ using (W; act)
    open Signed W using (SEnd)

    -- e_u over its own column group depends only on the word of u
    polytabloid-word : ∀ (u v : Tableau) → word u ≡ word v →
      AbelianGroup._≈_ W (polytabloid ρ T (pos u) (CG u)) (polytabloid ρ T (pos v) (CG v))
    polytabloid-word u v eq = polytabloid-cong ρ T (pos u) (pos v) (pos-word cs rowBound u v eq)

    -- r·e_t = ± e_{colstd u} for every u with the word of r t
    conj-fixes-colstd : ∀ (t u : Tableau) (r : SPerm (Fin n)) → word u ≡ word (tact r t) →
      ∃ λ sb → ConjFixesAt ρ T (pos t) (CG t) r sb (polytabloid ρ T (pos (colstd cs u)) (CG (colstd cs u)))
    conj-fixes-colstd t u r eq =
      let c₀ , h = colstd-polytabloid cs rowBound ρ T (tact r t) in
      SEnd.sgn (act c₀) ,
      conj-fixes-positions ρ T (pos t) (pos (tact r t)) (pos (colstd cs (tact r t))) (pos (colstd cs u))
        r (SEnd.sgn (act c₀))
        (TPB.rows-act (cell cs) rowBound (cell-inj cs) r t)
        (conj-ColumnGroup (cell cs) rowBound (cell-inj cs) r t)
        (colstd-col (tact r t))
        (pos-word cs rowBound (colstd cs u) (colstd cs (tact r t)) (cong (colstdW cs) eq))
        h
