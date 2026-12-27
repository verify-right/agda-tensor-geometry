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
open import Data.List.Base using (map)
import Data.List.Membership.Setoid as Membership
import Data.List.Membership.Setoid.Properties as MemP
import Data.List.Relation.Binary.Permutation.Setoid as Perm
open import Data.Nat.Base using (ℕ)
open import Data.Nat.Properties using (_≟_)
open import Data.Product.Base using (∃; _×_; _,_; proj₁; proj₂)
open import Function.Bundles using (Inverse)
open import Relation.Binary.PropositionalEquality
import Algebra.Construct.Pointwise as PW-Ab

open import Arithmetic.SignedEndomorphismSum using (module Signed)
open import Arithmetic.SignedPermutationAction using (SPerm; actS)
open SPerm
open import Arithmetic.SignedPermutationList using (SPermSetoid)
open import Arithmetic.GarnirTableau using (colOf; rowOf)
open import Arithmetic.ColumnReadOrder using (Shape; size; cell; module Tableaux)
open import Arithmetic.TableauBlocks using (cell-inj)
open import Arithmetic.TableauColumnStandardise using (colstd; colstdW)
import Arithmetic.TableauPosBridge as TPB
open import Arithmetic.ColumnGroup using (ColumnGroup; ColumnGroup-unique; ColumnGroup-∈; ∈-ColumnGroup)
open import Arithmetic.ColumnGroupConjugation using (conj-ColumnGroup)
open import Arithmetic.ColumnGroupStandardise using (σ₀; σ₀-cols; σ₀-word; pos-word; colstd-polytabloid)
open import Arithmetic.UniqueListPermutation using (bag⇒↭)
open import Arithmetic.PolytabloidVector using (polytabloid)
open import Arithmetic.PolytabloidColumnSign using (signed-sum-cong-v)
open import Arithmetic.PolytabloidConjugation using (ConjFixesAt; polytabloid-reorder)
open import Arithmetic.GarnirAssemblySetoid using ()

module _ (cs : Shape) {ℓ : ℕ} (rowBound : ∀ i → proj₂ (cell cs i) Data.Nat.Base.< ℓ) where
  open Tableaux (cell cs)

  private
    n = size cs
    pos = TPB.pos (cell cs) rowBound (cell-inj cs)
    act = TPB.act (cell cs) rowBound (cell-inj cs)
    S = SPermSetoid n
    CG : Tableau → _
    CG t = ColumnGroup _≟_ (pos t)

  -- colstd keeps every entry in its column
  colstd-col : ∀ t x → colOf (pos (colstd cs t)) x ≡ colOf (pos t) x
  colstd-col t x =
    trans (cong proj₂ (pos-word cs rowBound (colstd cs t) (act (σ₀ cs rowBound t) t) (σ₀-word cs rowBound t) x))
      (trans (TPB.cols-act (cell cs) rowBound (cell-inj cs) (σ₀ cs rowBound t) t x)
             (σ₀-cols cs rowBound t x))

  -- two position functions with the same columns have the same column group
  ColumnGroup-cols-↭ : ∀ (p q : Fin n → Fin ℓ × ℕ) → (∀ x → colOf p x ≡ colOf q x) →
    Perm._↭_ S (ColumnGroup _≟_ p) (ColumnGroup _≟_ q)
  ColumnGroup-cols-↭ p q eq = bag⇒↭ S (ColumnGroup-unique _≟_ p) (ColumnGroup-unique _≟_ q)
    (λ {z} m → go p q eq m) (λ {z} m → go q p (λ x → sym (eq x)) m)
    where
    go : ∀ (p q : Fin n → Fin ℓ × ℕ) → (∀ x → colOf p x ≡ colOf q x) → ∀ {z} →
         Membership._∈_ S z (ColumnGroup _≟_ p) → Membership._∈_ S z (ColumnGroup _≟_ q)
    go p q eq {z} m with ColumnGroup-∈ _≟_ p m
    ... | h , c = ∈-ColumnGroup _≟_ q {z} (h , λ x → trans (sym (eq (Inverse.from (π z) x))) (trans (c x) (eq x)))

  module _ {c ℓv} (V : AbelianGroup c ℓv) (e : Fin ℓ → AbelianGroup.Carrier V) where
    private
      W = PW-Ab.abelianGroup (Fin n) V
    open Signed W
    open SEnd

    -- e_u over its own column group depends only on the word of u
    polytabloid-word : ∀ (u v : Tableau) → word u ≡ word v →
      AbelianGroup._≈_ W (polytabloid V e (pos u) (CG u)) (polytabloid V e (pos v) (CG v))
    polytabloid-word u v eq =
      AbelianGroup.trans W
        (signed-sum-cong-v W (map (actS (Fin n) V) (CG u))
           (λ x → AbelianGroup.reflexive V (cong e (cong proj₁ (pos-word cs rowBound u v eq x)))))
        (polytabloid-reorder V e (pos v)
           (ColumnGroup-cols-↭ (pos u) (pos v) (λ x → cong proj₂ (pos-word cs rowBound u v eq x))))

    -- r·e_t = ± e_{colstd u} for every u with the word of r t
    conj-fixes-colstd : ∀ (t u : Tableau) (r : SPerm (Fin n)) → word u ≡ word (act r t) →
      ∃ λ sb → ConjFixesAt V e (pos t) (CG t) r sb (polytabloid V e (pos (colstd cs u)) (CG (colstd cs u)))
    conj-fixes-colstd t u r eq with colstd-polytabloid cs rowBound V e (act r t)
    ... | c₀ , h = sgn (actS (Fin n) V c₀) ,
      pos (act r t) , CG (act r t) ,
      TPB.rows-act (cell cs) rowBound (cell-inj cs) r t ,
      conj-ColumnGroup (cell cs) rowBound (cell-inj cs) r t ,
      AbelianGroup.trans W (AbelianGroup.sym W (sg-sg (sgn (actS (Fin n) V c₀)) _))
        (sg-cong (sgn (actS (Fin n) V c₀))
          (AbelianGroup.trans W (AbelianGroup.sym W h)
            (AbelianGroup.trans W
              (polytabloid-reorder V e (pos (colstd cs (act r t)))
                 (ColumnGroup-cols-↭ (pos (act r t)) (pos (colstd cs (act r t)))
                    (λ x → sym (colstd-col (act r t) x))))
              (AbelianGroup.sym W (polytabloid-word (colstd cs u) (colstd cs (act r t))
                 (cong (colstdW cs) eq))))))
