{-# OPTIONS --safe --without-K #-}

-- Straightening of polytabloids: for a partition shape, every polytabloid e_t of a
-- column-standard tableau t is a ℤ-combination of polytabloids of standard tableaux.
--
-- The theorem is `Arithmetic.PolytabloidStraightening.straighten-polytabloids` with its
-- `garnir` hypothesis discharged:
--   * `Arithmetic.RowDescent.row-descent`: a column-standard, non-row-standard tableau has a
--     row descent x = (c, i), y = (c+1, i) with t y < t x;
--   * `Arithmetic.GarnirGeometry`: column geometry and size count of the Garnir sets;
--   * `Arithmetic.GarnirConjFixes.conj-fixes-colstd`: r·e_t = ± e_{colstd (r t)};
--   * `young-in-column-group` below: the extended Young subgroup S_A × S_B lies in the column group
--     (uses `Arithmetic.SignedPermutationExtendSign.honest-extend`);
--   * `Arithmetic.GarnirStep.Garnir.garnir-step`: the Garnir expansion of e_t.
-- The polytabloid of t uses the position data `TableauPosBridge.pos t` and the column group of
-- `pos t`.  The representation is torsion free (needed for Garnir vanishing).
-- References: James, LNM 682, Thm 8.4 (the standard polytabloids span S^λ); Fulton, Young
-- Tableaux, §7.4.

module Arithmetic.StraightenPolytabloids where

open import Algebra.Bundles using (AbelianGroup)
open import Data.Bool.Base using (Bool)
import Data.Maybe.Base
open import Data.Empty using (⊥-elim)
open import Data.Fin.Base using (Fin; toℕ; _↑ˡ_; _↑ʳ_; splitAt)
import Data.Fin.Properties as FinP
import Data.Fin.Permutation as FP
open import Data.List.Base using (map; length)
import Data.Vec.Base
import Data.List.Relation.Unary.All as All
import Data.List.Relation.Unary.All.Properties as AllP
open import Data.Nat.Base using (ℕ; suc; _+_; _≤_) renaming (_<_ to _<ℕ_)
import Data.Nat.Properties as ℕP
open import Data.Nat.Properties using (_≟_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
import Data.Vec.Properties as VecP
open import Function.Bundles using (Inverse)
open import Level using (Level)
open import Relation.Binary.PropositionalEquality
open import Relation.Nullary.Decidable using (yes; no)
open import Relation.Nullary using (¬_; Dec)

open import Arithmetic.StraighteningSetoid using (ZModuleₛ; Straight; Step)
open import Arithmetic.ZActionModule using (ZAction; toZModule; functionAction)
open import Arithmetic.TorsionFreeCancellation using (TorsionFree)
open import Arithmetic.TorsionFreeFunction using (torsionFree-function)
open import Arithmetic.SignedPermutationAction using (SPerm)
open SPerm
open import Arithmetic.SignedPermutationExtend using (Emb; module Emb; extend; ext-just; ext-nothing)
open import Arithmetic.SignedPermutationExtendSign using (honest-extend)
open import Arithmetic.ColumnReadOrder using (Shape; size; cell; module Lex; module Tableaux)
open import Arithmetic.TableauBlocks using (cell-inj)
import Arithmetic.TableauPosBridge as TPB
open import Arithmetic.GarnirTableau using (colOf)
open import Arithmetic.GarnirWiring using (colLen)
open import Arithmetic.GarnirEmbedding using (garnirEmb)
open import Arithmetic.GarnirTerm using (vA; vB; values-unique; garnir-term)
open import Arithmetic.ShuffleTransversalGeneral using (H₀; H₀-Hok; Hok)
open import Arithmetic.ShuffleFactorisation using (A; BlockPres)
open import Arithmetic.ColumnGroup
  using (ColumnGroup; ColumnGroup-unique; ColumnGroup-cols; ∘-ColumnGroup; inv-ColumnGroup-right; ∈-ColumnGroup; Cok)
open import Arithmetic.RowDescent using (Descent; Partition; colLen-mono; cell-bound; row-descent)
import Arithmetic.GarnirGeometry as Geo
open import Arithmetic.GarnirConjFixes using (conj-fixes-colstd)
import Arithmetic.GarnirStep as GS
import Arithmetic.PolytabloidStraightening as PS
open import Arithmetic.PolytabloidVector using (polytabloid)
open import Arithmetic.SignedRepresentation using (module Representation; Representation; TabloidVectors; functions; functionVectors)

------------------------------------------------------------------------
-- The extended Young subgroup S_A × S_B lies in the column group

module _ {n : ℕ} {ℓ : ℕ} (a b : ℕ) (E : Emb (a + b) n) (pos : Fin n → Fin ℓ × ℕ)
         (cA cB : ℕ)
         (colA : ∀ i → colOf pos (Emb.ι E (i ↑ˡ b)) ≡ cA)
         (colB : ∀ j → colOf pos (Emb.ι E (a ↑ʳ j)) ≡ cB) where

  private
    to : ∀ {k} → SPerm (Fin k) → Fin k → Fin k
    to p = Inverse.to (π p)

    -- the column of ι z is cA on the first block and cB on the second
    colι : ∀ z → (toℕ z <ℕ a × colOf pos (Emb.ι E z) ≡ cA) ⊎ (¬ (toℕ z <ℕ a) × colOf pos (Emb.ι E z) ≡ cB)
    colι z = go (splitAt a z) refl
      where
      go : ∀ s → splitAt a z ≡ s →
           (toℕ z <ℕ a × colOf pos (Emb.ι E z) ≡ cA) ⊎ (¬ (toℕ z <ℕ a) × colOf pos (Emb.ι E z) ≡ cB)
      go (inj₁ i) q = inj₁ (subst (λ w → toℕ w <ℕ a) (FinP.splitAt⁻¹-↑ˡ q) (subst (_<ℕ a) (sym (FinP.toℕ-↑ˡ i b)) (FinP.toℕ<n i)) ,
                            subst (λ w → colOf pos (Emb.ι E w) ≡ cA) (FinP.splitAt⁻¹-↑ˡ q) (colA i))
      go (inj₂ j) q = inj₂ (subst (λ w → ¬ (toℕ w <ℕ a)) (FinP.splitAt⁻¹-↑ʳ q)
                              (λ lt → ℕP.≤⇒≯ (subst (a ≤_) (sym (FinP.toℕ-↑ʳ a j)) (ℕP.m≤m+n a (toℕ j))) lt) ,
                            subst (λ w → colOf pos (Emb.ι E w) ≡ cB) (FinP.splitAt⁻¹-↑ʳ q) (colB j))

    -- a block-preserving permutation keeps the column of ι z
    same : ∀ (h : SPerm (Fin (a + b))) → BlockPres a (to h) → ∀ z →
      colOf pos (Emb.ι E (Inverse.from (π h) z)) ≡ colOf pos (Emb.ι E z)
    same h bp z = go (colι (Inverse.from (π h) z)) (colι z)
      where
      toFrom : to h (Inverse.from (π h) z) ≡ z
      toFrom = FP.inverseʳ (π h)
      go : _ → _ → _
      go (inj₁ (_ , cu)) (inj₁ (_ , cz)) = trans cu (sym cz)
      go (inj₂ (_ , cu)) (inj₂ (_ , cz)) = trans cu (sym cz)
      go (inj₁ (Au , _)) (inj₂ (nAz , _)) =
        ⊥-elim (nAz (subst (λ w → toℕ w <ℕ a) toFrom (proj₁ (bp (Inverse.from (π h) z)) Au)))
      go (inj₂ (nAu , _)) (inj₁ (Az , _)) =
        ⊥-elim (nAu (proj₂ (bp (Inverse.from (π h) z)) (subst (λ w → toℕ w <ℕ a) (sym toFrom) Az)))

  young-in-column-group : ∀ h → Hok a b h → Cok _≟_ pos (extend E h)
  young-in-column-group h (hh , bp) = honest-extend E h hh , in-col
    where
    in-col : ∀ x → colOf pos (Inverse.from (π (extend E h)) x) ≡ colOf pos x
    in-col x = go (Emb.pre E x) refl
      where
      go : ∀ p → Emb.pre E x ≡ p → colOf pos (Inverse.from (π (extend E h)) x) ≡ colOf pos x
      go (Data.Maybe.Base.just a′) q =
        trans (cong (colOf pos) (ext-just E (Inverse.from (π h)) q))
          (trans (same h bp a′) (cong (colOf pos) (Emb.ι-pre E q)))
      go Data.Maybe.Base.nothing q = cong (colOf pos) (ext-nothing E (Inverse.from (π h)) q)

------------------------------------------------------------------------
-- Straightening for a partition shape

module _ {lc lv : Level} (cs : Shape) (P : Partition cs) (ρ : Representation (size cs) lc lv)
         (Z : ZAction (Representation.W ρ)) (tf : TorsionFree (Representation.W ρ))
         (T : TabloidVectors ρ (colLen cs 0)) where
  open Lex (size cs)
  open Tableaux (cell cs)
  private
    n = size cs
    M = toZModule Z

    rowBound : ∀ i → proj₂ (cell cs i) <ℕ colLen cs 0
    rowBound i = ℕP.<-≤-trans (cell-bound cs i) (colLen-mono cs P 0 (proj₁ (cell cs i)))

    pos : Tableau → Fin n → Fin (colLen cs 0) × ℕ
    pos = TPB.pos (cell cs) rowBound (cell-inj cs)

    CG : Tableau → _
    CG t = ColumnGroup _≟_ (pos t)

    e = PS.e cs ρ Z T pos CG

    -- the word of the tableau r·t of TableauPosBridge is that of the renamed tableau of GarnirTerm
    word-act : ∀ (r : SPerm (Fin n)) t →
      word (TPB.act (cell cs) rowBound (cell-inj cs) r t) ≡ Data.Vec.Base.map (Inverse.to (π r)) (word t)
    word-act r t = trans (VecP.tabulate-∘ (Inverse.to (π r)) (Data.Vec.Base.lookup (word t)))
                         (cong (Data.Vec.Base.map (Inverse.to (π r))) (VecP.tabulate∘lookup (word t)))

  private
    GarnirStep : ∀ t → ColumnStandard t → Set _
    GarnirStep t cst = Step M e (λ s → Standard (proj₁ s)) _≺_ (t , cst)

    -- the step at a given row descent
    step-at : ∀ t (cst : ColumnStandard t) → Descent cs t → GarnirStep t cst
    step-at t cst (c , x , y , cx , cy , rxy , ty<tx) =
        GS.Garnir.garnir-step cs ρ Z tf T (pos t) (TPB.pos-inj (cell cs) rowBound (cell-inj cs) t)
          c t cst x y cx cy rxy ty<tx c (suc c) (colLen cs c)
          (Geo.colA cs P rowBound c t cst x y cx cy rxy ty<tx)
          (Geo.colB cs P rowBound c t cst x y cx cy rxy ty<tx)
          (Geo.boundA cs P rowBound c t cst x y cx cy rxy ty<tx)
          (Geo.boundB cs P rowBound c t cst x y cx cy rxy ty<tx)
          (Geo.shape-big cs P rowBound c t cst x y cx cy rxy ty<tx)
          (CG t) (ColumnGroup-cols _≟_ (pos t)) (ColumnGroup-unique _≟_ (pos t))
          (λ {p} {q} → ∘-ColumnGroup _≟_ (pos t) {p} {q})
          (λ {p} → inv-ColumnGroup-right _≟_ (pos t) {p})
          (AllP.map⁺ (All.map (λ {h} hk → ∈-ColumnGroup _≟_ (pos t) {extend Es h}
                      (young-in-column-group (length Av) (length Bv) Es (pos t) c (suc c) colA′ colB′ h hk))
                   (H₀-Hok (length Av) (length Bv))))
          e (ZModuleₛ.refl M)
          (λ r → proj₁ (cf r))
          (λ r _ _ → proj₂ (cf r))
      where
      Av = vA cs c t cst x y cx cy rxy ty<tx
      Bv = vB cs c t cst x y cx cy rxy ty<tx
      Es = garnirEmb Av Bv (values-unique cs c t cst x y cx cy rxy ty<tx)
      colA′ = Geo.colA cs P rowBound c t cst x y cx cy rxy ty<tx
      colB′ = Geo.colB cs P rowBound c t cst x y cx cy rxy ty<tx
      gt = garnir-term cs c t cst x y cx cy rxy ty<tx
      cf = λ r → conj-fixes-colstd cs rowBound ρ T t (gt r) (extend Es r) (sym (word-act (extend Es r) t))

    step-unless : ∀ t (cst : ColumnStandard t) → ¬ Standard t → Dec (RowStandard t) → GarnirStep t cst
    step-unless t cst ns (yes rs) = ⊥-elim (ns (cst , rs))
    step-unless t cst ns (no nrs) = step-at t cst (row-descent cs P t nrs)

  -- The Garnir step at every column-standard, non-standard tableau
  garnir-at : ∀ u → ¬ Standard (proj₁ u) → Step M e (λ s → Standard (proj₁ s)) _≺_ u
  garnir-at (t , cst) ns = step-unless t cst ns (RowStandard? t)

  -- every polytabloid of a column-standard tableau is a ℤ-combination of standard ones
  straighten-all : ∀ u → Straight M e (λ s → Standard (proj₁ s)) _≺_ u
  straighten-all = PS.straighten-polytabloids cs ρ Z T pos CG garnir-at

-- The instance in the functions on entries, with the vector x ↦ e (r x) for the tabloid r.
-- These vectors are not independent: for the shape (2,2) every polytabloid is 0.
module _ {lc lv : Level} (cs : Shape) (P : Partition cs) (V : AbelianGroup lc lv)
         (Z : ZAction V) (tf : TorsionFree V) (e : Fin (colLen cs 0) → AbelianGroup.Carrier V) where

  straighten-functions = straighten-all cs P (functions V) (functionAction (Fin (size cs)) Z)
                           (torsionFree-function V tf) (functionVectors V e)
