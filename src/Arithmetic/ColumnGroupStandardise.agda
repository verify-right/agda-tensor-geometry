{-# OPTIONS --safe --without-K #-}

-- Column-standardisation is a column permutation.
--
-- For a tableau t, `colstd cs t` (Arithmetic.TableauColumnStandardise) sorts the entries of
-- every column.  The permutation c₀ of the entries sending the entry at each reading position
-- of t to the entry at the same position of colstd t keeps every entry in its column, so
-- c₀ ∈ ColumnGroup t and colstd t = c₀·t.  Then
-- Arithmetic.PolytabloidColumnSign.polytabloid-column-sign gives e_{colstd t} = sgn c₀ · e_t
-- (James, LNM 682, Lemma 8.1 / Fulton, Young Tableaux, §7.4).
--   * colRearr-col : if w′ rearranges w inside every column block, the entry at position j of
--     w′ occurs in w at a position of the same column;
--   * colstd-in-column-group : the permutation c₀ and the word equality word (colstd t) ≡ word (c₀·t).

module Arithmetic.ColumnGroupStandardise where

open import Data.Fin.Base using (Fin; _↑ˡ_; _↑ʳ_; splitAt)
import Data.Fin.Properties as FinP
import Data.Fin.Permutation as FP
open import Data.List.Base using ([]; _∷_)
open import Data.Nat.Base using (ℕ; suc; _+_) renaming (_<_ to _<ℕ_)
open import Data.Nat.Properties using (_≟_)
open import Data.Product.Base using (∃; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (tt)
open import Data.Vec.Base using (Vec; lookup; take; drop; _++_; tabulate; toList)
import Data.Vec.Properties as VecP
import Data.Vec.Membership.Propositional.Properties as VMem
import Data.Vec.Relation.Unary.Any as VAny
import Data.Vec.Relation.Unary.Any.Properties as VAnyP
import Data.List.Relation.Binary.Permutation.Propositional.Properties as PermP
open import Data.List.Relation.Binary.Permutation.Propositional using (↭-sym)
open import Function.Bundles using (Inverse; mk↔ₛ′)
open import Relation.Binary.PropositionalEquality

open import Arithmetic.SignedPermutationAction using (SPerm)
open SPerm
open import Arithmetic.PermutationSign using (sgnB)
open import Arithmetic.ColumnReadOrder using (Shape; size; cell; module Tableaux)
open import Arithmetic.TableauBlocks using (cell-inj)
open import Arithmetic.TableauColumnStandardise
  using (colstd; colstd-rearranges; ColRearr)
open import Arithmetic.ColumnGroup using (ColumnGroup; ∈-ColumnGroup; ColumnGroup-unique; ∘-ColumnGroup; inv-ColumnGroup-left)
import Arithmetic.TableauPosBridge as TPB
open import Arithmetic.GarnirTableau using (colOf)
open import Algebra.Bundles using (AbelianGroup)
import Algebra.Construct.Pointwise as PW-Ab
open import Arithmetic.SignedEndomorphismSum using (module Signed)
open import Arithmetic.SignedPermutationAction using (actS)
open import Arithmetic.PolytabloidVector using (polytabloid)
open import Arithmetic.PolytabloidColumnSign using (polytabloid-column-sign)
open import Arithmetic.RightTranslationClosed using (right-translation-↭)
import Data.List.Membership.Setoid as Membership
open import Arithmetic.SignedPermutationList using (SPermSetoid)

private
  colC : (cs : Shape) → Fin (size cs) → ℕ
  colC cs i = proj₁ (cell cs i)

  split : ∀ h m (j : Fin (h + m)) → (∃ λ k → k ↑ˡ m ≡ j) ⊎ (∃ λ i → h ↑ʳ i ≡ j)
  split h m j with splitAt h j in e
  ... | inj₁ k = inj₁ (k , FinP.splitAt⁻¹-↑ˡ e)
  ... | inj₂ i = inj₂ (i , FinP.splitAt⁻¹-↑ʳ e)

  colC-↑ˡ : ∀ h cs (k : Fin h) → colC (h ∷ cs) (k ↑ˡ size cs) ≡ 0
  colC-↑ˡ h cs k rewrite FinP.splitAt-↑ˡ h k (size cs) = refl

  colC-↑ʳ : ∀ h cs (i : Fin (size cs)) → colC (h ∷ cs) (h ↑ʳ i) ≡ suc (colC cs i)
  colC-↑ʳ h cs i rewrite FinP.splitAt-↑ʳ h (size cs) i = refl

-- the entry at position j of w′ occurs in w at a position of the same column
colRearr-col : ∀ {n} cs (w w′ : Vec (Fin n) (size cs)) → ColRearr cs w w′ →
  ∀ j → ∃ λ i → lookup w i ≡ lookup w′ j × colC cs i ≡ colC cs j
colRearr-col [] w w′ _ ()
colRearr-col {n} (h ∷ cs) w w′ (perm , rest) j with split h (size cs) j
... | inj₁ (k , refl) = (k′ ↑ˡ size cs) , trans (lw k′) (trans (sym xk′) (sym (lw′ k))) ,
                        trans (colC-↑ˡ h cs k′) (sym (colC-↑ˡ h cs k))
  where
  open import Data.Vec.Membership.Propositional using () renaming (_∈_ to _∈ₚ_)
  lw : ∀ k → lookup w (k ↑ˡ size cs) ≡ lookup (take h w) k
  lw k = trans (cong (λ v → lookup v (k ↑ˡ size cs)) (sym (VecP.take++drop≡id h w)))
               (VecP.lookup-++ˡ (take h w) (drop h w) k)
  lw′ : ∀ k → lookup w′ (k ↑ˡ size cs) ≡ lookup (take h w′) k
  lw′ k = trans (cong (λ v → lookup v (k ↑ˡ size cs)) (sym (VecP.take++drop≡id h w′)))
               (VecP.lookup-++ˡ (take h w′) (drop h w′) k)
  -- the entry lies in the block of w
  mem : lookup (take h w′) k ∈ₚ take h w
  mem = VMem.∈-toList⁻ (PermP.∈-resp-↭ (↭-sym perm) (VMem.∈-toList⁺ (VMem.∈-lookup k (take h w′))))
  k′ : Fin h
  k′ = VAny.index mem
  xk′ : lookup (take h w′) k ≡ lookup (take h w) k′
  xk′ = VAnyP.lookup-index mem
... | inj₂ (i , refl) with colRearr-col cs (drop h w) (drop h w′) rest i
...   | i′ , e , ce = (h ↑ʳ i′) ,
        trans (lw i′) (trans e (sym (lw′ i))) ,
        trans (colC-↑ʳ h cs i′) (trans (cong suc ce) (sym (colC-↑ʳ h cs i)))
  where
  lw : ∀ k → lookup w (h ↑ʳ k) ≡ lookup (drop h w) k
  lw k = trans (cong (λ v → lookup v (h ↑ʳ k)) (sym (VecP.take++drop≡id h w)))
               (VecP.lookup-++ʳ (take h w) (drop h w) k)
  lw′ : ∀ k → lookup w′ (h ↑ʳ k) ≡ lookup (drop h w′) k
  lw′ k = trans (cong (λ v → lookup v (h ↑ʳ k)) (sym (VecP.take++drop≡id h w′)))
               (VecP.lookup-++ʳ (take h w′) (drop h w′) k)

module _ (cs : Shape) {ℓ : ℕ} (rowBound : ∀ i → proj₂ (cell cs i) <ℕ ℓ) where
  open Tableaux (cell cs)

  private
    pos = TPB.pos (cell cs) rowBound (cell-inj cs)
    at = TPB.at (cell cs) rowBound (cell-inj cs)
    at-entry = TPB.at-entry (cell cs) rowBound (cell-inj cs)
    at-unique = TPB.at-unique (cell cs) rowBound (cell-inj cs)

    -- the permutation sending the entry at each reading position of t to that of colstd t
    toσ : Tableau → Fin (size cs) → Fin (size cs)
    toσ t x = entry (colstd cs t) (at t x)

    fromσ : Tableau → Fin (size cs) → Fin (size cs)
    fromσ t y = entry t (at (colstd cs t) y)

    inv₁ : ∀ t y → toσ t (fromσ t y) ≡ y
    inv₁ t y = trans (cong (entry (colstd cs t)) (at-unique t (at (colstd cs t) y) (fromσ t y) refl))
                     (at-entry (colstd cs t) y)

    inv₂ : ∀ t x → fromσ t (toσ t x) ≡ x
    inv₂ t x = trans (cong (entry t) (at-unique (colstd cs t) (at t x) (toσ t x) refl)) (at-entry t x)

  σ₀ : Tableau → SPerm (Fin (size cs))
  π    (σ₀ t) = mk↔ₛ′ (toσ t) (fromσ t) (inv₁ t) (inv₂ t)
  sign (σ₀ t) = sgnB (toσ t)

  -- c₀ keeps every entry in its column
  σ₀-cols : ∀ t x → colOf (pos t) (fromσ t x) ≡ colOf (pos t) x
  σ₀-cols t x with colRearr-col cs (word t) (word (colstd cs t)) (colstd-rearranges cs t) (at (colstd cs t) x)
  ... | i , e , ce = trans (cong col (at-unique t j (fromσ t x) refl))
        (trans (sym ce) (cong col (sym (at-unique t i x (trans e (at-entry (colstd cs t) x))))))
    where j = at (colstd cs t) x

  -- colstd t is the action of c₀ on the word of t
  σ₀-word : ∀ t → word (colstd cs t) ≡ word (TPB.act (cell cs) rowBound (cell-inj cs) (σ₀ t) t)
  σ₀-word t = trans (sym (VecP.tabulate∘lookup (word (colstd cs t))))
    (VecP.tabulate-cong (λ i → cong (entry (colstd cs t)) (sym (at-unique t i (entry t i) refl))))

  colstd-in-column-group : ∀ t → ∃ λ c₀ →
    Membership._∈_ (SPermSetoid (size cs)) c₀ (ColumnGroup _≟_ (pos t))
    × word (colstd cs t) ≡ word (TPB.act (cell cs) rowBound (cell-inj cs) c₀ t)
  colstd-in-column-group t = σ₀ t , ∈-ColumnGroup _≟_ (pos t) {σ₀ t} (refl , σ₀-cols t) , σ₀-word t

  -- equal words give equal positions
  pos-word : ∀ s s′ → word s ≡ word s′ → ∀ x → pos s x ≡ pos s′ x
  pos-word s s′ eq x = TPB.pos-cong (cell cs) rowBound (cell-inj cs) s s′
    (sym (at-unique s′ (at s x) x (trans (sym (cong (λ v → lookup v (at s x)) eq)) (at-entry s x))))

  -- e_{colstd t} = sgn c₀ · e_t, the polytabloids taken over the column group of t
  module _ {c ℓv} (V : AbelianGroup c ℓv) (e : Fin ℓ → AbelianGroup.Carrier V) where
    open Signed (PW-Ab.abelianGroup (Fin (size cs)) V)
    open SEnd
    colstd-polytabloid : ∀ t → ∃ λ c₀ →
      AbelianGroup._≈_ (PW-Ab.abelianGroup (Fin (size cs)) V)
        (polytabloid V e (pos (colstd cs t)) (ColumnGroup _≟_ (pos t)))
        (sg (sgn (actS (Fin (size cs)) V c₀)) (polytabloid V e (pos t) (ColumnGroup _≟_ (pos t))))
    colstd-polytabloid t = σ₀ t , polytabloid-column-sign V e (pos t) (pos (colstd cs t)) (σ₀ t)
      (ColumnGroup _≟_ (pos t))
      (λ x → trans (cong proj₁ (pos-word (colstd cs t) (TPB.act (cell cs) rowBound (cell-inj cs) (σ₀ t) t) (σ₀-word t) x))
                   (TPB.rows-act (cell cs) rowBound (cell-inj cs) (σ₀ t) t x))
      (right-translation-↭ (ColumnGroup _≟_ (pos t)) (ColumnGroup-unique _≟_ (pos t))
        (∘-ColumnGroup _≟_ (pos t)) (inv-ColumnGroup-left _≟_ (pos t))
        (∈-ColumnGroup _≟_ (pos t) {σ₀ t} (refl , σ₀-cols t)))
