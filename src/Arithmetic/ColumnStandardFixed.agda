{-# OPTIONS --safe --without-K #-}

-- Column-standardisation fixes a column-standard tableau.
--
-- Converse of `colstdW-ColStd` (Arithmetic.TableauColumnStandardise): insertion sort fixes a
-- sorted vector, and a column-standard word has every column block sorted (descending in
-- reading order, since the reading order is bottom up).
--
--   sortV-fixes  : Sorted S → sortV S ≡ S
--   colstdW-fixes: ColStdW cs w → colstdW cs w ≡ w
--   colstd-fixes : ColumnStandard t → colstdW cs (word t) ≡ word t

module Arithmetic.ColumnStandardFixed where

open import Data.Fin.Base using (Fin; zero; suc; toℕ; _<_; _≤_; _↑ˡ_; _↑ʳ_)
open import Data.Fin.Properties using (_≤?_; toℕ<n)
open import Data.Nat.Base using (ℕ; _+_; _∸_; s≤s) renaming (suc to sucℕ; _<_ to _<ℕ_)
open import Data.Nat.Properties using (∸-monoʳ-<; suc-injective; <⇒≤)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Vec.Base using (Vec; []; _∷_; _++_; take; drop; lookup)
open import Data.Vec.Properties using (take++drop≡id; lookup-++ˡ; lookup-++ʳ)
open import Data.Vec.Relation.Unary.All using (All; []; _∷_)
open import Data.Vec.Relation.Unary.AllPairs using (AllPairs; []; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst; subst₂)
open import Relation.Nullary.Decidable using (yes; no)
import Data.List.Base as L
open import Data.Fin.Properties using (splitAt-↑ˡ; splitAt-↑ʳ)

open import Arithmetic.ColumnReadOrder using (Shape; size; cell; module Tableaux)
open import Arithmetic.TableauColumnStandardise

module _ {n : ℕ} where
  open Sort {n}

  -- sorted vectors are fixed by insertion sort
  sortV-fixes : ∀ {m} {S : Vec (Fin n) m} → Sorted S → sortV S ≡ S
  sortV-fixes {S = []} _ = refl
  sortV-fixes {S = x ∷ S} (hx ∷ sS) rewrite sortV-fixes sS = ins-fixes S hx
    where
      ins-fixes : ∀ {m} (S : Vec (Fin n) m) → All (λ y → y ≤ x) S → ins x S ≡ x ∷ S
      ins-fixes [] _ = refl
      ins-fixes (s ∷ S) (s≤x ∷ _) with s ≤? x
      ... | yes _ = refl
      ... | no ¬s≤x = Data.Empty.⊥-elim (¬s≤x s≤x)
        where import Data.Empty

  -- sortedness from the pointwise condition
  sorted-from-lookup : ∀ {m} (S : Vec (Fin n) m) →
    (∀ i j → toℕ i <ℕ toℕ j → lookup S j ≤ lookup S i) → Sorted S
  sorted-from-lookup [] _ = []
  sorted-from-lookup (x ∷ S) f =
    all-from (λ j → f zero (suc j) (s≤s Data.Nat.Base.z≤n)) ∷
    sorted-from-lookup S (λ i j i<j → f (suc i) (suc j) (s≤s i<j))
    where
      all-from : ∀ {m} {S : Vec (Fin n) m} → (∀ j → lookup S j ≤ x) → All (λ y → y ≤ x) S
      all-from {S = []} _ = []
      all-from {S = _ ∷ S} g = g zero ∷ all-from (λ j → g (suc j))

  colstdW-fixes : ∀ cs (w : Vec (Fin n) (size cs)) → ColStdW cs w → colstdW cs w ≡ w
  colstdW-fixes L.[] w _ = refl
  colstdW-fixes (h L.∷ cs) w c =
    trans (cong₂ _++_ blockfix (colstdW-fixes cs (drop h w) rest)) (take++drop≡id h w)
    where
      lk : ∀ i → lookup w i ≡ lookup (take h w ++ drop h w) i
      lk i = cong (λ v → lookup v i) (sym (take++drop≡id h w))

      cellL : ∀ (k : Fin h) → cell (h L.∷ cs) (k ↑ˡ size cs) ≡ (0 , h ∸ sucℕ (toℕ k))
      cellL k rewrite splitAt-↑ˡ h k (size cs) = refl

      cellR : ∀ (j : Fin (size cs)) → cell (h L.∷ cs) (h ↑ʳ j) ≡ (sucℕ (proj₁ (cell cs j)) , proj₂ (cell cs j))
      cellR j rewrite splitAt-↑ʳ h (size cs) j = refl

      lkL : ∀ (k : Fin h) → lookup w (k ↑ˡ size cs) ≡ lookup (take h w) k
      lkL k = trans (lk (k ↑ˡ size cs)) (lookup-++ˡ (take h w) (drop h w) k)

      blockfix : sortV (take h w) ≡ take h w
      blockfix = sortV-fixes (sorted-from-lookup (take h w) λ i j i<j →
        <⇒≤ (step i j i<j))
        where
          step : ∀ i j → toℕ i <ℕ toℕ j → lookup (take h w) j < lookup (take h w) i
          step i j i<j = subst₂ _<_ (lkL j) (lkL i) (c (j ↑ˡ size cs) (i ↑ˡ size cs) colEq rowLt)
            where
              colEq = trans (cong proj₁ (cellL j)) (sym (cong proj₁ (cellL i)))
              rowLt = subst₂ _<ℕ_ (sym (cong proj₂ (cellL j))) (sym (cong proj₂ (cellL i)))
                        (∸-monoʳ-< (s≤s i<j) (toℕ<n j))

      rest : ColStdW cs (drop h w)
      rest i j ce lt = subst₂ _<_ (lkR i) (lkR j) (c (h ↑ʳ i) (h ↑ʳ j) colEq rowLt)
        where
          lkR : ∀ (k : Fin (size cs)) → lookup w (h ↑ʳ k) ≡ lookup (drop h w) k
          lkR k = trans (lk (h ↑ʳ k)) (lookup-++ʳ (take h w) (drop h w) k)
          colEq = trans (cong proj₁ (cellR i)) (trans (cong sucℕ ce) (sym (cong proj₁ (cellR j))))
          rowLt = subst₂ _<ℕ_ (sym (cong proj₂ (cellR i))) (sym (cong proj₂ (cellR j))) lt

module _ (cs : Shape) where
  open Tableaux (cell cs)

  -- (R1) column-standardisation fixes a column-standard tableau
  colstd-fixes : ∀ t → ColumnStandard t → colstdW cs (word t) ≡ word t
  colstd-fixes t cst = colstdW-fixes cs (word t) cst
