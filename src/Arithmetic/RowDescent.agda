{-# OPTIONS --safe --without-K #-}

-- A tableau of a partition shape that is not row standard has a row descent between
-- adjacent columns.
--
-- Shapes are lists of column lengths (Arithmetic.ColumnReadOrder).  `Partition cs` says that
-- column c+1 is not longer than column c.  Then a cell (c, r) of a non-top-row-standard
-- tableau with a smaller entry further right in its row yields adjacent cells
--     x = (c, r),  y = (c+1, r),  entry t y < entry t x,
-- by walking along row r: the cells in between exist because columns are weakly decreasing.
-- Column standardness is not needed.  This is the descent that Arithmetic.GarnirStep starts from.

module Arithmetic.RowDescent where

open import Data.Fin.Base using (Fin; _<_; toℕ; fromℕ<; _↑ˡ_; _↑ʳ_)
open import Data.Fin.Properties using (all?; toℕ<n; toℕ-fromℕ<; ¬∀⟶∃¬; <-cmp; <-trans)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _∸_; _≤_; z≤n; s≤s)
  renaming (_<_ to _<ℕ_)
import Data.Nat.Properties as ℕP
import Data.Fin.Properties as FinP
open import Data.Product.Base using (Σ; ∃; ∃₂; _×_; _,_; proj₁; proj₂; map₁)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.List.Base using (List; []; _∷_)
open import Data.Vec.Base using (lookup)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary.Decidable using (Dec; yes; no; _→?_)
open import Relation.Nullary.Negation.Core using (¬_; contradiction)

open import Arithmetic.ColumnReadOrder using (Shape; size; cell; module Tableaux)
open import Arithmetic.TableauBlocks using (cell-↑ˡ; cell-↑ʳ; decompose)
open import Arithmetic.GarnirWiring using (colLen)

------------------------------------------------------------------------
-- Partition shapes and the cells of a column

-- column c+1 is not longer than column c
Partition : Shape → Set
Partition cs = ∀ c → colLen cs (suc c) ≤ colLen cs c

-- colLen (c + d) ≤ colLen c
colLen-mono : ∀ cs → Partition cs → ∀ c d → colLen cs (c + d) ≤ colLen cs c
colLen-mono cs P c zero    = subst (λ z → colLen cs z ≤ colLen cs c) (sym (ℕP.+-identityʳ c)) ℕP.≤-refl
colLen-mono cs P c (suc d) =
  subst (λ z → colLen cs z ≤ colLen cs c) (sym (ℕP.+-suc c d))
    (ℕP.≤-trans (P (c + d)) (colLen-mono cs P c d))

-- the row of a cell is below the length of its column
cell-bound : ∀ cs (p : Fin (size cs)) → proj₂ (cell cs p) <ℕ colLen cs (proj₁ (cell cs p))
cell-bound []       ()
cell-bound (h ∷ cs) p with decompose h (size cs) p
... | inj₁ (i , refl) rewrite cell-↑ˡ h cs i =
  ℕP.∸-monoʳ-< {m = h} {n = suc (toℕ i)} {o = 0} (s≤s z≤n) (toℕ<n i)
... | inj₂ (j , refl) rewrite cell-↑ʳ h cs j = cell-bound cs j

private
  inv-∸ : ∀ h r → r <ℕ h → h ∸ suc (h ∸ suc r) ≡ r
  inv-∸ zero    r       ()
  inv-∸ (suc h) zero    r<h = ℕP.n∸n≡0 h
  inv-∸ (suc h) (suc r) (s≤s r<h) = ℕP.m∸[m∸n]≡n r<h

-- the reading position of cell (c, r)
cellAt : ∀ cs c r → r <ℕ colLen cs c → Fin (size cs)
cellAt []       c       r ()
cellAt (h ∷ cs) zero    r r<h =
  fromℕ< {h ∸ suc r} (ℕP.∸-monoʳ-< {m = h} {n = suc r} {o = 0} (s≤s z≤n) r<h) ↑ˡ size cs
cellAt (h ∷ cs) (suc c) r r<L = h ↑ʳ cellAt cs c r r<L

cell-cellAt : ∀ cs c r (p : r <ℕ colLen cs c) → cell cs (cellAt cs c r p) ≡ (c , r)
cell-cellAt []       c       r ()
cell-cellAt (h ∷ cs) zero    r r<h =
  trans (cell-↑ˡ h cs _)
    (cong (λ z → 0 , h ∸ suc z) (toℕ-fromℕ< (ℕP.∸-monoʳ-< {m = h} {n = suc r} {o = 0} (s≤s z≤n) r<h)))
  |> λ e → trans e (cong (0 ,_) (inv-∸ h r r<h))
  where
  _|>_ : ∀ {A B : Set} → A → (A → B) → B
  x |> f = f x
cell-cellAt (h ∷ cs) (suc c) r r<L =
  trans (cell-↑ʳ h cs _) (cong (map₁ suc) (cell-cellAt cs c r r<L))

------------------------------------------------------------------------
-- The descent

module _ (cs : Shape) where
  open Tableaux (cell cs)

  -- adjacent cells x = (c, r), y = (c+1, r) with a descent entry y < entry x
  Descent : Tableau → Set
  Descent t = ∃ λ c → ∃₂ λ x y →
    col x ≡ c × col y ≡ suc c × row x ≡ row y × entry t y < entry t x

  private
    col-cellAt : ∀ c r (p : r <ℕ colLen cs c) → col (cellAt cs c r p) ≡ c
    col-cellAt c r p = cong proj₁ (cell-cellAt cs c r p)
    row-cellAt : ∀ c r (p : r <ℕ colLen cs c) → row (cellAt cs c r p) ≡ r
    row-cellAt c r p = cong proj₂ (cell-cellAt cs c r p)

    -- a descent from x to the cell d+1 columns to the right: some adjacent descent
    chain : Partition cs → ∀ t d (x j : Fin (size cs)) → row x ≡ row j →
      col j ≡ col x + suc d → entry t j < entry t x → Descent t
    chain P t zero x j rr cj lt =
      col x , x , j , refl , trans cj (ℕP.+-comm (col x) 1) , rr , lt
    chain P t (suc d) x j rr cj lt = go (<-cmp (entry t m) (entry t x))
      where
      c₁ = suc (col x)
      cj′ : col j ≡ c₁ + suc d
      cj′ = trans cj (ℕP.+-suc (col x) (suc d))
      rj : row j <ℕ colLen cs c₁
      rj = ℕP.<-≤-trans (subst (λ z → row j <ℕ colLen cs z) cj′ (cell-bound cs j))
             (colLen-mono cs P c₁ (suc d))
      rx : row x <ℕ colLen cs c₁
      rx = subst (_<ℕ colLen cs c₁) (sym rr) rj
      m = cellAt cs c₁ (row x) rx
      cm : col m ≡ c₁
      cm = col-cellAt c₁ (row x) rx
      rm : row m ≡ row x
      rm = row-cellAt c₁ (row x) rx
      go : _ → Descent t
      go (tri< a _ _) = col x , x , m , refl , cm , sym rm , a
      go (tri≈ _ e _) = contradiction (trans (sym cm) (cong col (Tableau.distinct t m x e))) ℕP.1+n≢n
      go (tri> _ _ b) =
        chain P t d m j (trans rm rr) (trans cj′ (cong (_+ suc d) (sym cm))) (<-trans lt b)

  private
    -- the negation of one instance of RowStandard
    Q : Tableau → Fin (size cs) → Fin (size cs) → Set
    Q t i j = row i ≡ row j → col i <ℕ col j → entry t i < entry t j

    Q? : ∀ t i j → Dec (Q t i j)
    Q? t i j = (row i ℕP.≟ row j) →? ((col i ℕP.<? col j) →? (entry t i FinP.<? entry t j))

    unQ : ∀ t i j → ¬ Q t i j → row i ≡ row j × col i <ℕ col j × ¬ entry t i < entry t j
    unQ t i j ¬q with row i ℕP.≟ row j | col i ℕP.<? col j | entry t i FinP.<? entry t j
    ... | yes r | yes c | yes l = contradiction (λ _ _ → l) ¬q
    ... | yes r | yes c | no ¬l = r , c , ¬l
    ... | yes r | no ¬c | _ = contradiction (λ _ c → contradiction c ¬c) ¬q
    ... | no ¬r | _ | _ = contradiction (λ r → contradiction r ¬r) ¬q

    gap : ∀ {a b} → a <ℕ b → ∃ λ d → b ≡ a + suc d
    gap {zero}  {suc b} (s≤s z≤n) = b , refl
    gap {suc a} {suc b} (s≤s lt) with gap {a} {b} lt
    ... | d , e = d , cong suc e

  -- A tableau that is not row standard has a row descent.
  row-descent : Partition cs → ∀ t → ¬ RowStandard t → Descent t
  row-descent P t ¬rs with ¬∀⟶∃¬ _ (λ i → ∀ j → Q t i j) (λ i → all? (Q? t i)) (λ f → ¬rs f)
  ... | i , ¬∀j with ¬∀⟶∃¬ _ (Q t i) (Q? t i) ¬∀j
  ...   | j , ¬q with unQ t i j ¬q
  ...     | rr , ci<cj , ¬l = from-gap (<-cmp (entry t i) (entry t j))
    where
    from-gap : _ → Descent t
    from-gap (tri< l _ _) = contradiction l ¬l
    from-gap (tri≈ _ e _) = contradiction (cong col (Tableau.distinct t i j e)) (ℕP.<⇒≢ ci<cj)
    from-gap (tri> _ _ g) = chain P t (proj₁ (gap ci<cj)) i j rr (proj₂ (gap ci<cj)) g
