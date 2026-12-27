{-# OPTIONS --safe --without-K #-}

-- Column geometry of the Garnir sets of a row descent.
--
-- For a tableau t of a partition shape with adjacent cells x = (c, i), y = (c+1, i) the Garnir
-- sets are  A = rows ≥ i of column c  and  B = rows ≤ i of column c+1  (Arithmetic.GarnirTerm).
-- With L = colLen c and the position data `pos t` of Arithmetic.TableauPosBridge:
--   * the entries of A lie in column c, those of B in column c+1;
--   * every entry of column c has row < L, every entry of column c+1 has row < colLen (c+1) ≤ L;
--   * |A| + |B| = (L ∸ i) + (i + 1) = L + 1.
-- These are the geometric hypotheses of Arithmetic.GarnirStep.Garnir.garnir-step.
-- The count |sel P? cs k| = #{r < colLen k | P r} is proved by recursion on the rows.

module Arithmetic.GarnirGeometry where

open import Data.Bool.Base using (Bool; true; false)
import Data.Fin.Base as Fin
open import Data.Fin.Base using (Fin; toℕ; _↑ˡ_)
open import Data.Fin.Base using (_<_)
import Data.Fin.Properties as FinP
open import Data.List.Base using (List; []; _∷_; map; filter; tabulate; allFin; length; lookup)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-lookup; ∈-map⁻)
open import Data.List.Properties using (length-map)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _∸_; _≤_; z≤n; s≤s) renaming (_<_ to _<ℕ_)
import Data.Nat.Properties as ℕP
open import Data.Nat.Properties using (_≤?_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Nullary.Decidable using (Dec; yes; no; does)
open import Relation.Nullary.Negation.Core using (contradiction)
open import Relation.Unary using (Pred; Decidable)
open import Level using (0ℓ)

open import Arithmetic.ColumnReadOrder using (Shape; size; cell; module Tableaux)
open import Arithmetic.TableauBlocks using (sel; sel-sound; cell-inj)
import Arithmetic.TableauPosBridge as TPB
open import Arithmetic.GarnirWiring using (colLen; garnir-sizes)
open import Arithmetic.RowDescent using (Partition; cell-bound)
open import Arithmetic.GarnirTableau using (rowOf; colOf)
open import Arithmetic.GarnirTerm using (GA; GB; vA; vB; values-unique)
open import Arithmetic.GarnirEmbedding using (garnirEmb; ιAB-left; ιAB-right)
open import Arithmetic.SignedPermutationExtend using (Emb)

------------------------------------------------------------------------
-- Counting the rows of a column that satisfy a predicate

b2n : Bool → ℕ
b2n true  = 1
b2n false = 0

-- number of i < h with g i
cntB : ∀ h → (Fin h → Bool) → ℕ
cntB zero    g = 0
cntB (suc h) g = b2n (g Fin.zero) + cntB h (λ i → g (Fin.suc i))

len-filter-tab : ∀ {A : Set} {P : Pred A 0ℓ} h (f : Fin h → A) (Q? : Decidable P) →
  length (filter Q? (tabulate f)) ≡ cntB h (λ i → does (Q? (f i)))
len-filter-tab zero    f Q? = refl
len-filter-tab (suc h) f Q? with does (Q? (f Fin.zero)) | len-filter-tab h (λ i → f (Fin.suc i)) Q?
... | true  | ih = cong suc ih
... | false | ih = ih

-- number of rows r < h (counted from the top) of a column of length h with P r
rowCount : ∀ {P : Pred ℕ 0ℓ} → Decidable P → ℕ → ℕ
rowCount P? h = cntB h (λ i → does (P? (h ∸ suc (toℕ i))))

sel-length : ∀ {P : Pred ℕ 0ℓ} (P? : Decidable P) cs k → length (sel P? cs k) ≡ rowCount P? (colLen cs k)
sel-length P? []       k       = refl
sel-length {P = P} P? (h ∷ cs) zero    =
  trans (length-map (_↑ˡ size cs) (filter {P = λ i → P (h ∸ suc (toℕ i))} (λ i → P? (h ∸ suc (toℕ i))) (allFin h))) (len-filter-tab {P = λ i → P (h ∸ suc (toℕ i))} h (λ i → i) (λ i → P? (h ∸ suc (toℕ i))))
sel-length P? (h ∷ cs) (suc k) = trans (length-map (h Fin.↑ʳ_) (sel P? cs k)) (sel-length P? cs k)

rowCount-suc : ∀ {P : Pred ℕ 0ℓ} (P? : Decidable P) h →
  rowCount P? (suc h) ≡ b2n (does (P? h)) + rowCount P? h
rowCount-suc P? h = refl

-- rows ≥ a
rc-ge : ∀ a h → rowCount (λ r → a ≤? r) h ≡ h ∸ a
rc-ge a zero    = sym (ℕP.0∸n≡0 a)
rc-ge a (suc h) = trans (rowCount-suc (λ r → a ≤? r) h) (go (a ≤? h) (rc-ge a h))
  where
  go : (d : Dec (a ≤ h)) → rowCount (λ r → a ≤? r) h ≡ h ∸ a →
       b2n (does d) + rowCount (λ r → a ≤? r) h ≡ suc h ∸ a
  go (yes a≤h) ih = trans (cong suc ih) (sym (ℕP.+-∸-assoc 1 a≤h))
  go (no  a≰h) ih = trans ih (trans (ℕP.m≤n⇒m∸n≡0 (ℕP.<⇒≤ h<a)) (sym (ℕP.m≤n⇒m∸n≡0 h<a)))
    where h<a = ℕP.≰⇒> a≰h

-- rows ≤ a
low-all : ∀ a j → j ≤ suc a → rowCount (λ r → r ≤? a) j ≡ j
low-all a zero    _ = refl
low-all a (suc j) (s≤s j≤a) =
  trans (rowCount-suc (λ r → r ≤? a) j) (go (j ≤? a) (low-all a j (ℕP.m≤n⇒m≤1+n j≤a)))
  where
  go : (d : Dec (j ≤ a)) → rowCount (λ r → r ≤? a) j ≡ j → b2n (does d) + rowCount (λ r → r ≤? a) j ≡ suc j
  go (yes _)  ih = cong suc ih
  go (no j≰a) _  = contradiction j≤a j≰a

rc-le : ∀ a h → suc a ≤ h → rowCount (λ r → r ≤? a) h ≡ suc a
rc-le a zero    ()
rc-le a (suc h) (s≤s a≤h) with ℕP.<-cmp a h
... | tri≈ _ refl _ = low-all a (suc a) ℕP.≤-refl
... | tri> _ _ h<a  = contradiction a≤h (ℕP.<⇒≱ h<a)
... | tri< a<h _ _ = trans (rowCount-suc (λ r → r ≤? a) h) (go (h ≤? a) (rc-le a h a<h))
  where
  go : (d : Dec (h ≤ a)) → rowCount (λ r → r ≤? a) h ≡ suc a → b2n (does d) + rowCount (λ r → r ≤? a) h ≡ suc a
  go (yes h≤a) _  = contradiction a<h (ℕP.≤⇒≯ h≤a)
  go (no _)    ih = ih

------------------------------------------------------------------------
-- The geometry of A and B

module _ (cs : Shape) (P : Partition cs) {ℓ : ℕ} (rowBound : ∀ i → proj₂ (cell cs i) <ℕ ℓ) where
  open Tableaux (cell cs)
  private
    module B where
      pos       = TPB.pos (cell cs) rowBound (cell-inj cs)
      at        = TPB.at (cell cs) rowBound (cell-inj cs)
      at-unique = TPB.at-unique (cell cs) rowBound (cell-inj cs)

  module _ (c : ℕ) (t : Tableau) (cst : ColumnStandard t) (x y : Fin (size cs))
           (cx : col x ≡ c) (cy : col y ≡ suc c) (rxy : row x ≡ row y) (ty<tx : entry t y Fin.< entry t x) where
    private
      posT = B.pos t
      Av = vA cs c t cst x y cx cy rxy ty<tx
      Bv = vB cs c t cst x y cx cy rxy ty<tx
      Es = garnirEmb Av Bv (values-unique cs c t cst x y cx cy rxy ty<tx)
      L = colLen cs c

      colOf-entry : ∀ p → colOf posT (entry t p) ≡ col p
      colOf-entry p = cong col (B.at-unique t p (entry t p) refl)

      -- all entries of a list of positions in column k lie in column k
      entries-col : ∀ (Ps : List (Fin (size cs))) k → (∀ {p} → p ∈ Ps → col p ≡ k) →
        ∀ i → colOf posT (lookup (map (entry t) Ps) i) ≡ k
      entries-col Ps k f i with ∈-map⁻ (entry t) (∈-lookup i)
      ... | p , p∈ , eq = trans (cong (colOf posT) eq) (trans (colOf-entry p) (f p∈))

    colA : ∀ i → colOf posT (Emb.ι Es (i ↑ˡ length Bv)) ≡ c
    colA i = trans (cong (colOf posT) (ιAB-left Av Bv i))
      (entries-col _ c (λ m → proj₁ (sel-sound _ cs c m)) i)

    colB : ∀ j → colOf posT (Emb.ι Es (length Av Fin.↑ʳ j)) ≡ suc c
    colB j = trans (cong (colOf posT) (ιAB-right Av Bv j))
      (entries-col _ (suc c) (λ m → proj₁ (sel-sound _ cs (suc c) m)) j)

    private
      row-of : ∀ z → toℕ (proj₁ (posT z)) ≡ row (B.at t z)
      row-of z = FinP.toℕ-fromℕ< _

      bound : ∀ z k → colOf posT z ≡ k → toℕ (rowOf posT z) <ℕ colLen cs k
      bound z k e = subst (_<ℕ colLen cs k) (sym (row-of z))
        (subst (λ w → row (B.at t z) <ℕ colLen cs w) e (cell-bound cs (B.at t z)))

    boundA : ∀ z → colOf posT z ≡ c → toℕ (rowOf posT z) <ℕ L
    boundA z e = bound z c e

    boundB : ∀ z → colOf posT z ≡ suc c → toℕ (rowOf posT z) <ℕ L
    boundB z e = ℕP.<-≤-trans (bound z (suc c) e) (P c)

    -- |A| + |B| = L + 1
    shape-big : length Av + length Bv ≡ suc L
    shape-big = trans (cong₂+ lenA lenB) (garnir-sizes L (row x) x<L)
      where
      x<L : row x <ℕ L
      x<L = subst (λ w → row x <ℕ colLen cs w) cx (cell-bound cs x)
      y<L′ : suc (row x) ≤ colLen cs (suc c)
      y<L′ = subst (λ w → w <ℕ colLen cs (suc c)) (sym rxy)
               (subst (λ w → row y <ℕ colLen cs w) cy (cell-bound cs y))
      lenA : length Av ≡ L ∸ row x
      lenA = trans (length-map (entry t) (GA cs c t cst x y cx cy rxy ty<tx)) (trans (sel-length (λ r → row x ≤? r) cs c) (rc-ge (row x) L))
      lenB : length Bv ≡ suc (row x)
      lenB = trans (length-map (entry t) (GB cs c t cst x y cx cy rxy ty<tx)) (trans (sel-length (λ r → r ≤? row x) cs (suc c)) (rc-le (row x) _ y<L′))
      cong₂+ : ∀ {a a′ b b′ : ℕ} → a ≡ a′ → b ≡ b′ → a + b ≡ a′ + b′
      cong₂+ refl refl = refl
