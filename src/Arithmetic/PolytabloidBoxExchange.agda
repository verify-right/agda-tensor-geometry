{-# OPTIONS --safe --without-K #-}

-- Exchanging one box of a column with a column that is at least as long.
--
-- Let t be a filling of a column diagram (column j has the rows 0, …, L j − 1) and let
-- coef r be the coordinate of the polytabloid e_t at the tabloid r
-- (`Arithmetic.PolytabloidTriangular`).  Laws of coef:
--   * `coef-support`: if coef r ≠ 0 then r = row ∘ s for an injective, column-preserving s;
--   * `coef-swap`: coef (r ∘ (u w)) = − coef r for distinct u, w in one column;
--   * `coef-repeat`: coef r = 0 if r is not injective on some column;
--   * `coef-outside`: coef r = 0 if r x ≥ L (column of x) for some x.
-- Main result:
--   * `box-exchange`: if y is not in column a and the column of y is not longer than column a,
--     then  Σ_{x in column a} (x y)·e_t = e_t.
--
-- This is the Garnir relation for a whole column and one box of another column (James, LNM 682,
-- §7; Fulton, Young Tableaux, §7.4, relation (3) with k = 1).  Proof at a tabloid r.  If r
-- repeats a row on column a, only the two repeating entries contribute, with opposite signs.
-- If r leaves the rows of the column of some entry, all terms vanish.  Otherwise r maps
-- column a bijectively onto its rows, exactly one x₀ in column a has r x₀ = r y, that term is
-- coef r, and every other term repeats a row.

module Arithmetic.PolytabloidBoxExchange where

import Algebra.Properties.CommutativeMonoid.Sum as Sum
open import Data.Bool.Base using (true; false)
open import Data.Empty using (⊥-elim)
open import Data.Fin.Base using (Fin; toℕ)
import Data.Fin.Permutation.Components as PC
open import Data.Fin.Properties using (_≟_; any?; toℕ-injective)
open import Data.Integer.Base as ℤ using (ℤ; +_; -_; -[1+_])
import Data.Integer.Properties as ZP
open import Data.List.Base using (List; []; _∷_; map)
import Data.List.Membership.Setoid as Membership
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Nat.Base using (ℕ; _+_; _≤_; _<_)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (∃; ∃₂; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂; [_,_]′)
open import Function.Base using (_∘_; id)
open import Relation.Binary.Bundles using (Setoid)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (¬_; Dec; yes; no)
open import Relation.Nullary.Decidable using (_×?_; _⊎?_; ¬?)

open import Arithmetic.ColumnGroup
  using (ColumnGroup; ColumnGroup-∈; ∈-ColumnGroup; ColumnGroup-unique; ∘-ColumnGroup; inv-ColumnGroup-right)
open import Arithmetic.DecidableCount
open import Arithmetic.GarnirTableau using (rowOf; colOf; rowIn; src; src-inj; src-τ-u; src-τ-w; src-τ-other)
open import Arithmetic.PermutationSign using (sgnB-transpose)
open import Arithmetic.PolytabloidTriangular using (coef; term; sumZ; pick; sgnZ; _≈T_; _≈T?_)
open import Arithmetic.PolytabloidVector using (polytabloid; polytabloid-acts-by-sign)
open import Arithmetic.SignedPermutationAction using (SPerm; transposition)
open import Arithmetic.SignedPermutationList using (SPermSetoid)
open import Arithmetic.SignedPermutationSubgroup using (left-translation-↭)
open import Arithmetic.StandardPolytabloidBasis using (polytabloid-coordinate)
open import Arithmetic.TabloidDominance using (Tabloid)
open import Arithmetic.TabloidDominanceGeneral using (module Swap)
import Arithmetic.TabloidModule as TM

private
  module Z = Sum ZP.+-0-commutativeMonoid

  -- a = − a only for a = 0
  self-negative : ∀ a → a ≡ - a → a ≡ + 0
  self-negative (+ ℕ.zero)  _ = refl
  self-negative (+ ℕ.suc _) ()
  self-negative -[1+ _ ]    ()

-- a filling of the diagram whose column j has the rows 0, …, L j − 1
record Filled {n ℓ : ℕ} (pos : Fin n → Fin ℓ × ℕ) (L : ℕ → ℕ) : Set where
  field
    bounded   : ∀ x → toℕ (rowOf pos x) < L (colOf pos x)
    filled    : ∀ j i → i < L j → ∃ λ x → colOf pos x ≡ j × toℕ (rowOf pos x) ≡ i
    injective : ∀ {x y} → pos x ≡ pos y → x ≡ y

module _ {n ℓ : ℕ} (pos : Fin n → Fin ℓ × ℕ) where
  private
    κ : Fin n → ℕ
    κ = colOf pos

    C : List (SPerm (Fin n))
    C = ColumnGroup ℕP._≟_ pos

    open Membership (SPermSetoid n) using (_∈_)

    e : TM.Vector n ℓ
    e = polytabloid (TM.tabloidModule n ℓ) (TM.tabloidVectors n ℓ) pos C

  coef-cong : ∀ {r s} → r ≈T s → coef pos r ≡ coef pos s
  coef-cong {r} {s} p =
    trans (sym (polytabloid-coordinate pos r)) (trans (proj₂ e p) (polytabloid-coordinate pos s))

  private
    support : ∀ r (l : List (SPerm (Fin n))) → sumZ (map (term pos r) l) ≢ + 0 →
      ∃ λ σ → σ ∈ l × rowIn pos σ ≈T r
    support r []      h = ⊥-elim (h refl)
    support r (σ ∷ l) h = go (rowIn pos σ ≈T? r) h
      where
      go : (d : Dec (rowIn pos σ ≈T r)) → pick d (sgnZ (SPerm.sign σ)) ℤ.+ sumZ (map (term pos r) l) ≢ + 0 →
        ∃ λ τ → τ ∈ (σ ∷ l) × rowIn pos τ ≈T r
      go (yes p) _  = σ , here (Setoid.refl (SPermSetoid n)) , p
      go (no _)  h′ = next (support r l (λ z → h′ (trans (ZP.+-identityˡ _) z)))
        where
        next : (∃ λ τ → τ ∈ l × rowIn pos τ ≈T r) → ∃ λ τ → τ ∈ (σ ∷ l) × rowIn pos τ ≈T r
        next (τ , m , p) = τ , there m , p

  -- the tabloids in the support of e_t
  coef-support : ∀ r → coef pos r ≢ + 0 →
    ∃ λ (s : Fin n → Fin n) → (∀ x y → s x ≡ s y → x ≡ y) × (∀ x → κ (s x) ≡ κ x) ×
      (∀ x → r x ≡ rowOf pos (s x))
  coef-support r h = go (support r C h)
    where
    go : (∃ λ σ → σ ∈ C × rowIn pos σ ≈T r) → _
    go (σ , m , p) = src pos σ , (λ x y → src-inj pos σ) , proj₂ (ColumnGroup-∈ ℕP._≟_ pos m) , (λ x → sym (p x))

  coef-swap : ∀ u w → u ≢ w → κ u ≡ κ w → ∀ r → coef pos (r ∘ PC.transpose u w) ≡ - coef pos r
  coef-swap u w ne same r =
    trans (sym (polytabloid-coordinate pos (r ∘ PC.transpose u w)))
      (trans (polytabloid-acts-by-sign (TM.tabloidModule n ℓ) (TM.tabloidVectors n ℓ) pos τ C translate r)
        (cong -_ (polytabloid-coordinate pos r)))
    where
    τ : SPerm (Fin n)
    τ = transposition u w ne

    columns : ∀ x → Dec (x ≡ u) → Dec (x ≡ w) → κ (src pos τ x) ≡ κ x
    columns x (yes p) _       =
      trans (cong (κ ∘ src pos τ) p) (trans (cong κ (src-τ-u u w ne)) (trans (sym same) (cong κ (sym p))))
    columns x (no _)  (yes p) =
      trans (cong (κ ∘ src pos τ) p) (trans (cong κ (src-τ-w u w ne)) (trans same (cong κ (sym p))))
    columns x (no a)  (no b)  = cong κ (src-τ-other u w ne x a b)

    member : τ ∈ C
    member = ∈-ColumnGroup ℕP._≟_ pos {τ} (sym (sgnB-transpose n u w ne) , λ x → columns x (x ≟ u) (x ≟ w))

    translate = left-translation-↭ C (ColumnGroup-unique ℕP._≟_ pos)
      (λ {a} {b} → ∘-ColumnGroup ℕP._≟_ pos {a} {b}) (λ {a} → inv-ColumnGroup-right ℕP._≟_ pos {a}) member

  coef-repeat : ∀ u w → u ≢ w → κ u ≡ κ w → ∀ r → r u ≡ r w → coef pos r ≡ + 0
  coef-repeat u w ne same r eq =
    self-negative (coef pos r) (trans (sym (coef-cong fixed)) (coef-swap u w ne same r))
    where
    open Swap {ℓ} u w
    fixed : (r ∘ PC.transpose u w) ≈T r
    fixed x = [ (λ (p , q) → trans (cong r q) (trans (sym eq) (cong r (sym p))))
              , [ (λ (p , q) → trans (cong r q) (trans eq (cong r (sym p))))
                , (λ (_ , _ , q) → cong r q) ]′ ]′ (T-case x)

  module _ {L : ℕ → ℕ} (F : Filled pos L) where
    open Filled F

    coef-outside : ∀ x r → L (κ x) ≤ toℕ (r x) → coef pos r ≡ + 0
    coef-outside x r out = go (coef pos r ZP.≟ + 0)
      where
      go : Dec (coef pos r ≡ + 0) → coef pos r ≡ + 0
      go (yes z) = z
      go (no nz) = ⊥-elim (absurd (coef-support r nz))
        where
        absurd : ¬ (∃ λ (s : Fin n → Fin n) → (∀ x y → s x ≡ s y → x ≡ y) × (∀ x → κ (s x) ≡ κ x) ×
                     (∀ x → r x ≡ rowOf pos (s x)))
        absurd (s , _ , columns , rows) = ℕP.<⇒≱ (bounded (s x))
          (subst (_≤ toℕ (rowOf pos (s x))) (cong L (sym (columns x)))
            (subst (λ i → L (κ x) ≤ toℕ i) (rows x) out))

    module _ (a : ℕ) (y : Fin n) (off : κ y ≢ a) (shorter : L (κ y) ≤ L a) (r : Tabloid ℓ n) where
      private
        T : Fin n → Fin n → Fin n
        T x = PC.transpose x y

        g : Fin n → ℤ
        g x = when (κ x ℕP.≟ a) (coef pos (r ∘ T x))

        T-x : ∀ x → T x x ≡ y
        T-x x = PC.transpose[i,j,i]≡j x y

        T-y : ∀ x → T x y ≡ x
        T-y x = PC.transpose[i,j,j]≡i x y

        not-y : ∀ {x} → κ x ≡ a → x ≢ y
        not-y p q = off (trans (cong κ (sym q)) p)

        T-off : ∀ x {w} → w ≢ x → κ w ≡ a → T x w ≡ w
        T-off x ne p = Swap.T-other {ℓ} x y ne (not-y p)

        g-value : ∀ x {b} → (κ x ≡ a → coef pos (r ∘ T x) ≡ b) → κ x ≡ a → g x ≡ b
        g-value x h p = trans (when-yes (κ x ℕP.≟ a) p _) (h p)

        g-zero : ∀ x → (κ x ≡ a → coef pos (r ∘ T x) ≡ + 0) → g x ≡ + 0
        g-zero x h = go (κ x ℕP.≟ a)
          where
          go : (d : Dec (κ x ≡ a)) → when d (coef pos (r ∘ T x)) ≡ + 0
          go (yes p) = h p
          go (no _)  = refl

        -- r repeats a row on column a
        module Repeat (u w : Fin n) (ne : u ≢ w) (ua : κ u ≡ a) (wa : κ w ≡ a) (eq : r u ≡ r w) where
          others : ∀ x → x ≢ u → x ≢ w → g x ≡ + 0
          others x xu xw = g-zero x (λ _ → coef-repeat u w ne (trans ua (sym wa)) (r ∘ T x)
            (trans (cong r (T-off x (xu ∘ sym) ua)) (trans eq (cong r (sym (T-off x (xw ∘ sym) wa))))))

          exchanged : (r ∘ T w) ≈T (r ∘ T u ∘ PC.transpose u w)
          exchanged v = [ at-u , [ at-w , (λ (p , q , s) → trans (off-both v p q (v ≟ y)) (cong (r ∘ T u) (sym s))) ]′ ]′
                          (Swap.T-case {ℓ} u w v)
            where
            off-both : ∀ v → v ≢ u → v ≢ w → Dec (v ≡ y) → r (T w v) ≡ r (T u v)
            off-both v p q (yes s) = trans (cong (r ∘ T w) s) (trans (cong r (T-y w))
              (trans (sym eq) (trans (cong r (sym (T-y u))) (cong (r ∘ T u) (sym s)))))
            off-both v p q (no s)  = trans (cong r (Swap.T-other {ℓ} w y q s))
              (cong r (sym (Swap.T-other {ℓ} u y p s)))
            at-u : v ≡ u × PC.transpose u w v ≡ w → r (T w v) ≡ r (T u (PC.transpose u w v))
            at-u (p , q) = trans (cong (r ∘ T w) p) (trans (cong r (T-off w ne ua))
              (trans eq (trans (cong r (sym (T-off u (ne ∘ sym) wa))) (cong (r ∘ T u) (sym q)))))
            at-w : v ≡ w × PC.transpose u w v ≡ u → r (T w v) ≡ r (T u (PC.transpose u w v))
            at-w (p , q) = trans (cong (r ∘ T w) p) (trans (cong r (T-x w))
              (trans (cong r (sym (T-x u))) (cong (r ∘ T u) (sym q))))

          result : Z.sum g ≡ coef pos r
          result = trans (sum-only-two g u w ne others)
            (trans (cong₂′ (g-value u (λ _ → refl) ua)
                (g-value w (λ _ → trans (coef-cong exchanged) (coef-swap u w ne (trans ua (sym wa)) (r ∘ T u))) wa))
              (trans (ZP.+-inverseʳ (coef pos (r ∘ T u))) (sym (coef-repeat u w ne (trans ua (sym wa)) r eq))))
            where
            cong₂′ : ∀ {i i′ j j′ : ℤ} → i ≡ i′ → j ≡ j′ → i ℤ.+ j ≡ i′ ℤ.+ j′
            cong₂′ refl refl = refl

        all-zero : (∀ x → κ x ≡ a → coef pos (r ∘ T x) ≡ + 0) → coef pos r ≡ + 0 → Z.sum g ≡ coef pos r
        all-zero h z = trans (sum-zero g (λ x → g-zero x (h x))) (sym z)

        -- some entry of column a leaves the rows of column a
        outside-column : ∀ u → κ u ≡ a → L a ≤ toℕ (r u) → Z.sum g ≡ coef pos r
        outside-column u ua out = all-zero (λ x xa → go x xa (x ≟ u))
          (coef-outside u r (subst (λ j → L j ≤ toℕ (r u)) (sym ua) out))
          where
          go : ∀ x → κ x ≡ a → Dec (x ≡ u) → coef pos (r ∘ T x) ≡ + 0
          go x xa (yes p) = coef-outside y (r ∘ T x)
            (ℕP.≤-trans shorter (subst (λ v → L a ≤ toℕ (r v)) (sym (trans (T-y x) p)) out))
          go x xa (no p)  = coef-outside u (r ∘ T x)
            (subst (λ v → L (κ u) ≤ toℕ (r v)) (sym (T-off x (p ∘ sym) ua))
              (subst (λ j → L j ≤ toℕ (r u)) (sym ua) out))

        outside-box : L a ≤ toℕ (r y) → Z.sum g ≡ coef pos r
        outside-box out = all-zero
          (λ x xa → coef-outside x (r ∘ T x)
            (subst (λ v → L (κ x) ≤ toℕ (r v)) (sym (T-x x)) (subst (λ j → L j ≤ toℕ (r y)) (sym xa) out)))
          (coef-outside y r (ℕP.≤-trans shorter out))

        module Bijective
          (inj : ∀ u w → κ u ≡ a → κ w ≡ a → r u ≡ r w → u ≡ w)
          (inside : ∀ u → κ u ≡ a → toℕ (r u) < L a) (inside-y : toℕ (r y) < L a) where

          -- column a together with y has more entries than rows
          partner : ∃ λ x → κ x ≡ a × r x ≡ r y
          partner = go (any? (λ x → (κ x ℕP.≟ a) ×? (r x ≟ r y)))
            where
            go : Dec (∃ λ x → κ x ≡ a × r x ≡ r y) → ∃ λ x → κ x ≡ a × r x ≡ r y
            go (yes p) = p
            go (no ¬p) = ⊥-elim (ℕP.<⇒≱ (ℕP.n<1+n (L a)) too-many)
              where
              K? : ∀ w → Dec (κ w ≡ a ⊎ w ≡ y)
              K? w = (κ w ℕP.≟ a) ⊎? (w ≟ y)
              column? : ∀ w → Dec (κ w ≡ a)
              column? w = κ w ℕP.≟ a
              row : Fin n → ℕ
              row w = toℕ (rowOf pos w)
              injK : ∀ v w → κ v ≡ a ⊎ v ≡ y → κ w ≡ a ⊎ w ≡ y → toℕ (r v) ≡ toℕ (r w) → v ≡ w
              injK v w (inj₁ p) (inj₁ q) s = inj v w p q (toℕ-injective s)
              injK v w (inj₁ p) (inj₂ q) s = ⊥-elim (¬p (v , p , trans (toℕ-injective s) (cong r q)))
              injK v w (inj₂ p) (inj₁ q) s = ⊥-elim (¬p (w , q , trans (toℕ-injective (sym s)) (cong r p)))
              injK v w (inj₂ p) (inj₂ q) s = trans p (sym q)
              belowK : ∀ w → κ w ≡ a ⊎ w ≡ y → toℕ (r w) < L a
              belowK w (inj₁ p) = inside w p
              belowK w (inj₂ p) = subst (λ v → toℕ (r v) < L a) (sym p) inside-y
              column-size : L a ≤ # column?
              column-size = ℕP.≤-trans (#-lower column? row (L a) (filled a))
                (#-mono (below? column? row (L a)) column? (λ w → proj₁))
              too-many : ℕ.suc (L a) ≤ L a
              too-many = ℕP.≤-trans (ℕP.≤-reflexive (ℕP.+-comm 1 (L a)))
                (ℕP.≤-trans (ℕP.+-mono-≤ column-size (#-some (_≟ y) y refl))
                  (ℕP.≤-trans (ℕP.≤-reflexive (sym (#-⊎ K? column? (_≟ y) (λ w → id) (λ w → inj₁) (λ w → inj₂)
                      (λ w p q → not-y p q))))
                    (ℕP.≤-trans (#-mono K? (below? K? (toℕ ∘ r) (L a)) (λ w k → k , belowK w k))
                      (#-upper K? (toℕ ∘ r) injK (L a)))))

          result : Z.sum g ≡ coef pos r
          result = go partner
            where
            go : (∃ λ x → κ x ≡ a × r x ≡ r y) → Z.sum g ≡ coef pos r
            go (x₀ , xa , eq) = trans (sum-only-one g x₀ others) (g-value x₀ (λ _ → coef-cong same) xa)
              where
              others : ∀ x → x ≢ x₀ → g x ≡ + 0
              others x ne = g-zero x (λ p → coef-repeat x x₀ ne (trans p (sym xa)) (r ∘ T x)
                (trans (cong r (T-x x)) (trans (sym eq) (cong r (sym (T-off x (ne ∘ sym) xa))))))
              same : (r ∘ T x₀) ≈T r
              same v = [ (λ (p , q) → trans (cong r q) (trans (sym eq) (cong r (sym p))))
                       , [ (λ (p , q) → trans (cong r q) (trans eq (cong r (sym p))))
                         , (λ (_ , _ , q) → cong r q) ]′ ]′ (Swap.T-case {ℓ} x₀ y v)

        repeats? : Dec (∃₂ λ u w → u ≢ w × κ u ≡ a × κ w ≡ a × r u ≡ r w)
        repeats? = any? (λ u → any? (λ w →
          ¬? (u ≟ w) ×? ((κ u ℕP.≟ a) ×? ((κ w ℕP.≟ a) ×? (r u ≟ r w)))))

        outside? : Dec (∃ λ u → κ u ≡ a × L a ≤ toℕ (r u))
        outside? = any? (λ u → (κ u ℕP.≟ a) ×? (L a ℕP.≤? toℕ (r u)))

        cases : Dec (∃₂ λ u w → u ≢ w × κ u ≡ a × κ w ≡ a × r u ≡ r w) →
          Dec (∃ λ u → κ u ≡ a × L a ≤ toℕ (r u)) → Dec (L a ≤ toℕ (r y)) → Z.sum g ≡ coef pos r
        cases (yes (u , w , ne , ua , wa , eq)) _ _ = Repeat.result u w ne ua wa eq
        cases (no _) (yes (u , ua , out)) _         = outside-column u ua out
        cases (no _) (no _) (yes out)               = outside-box out
        cases (no ¬r) (no ¬o) (no ¬y)               = Bijective.result inj
            (λ u ua → ℕP.≰⇒> (λ out → ¬o (u , ua , out))) (ℕP.≰⇒> ¬y)
          where
          inj : ∀ u w → κ u ≡ a → κ w ≡ a → r u ≡ r w → u ≡ w
          inj u w ua wa eq = go (u ≟ w)
            where
            go : Dec (u ≡ w) → u ≡ w
            go (yes p) = p
            go (no ne) = ⊥-elim (¬r (u , w , ne , ua , wa , eq))

      -- Σ_{x in column a} (x y)·e_t = e_t, at the tabloid r
      box-exchange : Z.sum (λ x → when (κ x ℕP.≟ a) (coef pos (r ∘ PC.transpose x y))) ≡ coef pos r
      box-exchange = cases repeats? outside? (L a ℕP.≤? toℕ (r y))
