{-# OPTIONS --safe --without-K #-}

-- Exchanging entries of two columns of a standard tableau lowers its tabloid.
--
-- Let t be a standard filling of a partition diagram (entries increase down columns and along
-- rows), x an entry of column a and y an entry of column b, with a < b and y < x.  Let r be the
-- tabloid of any filling whose columns contain the same entries as the columns of (x y)·t.
-- Theorem `swap-below`: r is strictly below the tabloid of t in the dominance order.
--
-- Proof.  Fix a row bound ρ and an entry k.  In column j let A j = #{ v ≤ k } and
-- P j = #{ v ≤ k, row v ≤ ρ } for t, and let A′ j, P′ j be the same numbers for r.  Then
--   * P′ j ≤ A′ j, and P′ j ≤ ρ + 1, since r has one entry of column j in each row;
--   * P j = A j or ρ + 1 ≤ P j, since the columns of t increase;
--   * A′ j = A j for j ≠ a, b;  A′ b ≤ A b;  A′ a + A′ b = A a + A b;
--   * A b ≤ A a, since the rows of t increase and column a is at least as long as column b.
-- Hence P′ j ≤ P j for j ≠ a, b and P′ a + P′ b ≤ P a + P b.  Summing over the columns gives
-- dominance.  At k = y, ρ = row y the second inequality is strict.
-- This is the comparison used by James, LNM 682, §8, and by G. E. Murphy, A new construction of
-- Young's seminormal representation of the symmetric groups, J. Algebra 69 (1981), 287-297.

module Arithmetic.TabloidSwapDominance where

import Algebra.Properties.CommutativeMonoid.Sum as Sum
open import Data.Empty using (⊥-elim)
open import Data.Fin.Base using (Fin; zero; suc; toℕ)
import Data.Fin.Base as Fin
import Data.Fin.Permutation.Components as PC
open import Data.Fin.Properties using (_≤?_; any?; toℕ-injective; toℕ<n)
open import Data.List.Base using (tabulate)
open import Data.Nat.Base using (ℕ; _+_; _*_; _≤_; _<_; z≤n; s≤s; s≤s⁻¹)
open import Data.Nat.ListAction using (sum)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (∃; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂; [_,_]′)
open import Function.Base using (_∘_)
open import Relation.Binary.Definitions using (Tri; tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst; subst₂)
open import Relation.Nullary using (¬_; Dec; yes; no)
open import Relation.Nullary.Decidable using (_×?_; _⊎?_)

open import Arithmetic.DecidableCount
open import Arithmetic.GarnirTableau using (rowOf; colOf)
open import Arithmetic.PolytabloidBoxExchange using (Filled)
open import Arithmetic.TabloidDominance
open import Arithmetic.TabloidDominanceGeneral using (module Swap)

private
  module N = Sum ℕP.+-0-commutativeMonoid

  tabulate-sum : ∀ {m} (f : Fin m → ℕ) → sum (tabulate f) ≡ N.sum f
  tabulate-sum {ℕ.zero}  f = refl
  tabulate-sum {ℕ.suc _} f = cong (f zero +_) (tabulate-sum (f ∘ suc))

  -- a bound for a function on Fin m
  bound : ∀ {m} (f : Fin m → ℕ) → ∃ λ b → ∀ v → f v < b
  bound {ℕ.zero}  f = 0 , λ ()
  bound {ℕ.suc _} f = ℕ.suc (f zero) + proj₁ rest , λ
      { zero    → ℕP.m≤m+n (ℕ.suc (f zero)) (proj₁ rest)
      ; (suc v) → ℕP.≤-trans (proj₂ rest v) (ℕP.m≤n+m (proj₁ rest) (ℕ.suc (f zero))) }
    where rest = bound (f ∘ suc)

-- entries increase along rows
RowIncreasing : ∀ {n ℓ} → (Fin n → Fin ℓ × ℕ) → Set
RowIncreasing pos = ∀ x y → rowOf pos x ≡ rowOf pos y → colOf pos x < colOf pos y → x Fin.< y

module _ {n ℓ : ℕ} (pos : Fin n → Fin ℓ × ℕ) {L : ℕ → ℕ} (F : Filled pos L)
         (antitone : ∀ {i j} → i ≤ j → L j ≤ L i)
         (columns : ColumnStandard (rowOf pos) (colOf pos)) (rows : RowIncreasing pos) where
  open Filled F

  private
    κ : Fin n → ℕ
    κ = colOf pos

    row : Fin n → ℕ
    row = toℕ ∘ rowOf pos

    -- entries of one column are ordered as their rows
    column-reflects : ∀ {v w} → κ v ≡ κ w → row v < row w → v Fin.< w
    column-reflects {v} {w} c lt = go (ℕP.<-cmp (toℕ v) (toℕ w))
      where
      go : Tri (toℕ v < toℕ w) (toℕ v ≡ toℕ w) (toℕ w < toℕ v) → v Fin.< w
      go (tri< l _ _) = l
      go (tri≈ _ e _) = ⊥-elim (ℕP.<-irrefl (cong row (toℕ-injective e)) lt)
      go (tri> _ _ g) = ⊥-elim (ℕP.<-asym lt (columns w v (sym c) g))

    ------------------------------------------------------------------
    -- Counts for a column assignment c and a row assignment q, among the entries ≤ k

    module Count (k : Fin n) (c : Fin n → ℕ) where
      In : ℕ → Fin n → Set
      In j v = v Fin.≤ k × c v ≡ j

      In? : ∀ j v → Dec (In j v)
      In? j v = (v ≤? k) ×? (c v ℕP.≟ j)

      A : ℕ → ℕ
      A j = # (In? j)

      -- entries of column j in the rows below R
      P : (Fin n → ℕ) → ℕ → ℕ → ℕ
      P q R j = # (below? (In? j) q R)

      P≤A : ∀ q R j → P q R j ≤ A j
      P≤A q R j = #-mono (below? (In? j) q R) (In? j) (λ v → proj₁)

      count-columns : ∀ (u : Tabloid ℓ n) ρ N → (∀ v → c v < N) →
        count u ρ k ≡ sumTo N (P (toℕ ∘ u) (ℕ.suc (toℕ ρ)))
      count-columns u ρ N small =
        trans (tabulate-sum (λ v → flag (v ≤? k) * flag (u v ≤? ρ)))
          (trans (N.sum-cong-≗ (λ v → sym (flag-× (v ≤? k) (u v ≤? ρ))))
            (trans (#-labels-all Q? c N small) (sumTo-cong N (λ j _ → #-cong (label? Q? c j) (below? (In? j) (toℕ ∘ u) _)
              (λ v ((p , q) , e) → (p , e) , s≤s q) (λ v ((p , e) , q) → (p , s≤s⁻¹ q) , e)))))
        where
        Q? : ∀ v → Dec (v Fin.≤ k × u v Fin.≤ ρ)
        Q? v = (v ≤? k) ×? (u v ≤? ρ)

    module Standard (k : Fin n) where
      open Count k κ public

      -- the entries of column j above w are smaller than w
      above : ∀ j w → In j w → ∀ i → i ≤ row w → ∃ λ v → In j v × row v ≡ i
      above j w (w≤k , e) i le = go (filled j i (ℕP.≤-<-trans le (subst (λ c → row w < L c) e (bounded w))))
        where
        go : (∃ λ v → κ v ≡ j × row v ≡ i) → ∃ λ v → In j v × row v ≡ i
        go (v , c , q) = v , (at (ℕP.m≤n⇒m<n∨m≡n le) , c) , q
          where
          at : i < row w ⊎ i ≡ row w → v Fin.≤ k
          at (inj₁ l) = ℕP.≤-trans (ℕP.<⇒≤ (column-reflects (trans c (sym e)) (subst (_< row w) (sym q) l))) w≤k
          at (inj₂ s) = subst (Fin._≤ k)
            (injective (cong₂ _,_ (toℕ-injective (trans (sym s) (sym q))) (trans e (sym c)))) w≤k

      full : ∀ j w → In j w → ∀ R → R ≤ ℕ.suc (row w) → R ≤ P row R j
      full j w m R le = #-lower (In? j) row R (λ i lt → above j w m i (s≤s⁻¹ (ℕP.<-≤-trans lt le)))

      full-or-all : ∀ R j → A j ≤ P row R j ⊎ R ≤ P row R j
      full-or-all R j = go (any? (λ v → In? j v ×? (R ℕP.≤? row v)))
        where
        go : Dec (∃ λ v → In j v × R ≤ row v) → A j ≤ P row R j ⊎ R ≤ P row R j
        go (yes (w , m , le)) = inj₂ (full j w m R (ℕP.m≤n⇒m≤1+n le))
        go (no none) = inj₁ (#-mono (In? j) (below? (In? j) row R)
          (λ v m → m , ℕP.≰⇒> (λ le → none (v , m , le))))

      -- an earlier column has at least as many entries ≤ k
      A-antitone : ∀ {a b} → a < b → A b ≤ A a
      A-antitone {a} {b} a<b = subst₂ _≤_ (sym (#-labels-all (In? b) row ℓ small)) (sym (#-labels-all (In? a) row ℓ small))
        (sumTo-mono ℓ at)
        where
        small : ∀ v → row v < ℓ
        small v = toℕ<n (rowOf pos v)
        at : ∀ i → # (label? (In? b) row i) ≤ # (label? (In? a) row i)
        at i = go (any? (label? (In? b) row i))
          where
          go : Dec (∃ λ v → In b v × row v ≡ i) → # (label? (In? b) row i) ≤ # (label? (In? a) row i)
          go (no none) = ℕP.≤-trans (ℕP.≤-reflexive (#-none (label? (In? b) row i) (λ v m → none (v , m)))) z≤n
          go (yes (v , (v≤k , vb) , vi)) = ℕP.≤-trans
            (#-single (label? (In? b) row i) (λ u w ((_ , p) , q) ((_ , p′) , q′) →
              injective (cong₂ _,_ (toℕ-injective (trans q (sym q′))) (trans p (sym p′)))))
            (left (filled a i (ℕP.<-≤-trans (subst₂ (λ i c → i < L c) vi vb (bounded v)) (antitone (ℕP.<⇒≤ a<b)))))
            where
            left : (∃ λ w → κ w ≡ a × row w ≡ i) → 1 ≤ # (label? (In? a) row i)
            left (w , wa , wi) = #-some (label? (In? a) row i) w ((ℕP.≤-trans (ℕP.<⇒≤ w<v) v≤k , wa) , wi)
              where
              w<v : w Fin.< v
              w<v = rows w v (toℕ-injective (trans wi (sym vi))) (subst₂ _<_ (sym wa) (sym vb) a<b)

  --------------------------------------------------------------------
  -- The exchange of x and y

  module _ (x y : Fin n) (a<b : κ x < κ y) (y<x : y Fin.< x) (r : Tabloid ℓ n)
           (r-injective : ∀ v w → κ (PC.transpose x y v) ≡ κ (PC.transpose x y w) → r v ≡ r w → v ≡ w) where
    private
      open Swap {ℓ} x y using (T; T-other; T-case; T-invol)

      a = κ x
      b = κ y

      T-x : T x ≡ y
      T-x = PC.transpose[i,j,i]≡j x y

      T-y : T y ≡ x
      T-y = PC.transpose[i,j,j]≡i x y

      -- the new column of an entry is b only for x and the entries of column b other than y
      column-b : ∀ v → κ (T v) ≡ b → v ≡ x ⊎ (v ≢ y × κ v ≡ b)
      column-b v e = [ (λ (p , _) → inj₁ p)
                     , [ (λ (_ , q) → ⊥-elim (ℕP.<⇒≢ a<b (trans (cong κ (sym q)) e)))
                       , (λ (_ , q , s) → inj₂ (q , trans (cong κ (sym s)) e)) ]′ ]′ (T-case v)

      ab? : ∀ (c : Fin n → ℕ) (k v : Fin n) → Dec (v Fin.≤ k × (c v ≡ a ⊎ c v ≡ b))
      ab? c k v = (v ≤? k) ×? ((c v ℕP.≟ a) ⊎? (c v ℕP.≟ b))

      module At (k : Fin n) where
        module S = Standard k
        module E = Count k (κ ∘ T)

        A-off : ∀ j → j ≢ a → j ≢ b → E.A j ≡ S.A j
        A-off j ja jb = #-cong (E.In? j) (S.In? j)
          (λ v (l , e) → l , [ (λ (_ , q) → ⊥-elim (jb (trans (sym e) (cong κ q))))
                             , [ (λ (_ , q) → ⊥-elim (ja (trans (sym e) (cong κ q))))
                               , (λ (_ , _ , q) → trans (cong κ (sym q)) e) ]′ ]′ (T-case v))
          (λ v (l , e) → l , [ (λ (p , _) → ⊥-elim (ja (trans (sym e) (cong κ p))))
                             , [ (λ (p , _) → ⊥-elim (jb (trans (sym e) (cong κ p))))
                               , (λ (_ , _ , q) → trans (cong κ q) e) ]′ ]′ (T-case v))

        A-pair : E.A a + E.A b ≡ S.A a + S.A b
        A-pair = trans (sym (both (κ ∘ T))) (trans (#-cong (ab? (κ ∘ T) k) (ab? κ k)
            (λ v (l , e) → l , to v e) (λ v (l , e) → l , from v e)) (both κ))
          where
          both : ∀ c → # (ab? c k) ≡ Count.A k c a + Count.A k c b
          both c = #-⊎ (ab? c k) (Count.In? k c a) (Count.In? k c b)
            (λ v (l , e) → [ (λ p → inj₁ (l , p)) , (λ p → inj₂ (l , p)) ]′ e)
            (λ v (l , e) → l , inj₁ e) (λ v (l , e) → l , inj₂ e)
            (λ v (_ , e) (_ , e′) → ℕP.<⇒≢ a<b (trans (sym e) e′))
          to : ∀ v → κ (T v) ≡ a ⊎ κ (T v) ≡ b → κ v ≡ a ⊎ κ v ≡ b
          to v e = [ (λ (p , _) → inj₁ (cong κ p))
                   , [ (λ (p , _) → inj₂ (cong κ p))
                     , (λ (_ , _ , q) → subst (λ w → κ w ≡ a ⊎ κ w ≡ b) q e) ]′ ]′ (T-case v)
          from : ∀ v → κ v ≡ a ⊎ κ v ≡ b → κ (T v) ≡ a ⊎ κ (T v) ≡ b
          from v e = [ (λ (_ , q) → inj₂ (cong κ q))
                     , [ (λ (_ , q) → inj₁ (cong κ q))
                       , (λ (_ , _ , q) → subst (λ w → κ w ≡ a ⊎ κ w ≡ b) (sym q) e) ]′ ]′ (T-case v)

        -- if x > k, column b only loses entries
        lose : ¬ (x Fin.≤ k) → ∀ v → E.In b v → S.In b v
        lose x≰k v (l , e) = l , [ (λ p → ⊥-elim (x≰k (subst (Fin._≤ k) p l))) , proj₂ ]′ (column-b v e)

        A-b : E.A b ≤ S.A b
        A-b = go (x ≤? k)
          where
          go : Dec (x Fin.≤ k) → E.A b ≤ S.A b
          go (no x≰k)  = #-mono (E.In? b) (S.In? b) (lose x≰k)
          go (yes x≤k) = ℕP.≤-reflexive (trans (#-cong (E.In? b) (λ v → S.In? b (T v))
              (λ v (l , e) → down v l , e) (λ v (l , e) → subst (Fin._≤ k) (T-invol v) (down (T v) l) , e))
            (sym (#-permute (S.In? b) x y)))
            where
            down : ∀ v → v Fin.≤ k → T v Fin.≤ k
            down v l = [ (λ (_ , q) → subst (Fin._≤ k) (sym q) (ℕP.≤-trans (ℕP.<⇒≤ y<x) x≤k))
                       , [ (λ (_ , q) → subst (Fin._≤ k) (sym q) x≤k)
                         , (λ (_ , _ , q) → subst (Fin._≤ k) (sym q) l) ]′ ]′ (T-case v)

        module _ (R : ℕ) where
          P′ = E.P (toℕ ∘ r) R
          Q  = S.P row R

          P′≤R : ∀ j → P′ j ≤ R
          P′≤R j = #-upper (E.In? j) (toℕ ∘ r)
            (λ v w (_ , p) (_ , q) e → r-injective v w (trans p (sym q)) (toℕ-injective e)) R

          -- enough: the count in t is all of column j or at least R
          column-≤ : ∀ j → E.A j ≤ S.A j → P′ j ≤ Q j
          column-≤ j le = [ (λ all → ℕP.≤-trans (E.P≤A _ R j) (ℕP.≤-trans le all))
                          , ℕP.≤-trans (P′≤R j) ]′ (S.full-or-all R j)

          pair-≤ : P′ a + P′ b ≤ Q a + Q b
          pair-≤ = [ (λ alla → [ (λ allb → ℕP.≤-trans (ℕP.+-mono-≤ (E.P≤A _ R a) (E.P≤A _ R b))
                                     (ℕP.≤-trans (ℕP.≤-reflexive A-pair) (ℕP.+-mono-≤ alla allb)))
                               , (λ fullb → by-full (ℕP.≤-trans fullb (ℕP.≤-trans (S.P≤A row R b)
                                     (ℕP.≤-trans (S.A-antitone a<b) alla)))) ]′ (S.full-or-all R b))
                   , by-full ]′ (S.full-or-all R a)
            where
            by-full : R ≤ Q a → P′ a + P′ b ≤ Q a + Q b
            by-full h = ℕP.+-mono-≤ (ℕP.≤-trans (P′≤R a) h) (column-≤ b A-b)

          off-≤ : ∀ j → j ≢ a → j ≢ b → P′ j ≤ Q j
          off-≤ j ja jb = column-≤ j (ℕP.≤-reflexive (A-off j ja jb))

      module Strict where
        open At y
        R = ℕ.suc (row y)

        y∈b : S.In b y
        y∈b = ℕP.≤-refl , refl

        full-b : R ≤ Q R b
        full-b = S.full b y y∈b R ℕP.≤-refl

        full-a : R ≤ Q R a
        full-a = [ (λ all → ℕP.≤-trans full-b (ℕP.≤-trans (S.P≤A row R b) (ℕP.≤-trans (S.A-antitone a<b) all)))
                 , (λ h → h) ]′ (S.full-or-all R a)

        -- the entries ≤ y of column b lie in the rows ≤ row y
        all-b : S.A b ≤ Q R b
        all-b = #-mono (S.In? b) (below? (S.In? b) row R) (λ v (l , e) → (l , e) , at v l e (ℕP.m≤n⇒m<n∨m≡n l))
          where
          at : ∀ v → v Fin.≤ y → κ v ≡ b → toℕ v < toℕ y ⊎ toℕ v ≡ toℕ y → row v < R
          at v _ e (inj₁ l) = ℕP.m≤n⇒m≤1+n (columns v y e l)
          at v _ e (inj₂ s) = ℕP.≤-reflexive (cong (ℕ.suc ∘ row) (toℕ-injective s))

        lost : E.A b < S.A b
        lost = #-strict (E.In? b) (S.In? b) (lose (ℕP.<⇒≱ y<x)) y
          (λ (_ , e) → ℕP.<⇒≢ a<b (trans (cong κ (sym T-y)) e)) y∈b

        pair-< : P′ R a + P′ R b < Q R a + Q R b
        pair-< = ℕP.+-mono-≤-< (ℕP.≤-trans (P′≤R R a) full-a)
          (ℕP.≤-<-trans (E.P≤A (toℕ ∘ r) R b) (ℕP.<-≤-trans lost all-b))

      N = proj₁ (bound κ)

      κ<N : ∀ v → κ v < N
      κ<N = proj₂ (bound κ)

      a≢b : a ≢ b
      a≢b = ℕP.<⇒≢ a<b

    -- the exchange lowers the tabloid
    swap-below : r ◁ rowOf pos
    swap-below = dominated (λ ρ k → subst₂ _≤_
          (sym (At.E.count-columns k r ρ N (κ<N ∘ T))) (sym (At.S.count-columns k (rowOf pos) ρ N κ<N))
          (sumTo-two a b a≢b (At.off-≤ k (ℕ.suc (toℕ ρ))) N (κ<N x) (κ<N y) (At.pair-≤ k (ℕ.suc (toℕ ρ)))))
      , λ above → ℕP.<⇒≱ strict (count≤ above (rowOf pos y) y)
      where
      strict : count r (rowOf pos y) y < count (rowOf pos) (rowOf pos y) y
      strict = subst₂ _<_
        (sym (At.E.count-columns y r (rowOf pos y) N (κ<N ∘ T))) (sym (At.S.count-columns y (rowOf pos) (rowOf pos y) N κ<N))
        (sumTo-two-strict a b a≢b (At.off-≤ y (ℕ.suc (row y))) N (κ<N x) (κ<N y) Strict.pair-<)
