{-# OPTIONS --safe --without-K #-}

-- James Lemma 8.3 (tabloid triangularity) in general: `KeyLemma` for every
-- column-standard tableau (statement in `Arithmetic.TabloidDominance`).
--
-- Proof.  Let u = row ∘ σ.
--
-- 1. Swap step (`swap-◁`).  If x < z and u z < u x, the tabloid u ∘ τ, with τ the
--    transposition of x and z, is strictly above u.  For i < z the count
--    #{w ≤ i : u w ≤ r} can only grow, since only the entry x is affected; for
--    i ≥ z both x and z are counted and the sum is permuted.  At r = u z, i = x the
--    count grows by one.
-- 2. Induction.  Let x be the least entry moved by σ and z = σ⁻¹ x (σ is a
--    permutation of Fin n).  Then x < z, z lies in the column of x, and u z = row x
--    is above u x = row (σ x), because σ x > x lies in the same column.  So σ' = σ ∘ τ
--    fixes all entries ≤ x and u ◁ row ∘ σ'.  Repeat with the next entry; when σ'
--    is the identity, row ∘ σ' = row.
--
-- This replaces the exhaustive checks of `Arithmetic.TabloidDominanceSmall` and
-- avoids a sum over columns and a bubble sort on column inversions.
-- Reference: G. D. James, The Representation Theory of the Symmetric Groups,
-- LNM 682 (1978), §8, Lemma 8.3.

module Arithmetic.TabloidDominanceGeneral where

open import Arithmetic.TabloidDominance

open import Data.Bool.Base using (if_then_else_)
open import Data.Empty using (⊥-elim)
open import Data.Fin.Base using (Fin; zero; suc; toℕ)
import Data.Fin.Base as Fin
open import Data.Fin.Permutation as Perm using (_⟨$⟩ʳ_)
import Data.Fin.Permutation.Components as PC
open import Data.Fin.Properties using (_≟_; _≤?_; _<?_; toℕ-injective; toℕ<n; any?)
open import Data.List.Base using (tabulate)
open import Data.Nat.Base using (ℕ; _+_; _*_; _≤_; _<_; z≤n; s≤s)
import Data.Nat.Base as ℕ
open import Data.Nat.ListAction using (sum)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (∃; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Function.Base using (_∘_)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst; subst₂)
open import Relation.Nullary using (¬_; Dec; yes; no; does)
open import Relation.Nullary.Decidable using (¬?; _×?_)
open import Finite.Injection using (injective-surjective)
import Algebra.Properties.CommutativeMonoid.Sum

private
  module Σ = Algebra.Properties.CommutativeMonoid.Sum ℕP.+-0-commutativeMonoid

------------------------------------------------------------------------
-- Counting as a sum over Fin

private
  fl : ∀ {P : Set} → Dec P → ℕ
  fl d = if does d then 1 else 0

  fl-yes : ∀ {P : Set} (d : Dec P) → P → fl d ≡ 1
  fl-yes (yes _) _ = refl
  fl-yes (no ¬p) p = ⊥-elim (¬p p)

  fl-no : ∀ {P : Set} (d : Dec P) → ¬ P → fl d ≡ 0
  fl-no (yes p) ¬p = ⊥-elim (¬p p)
  fl-no (no _) _ = refl

  fl-mono : ∀ {P Q : Set} (dp : Dec P) (dq : Dec Q) → (P → Q) → fl dp ≤ fl dq
  fl-mono (yes _) (yes _) _ = ℕP.≤-refl
  fl-mono (yes p) (no ¬q) f = ⊥-elim (¬q (f p))
  fl-mono (no _) _ _ = z≤n

  tab-sum : ∀ {m} (f : Fin m → ℕ) → sum (tabulate f) ≡ Σ.sum f
  tab-sum {ℕ.zero} f = refl
  tab-sum {ℕ.suc m} f = cong (f zero +_) (tab-sum (f ∘ suc))

  sum-mono : ∀ {m} {f g : Fin m → ℕ} → (∀ w → f w ≤ g w) → Σ.sum f ≤ Σ.sum g
  sum-mono {ℕ.zero} h = z≤n
  sum-mono {ℕ.suc m} h = ℕP.+-mono-≤ (h zero) (sum-mono (h ∘ suc))

  sum-strict : ∀ {m} {f g : Fin m → ℕ} (w₀ : Fin m) → (∀ w → f w ≤ g w) → f w₀ < g w₀ →
               Σ.sum f < Σ.sum g
  sum-strict zero h lt = ℕP.+-mono-<-≤ lt (sum-mono (h ∘ suc))
  sum-strict (suc w₀) h lt = ℕP.+-mono-≤-< (h zero) (sum-strict w₀ (h ∘ suc) lt)

module _ {ℓ n : ℕ} where

  private
    term : Fin n → Fin ℓ → Tabloid ℓ n → Fin n → ℕ
    term i r u w = fl (w ≤? i) * fl (u w ≤? r)

    count-Σ : ∀ (u : Tabloid ℓ n) r i → count u r i ≡ Σ.sum (term i r u)
    count-Σ u r i = tab-sum (term i r u)

  ----------------------------------------------------------------------
  -- Transposition of two entries

  module Swap (x z : Fin n) where

    T : Fin n → Fin n
    T = PC.transpose x z

    T-other : ∀ {w} → w ≢ x → w ≢ z → T w ≡ w
    T-other {w} nx nz with w ≟ x
    ... | yes p = ⊥-elim (nx p)
    ... | no _ with w ≟ z
    ...   | yes q = ⊥-elim (nz q)
    ...   | no _ = refl

    T-case : ∀ w → (w ≡ x × T w ≡ z) ⊎ (w ≡ z × T w ≡ x) ⊎ (w ≢ x × w ≢ z × T w ≡ w)
    T-case w = on-x (w ≟ x)
      where
      on-z : w ≢ x → Dec (w ≡ z) → (w ≡ x × T w ≡ z) ⊎ (w ≡ z × T w ≡ x) ⊎ (w ≢ x × w ≢ z × T w ≡ w)
      on-z nx (yes q) = inj₂ (inj₁ (q , trans (cong T q) (PC.transpose[i,j,j]≡i x z)))
      on-z nx (no nz) = inj₂ (inj₂ (nx , nz , T-other nx nz))
      on-x : Dec (w ≡ x) → (w ≡ x × T w ≡ z) ⊎ (w ≡ z × T w ≡ x) ⊎ (w ≢ x × w ≢ z × T w ≡ w)
      on-x (yes p) = inj₁ (p , trans (cong T p) (PC.transpose[i,j,i]≡j x z))
      on-x (no nx) = on-z nx (w ≟ z)

    T-invol : ∀ w → T (T w) ≡ w
    T-invol w with T-case w
    ... | inj₁ (p , e) = trans (cong T e) (trans (PC.transpose[i,j,j]≡i x z) (sym p))
    ... | inj₂ (inj₁ (q , e)) = trans (cong T e) (trans (PC.transpose[i,j,i]≡j x z) (sym q))
    ... | inj₂ (inj₂ (_ , _ , e)) = trans (cong T e) e

    T-inj : ∀ {a b} → T a ≡ T b → a ≡ b
    T-inj {a} {b} e = trans (sym (T-invol a)) (trans (cong T e) (T-invol b))

    -- T preserves a down-set containing x and z
    T-≤ : ∀ {i : Fin n} → x Fin.≤ i → z Fin.≤ i → ∀ {w} → w Fin.≤ i → T w Fin.≤ i
    T-≤ {i} xi zi {w} wi with T-case w
    ... | inj₁ (_ , e) = subst (λ a → a Fin.≤ i) (sym e) zi
    ... | inj₂ (inj₁ (_ , e)) = subst (λ a → a Fin.≤ i) (sym e) xi
    ... | inj₂ (inj₂ (_ , _ , e)) = subst (λ a → a Fin.≤ i) (sym e) wi

    -- The swap step.
    swap-◁ : ∀ (u : Tabloid ℓ n) → x Fin.< z → u z Fin.< u x → u ◁ (u ∘ T)
    swap-◁ u x<z uz<ux = dominated weak , strict
      where
      u' : Tabloid ℓ n
      u' = u ∘ T

      term-0 : ∀ r i w → fl (w ≤? i) ≡ 0 → term i r u w ≡ 0
      term-0 r i w e = cong (_* fl (u w ≤? r)) e

      -- pointwise growth below z
      grow : ∀ r i → i Fin.< z → ∀ w → term i r u w ≤ term i r u' w
      grow r i i<z w with T-case w
      ... | inj₁ (w≡x , e) = ℕP.*-monoʳ-≤ (fl (w ≤? i)) (fl-mono (u w ≤? r) (u' w ≤? r) λ uw≤r →
            subst (λ a → u a Fin.≤ r) (sym e)
              (ℕP.≤-trans (ℕP.<⇒≤ uz<ux) (subst (λ a → u a Fin.≤ r) w≡x uw≤r)))
      ... | inj₂ (inj₁ (w≡z , e)) =
            subst (_≤ term i r u' w) (sym (term-0 r i w
              (fl-no (w ≤? i) λ w≤i → ℕP.<⇒≱ i<z (subst (λ a → toℕ a ℕ.≤ toℕ i) w≡z w≤i))))
              z≤n
      ... | inj₂ (inj₂ (_ , _ , e)) =
            ℕP.≤-reflexive (cong (λ a → fl (w ≤? i) * fl (a ≤? r)) (sym (cong u e)))

      fl-T : ∀ i → x Fin.≤ i → z Fin.≤ i → ∀ w → fl (T w ≤? i) ≡ fl (w ≤? i)
      fl-T i xi zi w = ℕP.≤-antisym
        (fl-mono (T w ≤? i) (w ≤? i) λ twi → subst (λ a → a Fin.≤ i) (T-invol w) (T-≤ xi zi twi))
        (fl-mono (w ≤? i) (T w ≤? i) (T-≤ xi zi))

      -- for i ≥ z the two counts are sums over permuted indices
      perm-eq : ∀ r i → x Fin.≤ i → z Fin.≤ i → Σ.sum (term i r u) ≡ Σ.sum (term i r u')
      perm-eq r i xi zi = trans (Σ.sum-permute {n} {n} (term i r u) (Perm.transpose x z))
        (Σ.sum-cong-≗ (λ w → cong (_* fl (u (T w) ≤? r)) (fl-T i xi zi w)))

      weak : ∀ r i → count u r i ≤ count u' r i
      weak r i with i <? z
      ... | yes i<z = subst₂ _≤_ (sym (count-Σ u r i)) (sym (count-Σ u' r i))
                        (sum-mono (grow r i i<z))
      ... | no ¬i<z = ℕP.≤-reflexive
            (trans (count-Σ u r i) (trans (perm-eq r i (ℕP.≤-trans (ℕP.<⇒≤ x<z) zi) zi)
              (sym (count-Σ u' r i))))
        where zi : z Fin.≤ i
              zi = ℕP.≮⇒≥ ¬i<z

      strict : ¬ (u' ⊴ u)
      strict d = ℕP.<⇒≱ lt (count≤ d (u z) x)
        where
        eq0 : term x (u z) u x ≡ 0
        eq0 = cong₂ _*_ (fl-yes (x ≤? x) ℕP.≤-refl)
                        (fl-no (u x ≤? u z) (ℕP.<⇒≱ uz<ux))
        eq1 : term x (u z) u' x ≡ 1
        eq1 = cong₂ _*_ (fl-yes (x ≤? x) ℕP.≤-refl)
                (fl-yes (u' x ≤? u z) (subst (λ a → u a Fin.≤ u z)
                  (sym (PC.transpose[i,j,i]≡j x z)) ℕP.≤-refl))
        lt : count u (u z) x < count u' (u z) x
        lt = subst₂ _<_ (sym (count-Σ u (u z) x)) (sym (count-Σ u' (u z) x))
               (sum-strict x (grow (u z) x x<z)
                 (subst₂ _<_ (sym eq0) (sym eq1) (s≤s z≤n)))

  ----------------------------------------------------------------------
  -- The general key lemma

  module _ (row : Tabloid ℓ n) (col : Fin n → ℕ) where

    private
      Fixed : ℕ → (Fin n → Fin n) → Set
      Fixed k σ = ∀ w → toℕ w ℕ.< k → σ w ≡ w

      Moved : (Fin n → Fin n) → Set
      Moved σ = ∃ λ w → σ w ≢ w

      -- v lies strictly above the entry x of index k
      above : ∀ {k} {x v : Fin n} → toℕ x ≡ k → v ≢ x → (toℕ v ℕ.< k → v ≡ x) → k ℕ.< toℕ v
      above {k} {x} {v} kx nv back with ℕP.m≤n⇒m<n∨m≡n (ℕP.≮⇒≥ (λ lt → nv (back lt)))
      ... | inj₁ lt = lt
      ... | inj₂ eq = ⊥-elim (nv (toℕ-injective (trans (sym eq) (sym kx))))

      step : ∀ {k σ} (x z : Fin n) → toℕ x ≡ k → σ x ≢ x → σ z ≡ x →
             ColumnStandard row col → Injective σ → ColumnPreserving row col σ → Fixed k σ →
             (∀ σ' → Injective σ' → ColumnPreserving row col σ' → Fixed (ℕ.suc k) σ' →
                Moved σ' → (λ w → row (σ' w)) ◁ row) →
             (λ w → row (σ w)) ◁ row
      step {k} {σ} x z kx nx σz cs inj cp fix ih = result (any? (λ w → ¬? (σ' w ≟ w)))
        where
        open Swap x z
        σ' : Fin n → Fin n
        σ' w = σ (T w)

        z≢x : z ≢ x
        z≢x e = nx (trans (cong σ (sym e)) σz)

        kz : k ℕ.< toℕ z
        kz = above kx z≢x (λ lt → trans (sym (fix z lt)) σz)

        x<z : x Fin.< z
        x<z = subst (ℕ._< toℕ z) (sym kx) kz

        ky : k ℕ.< toℕ (σ x)
        ky = above kx nx (λ lt → inj _ _ (fix (σ x) lt))

        row-x<y : row x Fin.< row (σ x)
        row-x<y = cs x (σ x) (sym (cp x)) (subst (toℕ x ℕ.<_) refl (subst (ℕ._< toℕ (σ x)) (sym kx) ky))

        colz : col z ≡ col x
        colz = trans (sym (cp z)) (cong col σz)

        uu' : (λ w → row (σ w)) ◁ (λ w → row (σ (T w)))
        uu' = swap-◁ (λ w → row (σ w)) x<z
                (subst (λ a → row a Fin.< row (σ x)) (sym σz) row-x<y)

        colT : ∀ w → col (T w) ≡ col w
        colT w with T-case w
        ... | inj₁ (w≡x , e) = trans (cong col e) (trans colz (cong col (sym w≡x)))
        ... | inj₂ (inj₁ (w≡z , e)) = trans (cong col e) (trans (sym colz) (cong col (sym w≡z)))
        ... | inj₂ (inj₂ (_ , _ , e)) = cong col e

        inj' : Injective σ'
        inj' a b e = T-inj (inj _ _ e)

        cp' : ColumnPreserving row col σ'
        cp' w = trans (cp (T w)) (colT w)

        fix' : Fixed (ℕ.suc k) σ'
        fix' w lt with ℕP.m<1+n⇒m<n∨m≡n lt
        ... | inj₁ l = trans (cong σ (T-other
                (λ e → ℕP.<⇒≢ l (trans (cong toℕ e) kx))
                (λ e → ℕP.<⇒≢ (ℕP.<-trans l kz) (cong toℕ e)))) (fix w l)
        ... | inj₂ eq = trans (cong σ (trans (cong T w≡x) (PC.transpose[i,j,i]≡j x z)))
                          (trans σz (sym w≡x))
          where w≡x : w ≡ x
                w≡x = toℕ-injective (trans eq (sym kx))

        all-fixed : (¬ Moved σ') → ∀ w → σ' w ≡ w
        all-fixed ¬mv w with σ' w ≟ w
        ... | yes p = p
        ... | no c = ⊥-elim (¬mv (w , c))

        result : Dec (Moved σ') → (λ w → row (σ w)) ◁ row
        result (yes mv) = ◁-trans uu' (ih σ' inj' cp' fix' mv)
        result (no ¬mv) = ◁-cong {s = λ w → row (σ w)} {t = λ w → row (σ (T w))} {t' = row}
                            (λ _ → refl) (λ w → cong row (all-fixed ¬mv w)) uu'

      go : ColumnStandard row col → ∀ m k σ → n ℕ.≤ k + m → Injective σ →
           ColumnPreserving row col σ → Fixed k σ → Moved σ → (λ w → row (σ w)) ◁ row
      go cs ℕ.zero k σ nk inj cp fix (x , nx) =
        ⊥-elim (nx (fix x (ℕP.<-≤-trans (toℕ<n x) (subst (n ℕ.≤_) (ℕP.+-identityʳ k) nk))))
      go cs (ℕ.suc m) k σ nk inj cp fix mv =
        pick (any? (λ w → (toℕ w ℕP.≟ k) ×? ¬? (σ w ≟ w)))
        where
        nk' : n ℕ.≤ ℕ.suc k + m
        nk' = subst (n ℕ.≤_) (ℕP.+-suc k m) nk

        next : ∀ σ' → Injective σ' → ColumnPreserving row col σ' → Fixed (ℕ.suc k) σ' →
               Moved σ' → (λ w → row (σ' w)) ◁ row
        next σ' i' c' f' m' = go cs m (ℕ.suc k) σ' nk' i' c' f' m'

        fix-suc : (¬ (∃ λ w → toℕ w ≡ k × σ w ≢ w)) → Fixed (ℕ.suc k) σ
        fix-suc ¬ex w lt with ℕP.m<1+n⇒m<n∨m≡n lt
        ... | inj₁ l = fix w l
        ... | inj₂ eq with σ w ≟ w
        ...   | yes p = p
        ...   | no c = ⊥-elim (¬ex (w , eq , c))

        pick : Dec (∃ λ w → toℕ w ≡ k × σ w ≢ w) → (λ w → row (σ w)) ◁ row
        pick (yes (x , kx , nx)) =
          step x (proj₁ (injective-surjective σ (λ {i} {j} e → inj i j e) x)) kx nx
            (proj₂ (injective-surjective σ (λ {i} {j} e → inj i j e) x)) cs inj cp fix next
        pick (no ¬ex) = go cs m (ℕ.suc k) σ nk' inj cp (fix-suc ¬ex) mv

    key-lemma-general : KeyLemma row col
    key-lemma-general cs σ inj cp mv = go cs n 0 σ ℕP.≤-refl inj cp (λ w ()) mv
