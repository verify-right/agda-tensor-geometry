{-# OPTIONS --safe --without-K #-}
-- The Bruhat order on flag tables.
--
-- A `PermutationTable.Table n R` has a permutation u (`perm`) with  P u i j + R i j + j ≡ n  (`complement`), where R i j counts
-- the rows a ≥ i with u a ≥ j and P counts the rows a < i. Hence (`table-criterion`) u ≤B v in the Bruhat order iff the
-- table of v is entrywise at most the table of u.
module Lattice.TableBruhat where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _≤_; _<_; z≤n; s≤s)
open import Data.Nat.Properties
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂; _×_)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
open import Lattice.PermutationTable
open import Lattice.BruhatCriterion
open Perm

module _ {n R} (T : Table n R) where

  private
    value : ∀ c → Dec (c < n) → ℕ
    value c (yes p) = u T c p
    value c (no _) = 0

    to′ : ℕ → ℕ
    to′ c = value c (c <? n)

    to≡ : ∀ c (p : c < n) → to′ c ≡ u T c p
    to≡ c p = go (c <? n)
      where
      go : (d : Dec (c < n)) → value c d ≡ u T c p
      go (yes p′) = cong (u T c) (<-irrelevant p′ p)
      go (no np) = ⊥-elim (np p)

    -- Each column y < n is hit.
    hit : ∀ y → y < n → Σ ℕ λ a → a < n × to′ a ≡ y
    hit y y<n = a , a<n , trans (to≡ a a<n) (sym y≡)
      where
      col = unit n (λ a → w R a y) (col-sum T y y<n)
      a = proj₁ col
      a<n = proj₁ (proj₂ col)
      one : w R a y ≡ 1
      one = proj₁ (proj₂ (proj₂ col))
      is-ind : ind y (u T a a<n) ≡ 1
      is-ind = trans (sym (w-ind T a a<n y y<n)) one
      y≡ : y ≡ u T a a<n
      y≡ = go (y ≟ u T a a<n)
        where
        go : Dec (y ≡ u T a a<n) → y ≡ u T a a<n
        go (yes e) = e
        go (no ne) with trans (sym is-ind) (ind-no ne)
        ... | ()

    preimage : ∀ y → Dec (y < n) → ℕ
    preimage y (yes p) = proj₁ (hit y p)
    preimage y (no _) = 0

    from′ : ℕ → ℕ
    from′ y = preimage y (y <? n)

    from-spec : ∀ y → y < n → from′ y < n × to′ (from′ y) ≡ y
    from-spec y y<n = go (y <? n)
      where
      go : (d : Dec (y < n)) → preimage y d < n × to′ (preimage y d) ≡ y
      go (yes p) = proj₁ (proj₂ (hit y p)) , proj₂ (proj₂ (hit y p))
      go (no np) = ⊥-elim (np y<n)

    to<n : ∀ c → c < n → to′ c < n
    to<n c p = subst (_< n) (sym (to≡ c p)) (u<n T c p)

  perm : Perm n
  perm = record
    { to = to′
    ; from = from′
    ; to< = to<n
    ; from< = λ y p → proj₁ (from-spec y p)
    ; from-to = λ c p → let y<n = to<n c p ; s = from-spec (to′ c) y<n in
        u-injective T (from′ (to′ c)) c (proj₁ s) p (trans (sym (to≡ _ (proj₁ s))) (trans (proj₂ s) (to≡ c p)))
    ; to-from = λ y p → proj₂ (from-spec y p) }

  private
    drop : ∀ i → i < n → ∀ k → k ≤ n → R i k ≡ ge k (to′ i) + R (suc i) k
    drop i i<n k k≤n = subst (λ x → R i k ≡ ge k x + R (suc i) k) (sym (to≡ i i<n)) (go (u T i i<n <? k))
      where
      x = u T i i<n
      rs : R i k + lt x k ≡ 1 + R (suc i) k
      rs = rank-step T i i<n k k≤n
      go : Dec (x < k) → R i k ≡ ge k x + R (suc i) k
      go (yes x<k) = trans (+-cancelʳ-≡ 1 _ _ (trans (cong (R i k +_) (sym (lt-yes x<k))) (trans rs (+-comm 1 _))))
        (cong (_+ R (suc i) k) (sym (bit-no (k ≤? x) (<⇒≱ x<k))))
      go (no x≮k) = trans (sym (+-identityʳ _)) (trans (cong (R i k +_) (sym (lt-no x≮k)))
        (trans rs (cong (_+ R (suc i) k) (sym (bit-yes (k ≤? x) (≮⇒≥ x≮k))))))

    prefix : ∀ i k → i ≤ n → k ≤ n → R 0 k ≡ P to′ i k + R i k
    prefix zero k _ _ = refl
    prefix (suc i) k i<n k≤n = trans (prefix i k (<⇒≤ i<n) k≤n)
      (trans (cong (P to′ i k +_) (drop i i<n k k≤n)) (sym (+-assoc (P to′ i k) _ _)))

  complement : ∀ i j → i ≤ n → j ≤ n → P (to perm) i j + R i j + j ≡ n
  complement i j i≤n j≤n = trans (cong (_+ j) (sym (prefix i j i≤n j≤n))) (Table.top T j j≤n)

-- Above the last value nothing is counted.
P-above : ∀ {n} (v : Perm n) i j → i ≤ n → n ≤ j → P (to v) i j ≡ 0
P-above v zero j _ _ = refl
P-above v (suc i) j i<n n≤j = cong₂ _+_ (P-above v i j (<⇒≤ i<n) n≤j) (bit-no (j ≤? to v i) (<⇒≱ (<-≤-trans (to< v i i<n) n≤j)))

module _ {n R R′} (T : Table n R) (T′ : Table n R′) where

  private
    TableLe : Set
    TableLe = ∀ i j → i ≤ n → j ≤ n → R′ i j ≤ R i j

    sum≡ : ∀ i j → i ≤ n → j ≤ n → P (to (perm T)) i j + R i j ≡ P (to (perm T′)) i j + R′ i j
    sum≡ i j p q = +-cancelʳ-≡ j _ _ (trans (complement T i j p q) (sym (complement T′ i j p q)))

    forward : perm T ≤R perm T′ → TableLe
    forward h i j p q = +-cancelˡ-≤ (P (to (perm T)) i j) _ _
      (≤-trans (+-monoˡ-≤ (R′ i j) (h i j p)) (≤-reflexive (sym (sum≡ i j p q))))

    backward : TableLe → perm T ≤R perm T′
    backward h i j p = go (j ≤? n)
      where
      go : Dec (j ≤ n) → P (to (perm T)) i j ≤ P (to (perm T′)) i j
      go (yes q) = +-cancelʳ-≤ (R i j) _ _ (≤-trans (≤-reflexive (sum≡ i j p q)) (+-monoʳ-≤ _ (h i j p q)))
      go (no nq) = ≤-trans (≤-reflexive (P-above (perm T) i j p (<⇒≤ (≰⇒> nq)))) z≤n

  table-criterion : (perm T ≤B perm T′ → TableLe) × (TableLe → perm T ≤B perm T′)
  table-criterion = (λ b → forward (soundness b)) , (λ h → completeness (perm T) (perm T′) (backward h))
