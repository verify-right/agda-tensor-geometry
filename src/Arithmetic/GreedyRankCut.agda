{-# OPTIONS --safe --without-K #-}
-- Greedy pivots commute with cutting a three-leg tensor to its first m slices, and the rank increments are the pivot counts.
--
-- Setting as in Arithmetic.GreedyRankBridge: 𝔽_q finite field, T : d₁ · d₂ · d₃, `rk T i` the greedy pivot count of slice i.
-- `cutT p T`, for p : m ≤ d₃, is T restricted to the slices inject≤ k p, k < m (a tensor of shape d₁ · d₂ · m).
--   * `rk-cut`        rk (cutT p T) k ≡ rk T (inject≤ k p): the pivots of slice i look only at the slices below i.
--   * `rank-cut`      rank (flat (cutT p T)) ≡ Σ_{l : toℕ l < m} rk T l  (`rank-flat` for the cut tensor).
--   * `rank-increment` rank (flat (cutT (suc i ≤ d₃) T)) ≡ rank (flat (cutT (i ≤ d₃) T)) + rk T i, so
--                     rk T i = rank[M₀ … Mᵢ] − rank[M₀ … Mᵢ₋₁]: the rank increment of the first i + 1 slices.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Arithmetic.GreedyRankCut {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → _⊗_ x y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Base as ℕ using (_≤_; s≤s; z≤n)
import Data.Nat.Properties as ℕP
open import Data.Fin.Base using (Fin; zero; suc; toℕ; inject≤)
import Data.Fin.Base as Fin
import Data.Fin.Properties as FinP
open import Data.Fin.Properties using (_≟_)
open import Data.List.Base using (List; []; _∷_; _++_; length; map; concat; filter; allFin; tabulate)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (tt)
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Relation.Nullary using (¬_)
open import Relation.Nullary.Decidable using (Dec; does; dec-false)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂; subst)
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Properties.CommutativeMonoid.Sum ℕP.+-0-commutativeMonoid using () renaming (sum to Σℕ)

private
  inv′ : ∀ {x} → ¬ (x ≡ 𝟘) → Σ (Fin q) λ y → x ⊗ y ≡ 𝟙
  inv′ {x} nz = inverse x nz

open import LinearAlgebra.Elimination isField _≟_ inverse using (Field)
open import Tensor.Finite (CommutativeRing.commutativeSemiring Field) using (Tensor)
open import Arithmetic.RankSeparation Field _≟_ inv′ using (Vec; separate)
open import Arithmetic.PairwiseFromRank Field _≟_ inv′ using (Earlier; col; cols)
open import Arithmetic.PairwiseFill Field _≟_ inv′ using (greedy; pivots; rk)
open import Arithmetic.GreedyRankBridge isField inverse nontrivial using (flat; rank-flat)
open import LinearAlgebra.Elimination isField _≟_ inverse using (module Solve)
open import Algebra.Properties.CommutativeMonoid.Sum ℕP.+-0-commutativeMonoid using (sum-cong-≗)

------------------------------------------------------------------------
-- The cut tensor

cutT : ∀ {d₁ d₂ d₃ m} → m ≤ d₃ → Tensor (d₁ ∷ d₂ ∷ d₃ ∷ []) → Tensor (d₁ ∷ d₂ ∷ m ∷ [])
cutT p T (x , y , k , tt) = T (x , y , inject≤ k p , tt)

------------------------------------------------------------------------
-- Earlier slices of the cut are the earlier slices of T

module _ {d : ℕ} where
  -- Filter and map fused: Σ-concatenation of G l over the l with Q l.
  CC : ∀ n → (Fin n → List (Vec d)) → (Fin n → Bool) → List (Vec d)
  CC ℕ.zero G Q = []
  CC (ℕ.suc n) G Q = (if Q zero then G zero else []) ++ CC n (λ i → G (suc i)) (λ i → Q (suc i))

  CC-false : ∀ {n} (G : Fin n → List (Vec d)) (Q : Fin n → Bool) → (∀ l → Q l ≡ false) → CC n G Q ≡ []
  CC-false {ℕ.zero} G Q h = refl
  CC-false {ℕ.suc n} G Q h =
    trans (cong (λ b → (if b then G zero else []) ++ CC n (λ i → G (suc i)) (λ i → Q (suc i))) (h zero))
          (CC-false (λ i → G (suc i)) (λ i → Q (suc i)) (λ l → h (suc l)))

  CC-inj : ∀ {m n} (p : m ≤ n) (G : Fin n → List (Vec d)) (Qn : Fin n → Bool) (Qm : Fin m → Bool) →
           (∀ i → Qn (inject≤ i p) ≡ Qm i) → (∀ l → m ℕ.≤ toℕ l → Qn l ≡ false) →
           CC n G Qn ≡ CC m (λ i → G (inject≤ i p)) Qm
  CC-inj z≤n G Qn Qm ag off = CC-false G Qn (λ l → off l z≤n)
  CC-inj (s≤s p) G Qn Qm ag off =
    trans (cong (λ b → (if b then G zero else []) ++ CC _ (λ i → G (suc i)) (λ i → Qn (suc i))) (ag zero))
          (cong ((if Qm zero then G zero else []) ++_)
            (CC-inj p (λ i → G (suc i)) (λ i → Qn (suc i)) (λ i → Qm (suc i)) (λ i → ag (suc i)) (λ l h → off (suc l) (s≤s h))))

  -- `filter` of a tabulation, then `map`, is the fused CC.
  filter-map-CC : ∀ {n N} {P : Fin N → Set} (P? : ∀ l → Dec (P l)) (g : Fin n → Fin N) (H : Fin N → List (Vec d)) →
                  concat (map H (filter P? (tabulate g))) ≡ CC n (λ i → H (g i)) (λ i → does (P? (g i)))
  filter-map-CC {ℕ.zero} P? g H = refl
  filter-map-CC {ℕ.suc n} P? g H with does (P? (g zero)) | filter-map-CC P? (λ i → g (suc i)) H
  ... | false | ih = ih
  ... | true | ih = cong (H (g zero) ++_) ih

earlier-cut : ∀ {d₁ m n} (p : m ≤ n) (G : Fin n → List (Vec d₁)) (k : Fin m) →
              Earlier (λ i → G (inject≤ i p)) k ≡ Earlier G (inject≤ k p)
earlier-cut {d₁} {m} {n} p G k =
  sym (trans (filter-map-CC (λ l → toℕ l ℕP.<? toℕ (inject≤ k p)) (λ l → l) G)
       (trans (CC-inj p G (λ l → does (toℕ l ℕP.<? toℕ (inject≤ k p))) (λ i → does (toℕ i ℕP.<? toℕ k)) agree off)
              (sym (filter-map-CC (λ l → toℕ l ℕP.<? toℕ k) (λ l → l) (λ i → G (inject≤ i p))))))
  where
  agree : ∀ i → does (toℕ (inject≤ i p) ℕP.<? toℕ (inject≤ k p)) ≡ does (toℕ i ℕP.<? toℕ k)
  agree i = cong₂ (λ a b → does (a ℕP.<? b)) (FinP.toℕ-inject≤ i p) (FinP.toℕ-inject≤ k p)
  off : ∀ l → m ℕ.≤ toℕ l → does (toℕ l ℕP.<? toℕ (inject≤ k p)) ≡ false
  off l mle = dec-false (toℕ l ℕP.<? toℕ (inject≤ k p))
    (λ lt → ℕP.<-irrefl refl (ℕP.<-≤-trans (ℕP.<-trans (subst (toℕ l ℕ.<_) (FinP.toℕ-inject≤ k p) lt) (FinP.toℕ<n k)) mle))

------------------------------------------------------------------------
-- The pivot count depends on the slice only through its column function

module _ {d₁ d₂ : ℕ} where
  gl : (Fin d₂ → Vec d₁) → List (Vec d₁) → List (Fin d₂) → ℕ
  gl c W [] = 0
  gl c W (y ∷ ys) with separate W (c y)
  ... | inj₁ _ = gl c W ys
  ... | inj₂ _ = ℕ.suc (gl c (c y ∷ W) ys)

  len-greedy : ∀ {d₃} (T : Tensor (d₁ ∷ d₂ ∷ d₃ ∷ [])) (i : Fin d₃) W ys →
               length (proj₁ (greedy T i W ys)) ≡ gl (col T i) W ys
  len-greedy T i W [] = refl
  len-greedy T i W (y ∷ ys) with separate W (col T i y)
  ... | inj₁ _ = len-greedy T i W ys
  ... | inj₂ s with greedy T i (col T i y ∷ W) ys | len-greedy T i (col T i y ∷ W) ys
  ...   | ks , p | ih = cong ℕ.suc ih

-- Greedy pivots commute with the cut.
rk-cut : ∀ {d₁ d₂ d₃ m} (p : m ≤ d₃) (T : Tensor (d₁ ∷ d₂ ∷ d₃ ∷ [])) (k : Fin m) → rk (cutT p T) k ≡ rk T (inject≤ k p)
rk-cut {d₂ = d₂} p T k =
  trans (len-greedy (cutT p T) k _ (allFin d₂))
  (trans (cong (λ W → gl (col T (inject≤ k p)) W (allFin d₂)) (earlier-cut p (cols T) k))
         (sym (len-greedy T (inject≤ k p) _ (allFin d₂))))

------------------------------------------------------------------------
-- Rank of the flattening of the cut tensor

rank-cut : ∀ {d₁ d₂ d₃ m} (p : m ≤ d₃) (T : Tensor (d₁ ∷ d₂ ∷ d₃ ∷ [])) →
           Solve.rank (flat (cutT p T)) ≡ Σℕ (λ k → rk T (inject≤ k p))
rank-cut p T = trans (rank-flat (cutT p T)) (sum-cong-≗ (rk-cut p T))

sum-init-last : ∀ n (f : Fin (ℕ.suc n) → ℕ) → Σℕ f ≡ Σℕ (λ k → f (Fin.inject₁ k)) ℕ.+ f (Fin.fromℕ n)
sum-init-last ℕ.zero f = ℕP.+-comm (f zero) 0
sum-init-last (ℕ.suc n) f =
  trans (cong (f zero ℕ.+_) (sum-init-last n (λ k → f (suc k))))
        (sym (ℕP.+-assoc (f zero) (Σℕ (λ k → f (suc (Fin.inject₁ k)))) (f (suc (Fin.fromℕ n)))))

-- rk T i = rank[M₀ … Mᵢ] − rank[M₀ … Mᵢ₋₁], as an addition.
rank-increment : ∀ {d₁ d₂ d₃} (T : Tensor (d₁ ∷ d₂ ∷ d₃ ∷ [])) (s : Fin d₃) →
  Solve.rank (flat (cutT (FinP.toℕ<n s) T)) ≡ Solve.rank (flat (cutT (ℕP.<⇒≤ (FinP.toℕ<n s)) T)) ℕ.+ rk T s
rank-increment {d₃ = d₃} T s =
  trans (rank-cut p₁ T)
  (trans (sum-init-last m (λ k → rk T (inject≤ k p₁)))
  (trans (cong₂ ℕ._+_ (sum-cong-≗ (λ k → cong (rk T) (inj k))) (cong (rk T) last))
         (cong (ℕ._+ rk T s) (sym (rank-cut p₀ T)))))
  where
  m = toℕ s
  p₁ : ℕ.suc m ≤ d₃
  p₁ = FinP.toℕ<n s
  p₀ : m ≤ d₃
  p₀ = ℕP.<⇒≤ p₁
  inj : ∀ (k : Fin m) → inject≤ (Fin.inject₁ k) p₁ ≡ inject≤ k p₀
  inj k = FinP.toℕ-injective (trans (FinP.toℕ-inject≤ (Fin.inject₁ k) p₁) (trans (FinP.toℕ-inject₁ k) (sym (FinP.toℕ-inject≤ k p₀))))
  last : inject≤ (Fin.fromℕ m) p₁ ≡ s
  last = FinP.toℕ-injective (trans (FinP.toℕ-inject≤ (Fin.fromℕ m) p₁) (FinP.toℕ-fromℕ m))
