{-# OPTIONS --safe --without-K #-}
-- The greedy pivots of Arithmetic.PairwiseFill, taken over all slices, form a staircase basis of the column space.
--
-- Setting. As in Arithmetic.PairwiseFill: K is a commutative ring with decidable equality and inverses of nonzero
-- elements, T : d₁ · d₂ · d₃, `col T i y` the columns of slice i, `rk T i` the number of greedy pivots of slice i with
-- respect to the columns of the slices below i.
-- Result (`kept`). There is a list of columns `kept` such that
--   * `Stair kept`: every member is separated, by a functional, from the members after it (`Arithmetic.RankSeparation.Sep`);
--   * `length kept ≡ Σ rk`;
--   * a functional vanishes on `kept` iff it vanishes on every column of T (`kept-ann`).
-- Together these say that `kept` is a basis of the span of all columns, listed with the newest pivot first, and that
-- the number of pivots is the dimension of this span. Over a finite field the dimension is the rank of the
-- flattening (Arithmetic.GreedyRankBridge).
-- Proof. Induction on the number m of slices processed. Slice j keeps the columns not in the span of the columns below
-- j and of the pivots already kept (`greedy`). Every column of slice j then lies in the span of the pivots of slices
-- ≤ j (`greedy-spans`, from the `Comb` case of `separate`); every pivot is separated from the earlier pivots by the
-- functional that separates it from the larger context (`absorb`). The span statements are phrased through vanishing
-- functionals, so that no basis exchange is needed.
open import Algebra.Bundles using (CommutativeRing)
open import Level using (0ℓ)
open import Data.Product.Base using (Σ; _×_; _,_; ∃; proj₁; proj₂)
open import Relation.Binary.Definitions using (Decidable)
open import Relation.Nullary.Negation using (¬_)

module Arithmetic.GreedyRank {ℓ} (R : CommutativeRing 0ℓ ℓ)
  (let module K = CommutativeRing R)
  (_≟_ : Decidable K._≈_)
  (inv : ∀ {x} → ¬ (x K.≈ K.0#) → Σ K.Carrier λ y → x K.* y K.≈ K.1#) where

open CommutativeRing R hiding (zero)
open import Data.Nat.Base as ℕ using (ℕ; suc; _≤_; s≤s)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
import Data.Nat.Properties as ℕP
open import Data.Fin.Base using (Fin; zero; suc; toℕ; fromℕ<; _<_)
import Data.Fin.Properties as FinP
import Data.Fin.Base as Fin
open import Data.List.Base using (List; []; _∷_; _++_; length; lookup; map; concat; filter; allFin; tabulate)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All as All
import Data.List.Relation.Unary.All.Properties as AllP
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-allFin; ∈-filter⁻)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary.Decidable using (Dec; yes; no; does)
open import Data.Bool.Base using (if_then_else_)
import Relation.Binary.PropositionalEquality as ≡
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Algebra.Properties.CommutativeMonoid.Sum ℕP.+-0-commutativeMonoid using () renaming (sum to Σℕ)
open import Tensor.Finite commutativeSemiring using (Tensor)
open import Arithmetic.RankSeparation R _≟_ inv
open import Arithmetic.PairwiseFromRank R _≟_ inv using (col; cols; Earlier; kills-earlier)
open import Arithmetic.PairwiseFill R _≟_ inv using (Piv; nilP; consP; greedy; pivots; rk)

-- φ vanishes on every member of cs.
Ann : ∀ {d} → Vec d → List (Vec d) → Set ℓ
Ann φ cs = All (λ c → dot φ c ≈ 0#) cs

-- Each member is separated from the members after it.
data Stair {d} : List (Vec d) → Set ℓ where
  nilS : Stair []
  consS : ∀ {c cs} → Sep cs c → Stair cs → Stair (c ∷ cs)

private
  all-tab : ∀ {n d} {φ : Vec d} {g : Fin n → Vec d} → Ann φ (tabulate g) → ∀ i → dot φ (g i) ≈ 0#
  all-tab {suc n} (p ∷ ps) zero = p
  all-tab {suc n} (p ∷ ps) (suc i) = all-tab ps i

  tab-all : ∀ {n d} {φ : Vec d} {g : Fin n → Vec d} → (∀ i → dot φ (g i) ≈ 0#) → Ann φ (tabulate g)
  tab-all {ℕ.zero} f = []
  tab-all {suc n} f = f zero ∷ tab-all (λ i → f (suc i))

  below′ : ∀ {n} → Fin n → List (Fin n)
  below′ {n} k = filter (λ l → toℕ l ℕP.<? toℕ k) (allFin n)

  concat-all : ∀ {n d} (f : Fin n → List (Vec d)) (φ : Vec d) (ls : List (Fin n)) →
               (∀ {l} → l ∈ ls → Ann φ (f l)) → Ann φ (concat (map f ls))
  concat-all f φ [] h = []
  concat-all f φ (l ∷ ls) h = AllP.++⁺ (h (here ≡.refl)) (concat-all f φ ls (λ m → h (there m)))

-- A functional that vanishes on the columns of the slices below j vanishes on `Earlier`.
earlier-ann : ∀ {d₁ d₂ d₃} (T : Tensor (d₁ ∷ d₂ ∷ d₃ ∷ [])) (φ : Vec d₁) (j : Fin d₃) →
              (∀ l → l < j → ∀ y → dot φ (col T l y) ≈ 0#) → Ann φ (Earlier (cols T) j)
earlier-ann {d₂ = d₂} T φ j h = concat-all (cols T) φ (below′ j)
  (λ {l} m → tab-all {n = d₂} (h l (proj₂ (∈-filter⁻ (λ l′ → toℕ l′ ℕP.<? toℕ j) {xs = allFin _} m)))) 

-- Conversely, vanishing on the earlier columns gives vanishing on the columns of each earlier slice.
earlier-col : ∀ {d₁ d₂ d₃} (T : Tensor (d₁ ∷ d₂ ∷ d₃ ∷ [])) (φ : Vec d₁) {j l : Fin d₃} → l < j →
              Ann φ (Earlier (cols T) j) → ∀ y → dot φ (col T l y) ≈ 0#
earlier-col T φ lj a = all-tab (kills-earlier (cols T) φ lj a)

------------------------------------------------------------------------
-- One slice

module _ {d₁ d₂ d₃} (T : Tensor (d₁ ∷ d₂ ∷ d₃ ∷ [])) (i : Fin d₃) where

  -- The pivots ks, newest first, in front of RL.
  rcols : List (Fin d₂) → List (Vec d₁) → List (Vec d₁)
  rcols [] RL = RL
  rcols (y ∷ ys) RL = rcols ys (col T i y ∷ RL)

  rcols-length : ∀ ks RL → length (rcols ks RL) ≡ length ks ℕ.+ length RL
  rcols-length [] RL = ≡.refl
  rcols-length (y ∷ ks) RL = ≡.trans (rcols-length ks _) (ℕP.+-suc (length ks) (length RL))

  rcols-all : ∀ {a} {Q : Vec d₁ → Set a} → (∀ y → Q (col T i y)) → ∀ ks {RL} → All Q RL → All Q (rcols ks RL)
  rcols-all h [] a = a
  rcols-all h (y ∷ ks) a = rcols-all h ks (h y ∷ a)

  rcols-split : ∀ ks RL φ → Ann φ (rcols ks RL) → Ann φ (map (col T i) ks) × Ann φ RL
  rcols-split [] RL φ a = [] , a
  rcols-split (y ∷ ks) RL φ a with rcols-split ks (col T i y ∷ RL) φ a
  ... | ak , (c ∷ ar) = (c ∷ ak) , ar

  -- The pivots stay a staircase when put in front of a staircase RL whose members every functional vanishing on the
  -- context W also vanishes on.
  absorb : ∀ {W ks} → Piv T i W ks → ∀ RL → (∀ φ → Ann φ W → Ann φ RL) → Stair RL → Stair (rcols ks RL)
  absorb nilP RL dom st = st
  absorb (consP (φ , kw , nz) p) RL dom st =
    absorb p _ (λ ψ → λ { (a ∷ as) → a ∷ dom ψ as }) (consS (φ , dom φ kw , nz) st)

  -- Every column of the slice is a combination of W and the pivots.
  greedy-spans : ∀ W ys φ → Ann φ W → Ann φ (map (col T i) (proj₁ (greedy T i W ys))) →
                 ∀ {y} → y ∈ ys → dot φ (col T i y) ≈ 0#
  greedy-spans W [] φ aw ak ()
  greedy-spans W (y′ ∷ ys) φ aw ak m with separate W (col T i y′)
  ... | inj₁ cb = go m
    where
      go : ∀ {y} → y ∈ y′ ∷ ys → dot φ (col T i y) ≈ 0#
      go (here ≡.refl) = kills-comb φ aw cb
      go (there m′) = greedy-spans W ys φ aw ak m′
  ... | inj₂ s = go m
    where
      go : ∀ {y} → y ∈ y′ ∷ ys → dot φ (col T i y) ≈ 0#
      go (here ≡.refl) = All.head ak
      go (there m′) = greedy-spans (col T i y′ ∷ W) ys φ (All.head ak ∷ aw) (All.tail ak) m′

------------------------------------------------------------------------
-- Pivots counted over the first m slices

private
  sel : ∀ {P : Set} → Dec P → ℕ → ℕ
  sel (yes _) x = x
  sel (no _) x = 0

-- Σ_{k : toℕ k < m} r k.
prefix-sum : ∀ {n} → (Fin n → ℕ) → ℕ → ℕ
prefix-sum r m = Σℕ (λ k → sel (toℕ k ℕP.<? m) (r k))

private
  agree : ∀ {n} (r : Fin n → ℕ) (j k : Fin n) → ¬ (k ≡ j) →
          sel (toℕ k ℕP.<? ℕ.suc (toℕ j)) (r k) ≡ sel (toℕ k ℕP.<? toℕ j) (r k)
  agree r j k ne with toℕ k ℕP.<? ℕ.suc (toℕ j) | toℕ k ℕP.<? toℕ j
  ... | yes _ | yes _ = ≡.refl
  ... | no _ | no _ = ≡.refl
  ... | no ¬a | yes b = ⊥-elim (¬a (ℕP.m<n⇒m<1+n b))
  ... | yes (s≤s a) | no ¬b = ⊥-elim (ne (FinP.toℕ-injective (ℕP.≤-antisym a (ℕP.≮⇒≥ ¬b))))

  at-j : ∀ {n} (r : Fin n → ℕ) (j : Fin n) →
         sel (toℕ j ℕP.<? ℕ.suc (toℕ j)) (r j) ≡ r j × sel (toℕ j ℕP.<? toℕ j) (r j) ≡ 0
  at-j r j with toℕ j ℕP.<? ℕ.suc (toℕ j) | toℕ j ℕP.<? toℕ j
  ... | yes _ | no _ = ≡.refl , ≡.refl
  ... | no ¬a | _ = ⊥-elim (¬a (ℕP.n<1+n (toℕ j)))
  ... | yes _ | yes b = ⊥-elim (ℕP.<-irrefl ≡.refl b)

-- Slice j contributes r j to the prefix sum.
prefix-sum-step : ∀ {n} (r : Fin n → ℕ) (j : Fin n) → prefix-sum r (ℕ.suc (toℕ j)) ≡ prefix-sum r (toℕ j) ℕ.+ r j
prefix-sum-step {ℕ.zero} r ()
prefix-sum-step {ℕ.suc n} r j =
  ≡.trans (sum-remove {i = j} (λ k → sel (toℕ k ℕP.<? ℕ.suc (toℕ j)) (r k)))
  (≡.trans (≡.cong₂ ℕ._+_ (proj₁ (at-j r j)) (sum-cong-≋ (λ k → agree r j (Fin.punchIn j k) (FinP.punchInᵢ≢i j k))))
  (≡.trans (ℕP.+-comm (r j) _)
    (≡.cong (ℕ._+ r j) (≡.sym (≡.trans (sum-remove {i = j} (λ k → sel (toℕ k ℕP.<? toℕ j) (r k)))
      (≡.cong₂ ℕ._+_ (proj₂ (at-j r j)) ≡.refl))))))
  where open import Algebra.Properties.CommutativeMonoid.Sum ℕP.+-0-commutativeMonoid using (sum-remove; sum-cong-≋)

------------------------------------------------------------------------
-- All slices

module _ {d₁ d₂ d₃} (T : Tensor (d₁ ∷ d₂ ∷ d₃ ∷ [])) where

  -- The pivots of the first m slices, newest first.
  record Stage (m : ℕ) (RL : List (Vec d₁)) : Set ℓ where
    field
      stair : Stair RL
      from : All (λ c → Σ (Fin d₃) λ l → Σ (Fin d₂) λ y → toℕ l ℕ.< m × c ≡ col T l y) RL
      span : ∀ φ → Ann φ RL → ∀ l y → toℕ l ℕ.< m → dot φ (col T l y) ≈ 0#
      len : length RL ≡ prefix-sum (rk T) m
  open Stage

  stage-zero : Stage 0 []
  stage-zero = record { stair = nilS ; from = [] ; span = λ _ _ _ _ ()
                      ; len = ≡.sym (sum-zero-prefix) }
    where
      sum-zero-prefix : prefix-sum (rk T) 0 ≡ 0
      sum-zero-prefix = ≡.trans (sum-cong-≋ (λ k → no-case k)) (sum-replicate-zero d₃)
        where
          open import Algebra.Properties.CommutativeMonoid.Sum ℕP.+-0-commutativeMonoid using (sum-cong-≋; sum-replicate-zero)
          no-case : ∀ k → sel (toℕ k ℕP.<? 0) (rk T k) ≡ 0
          no-case k with toℕ k ℕP.<? 0
          ... | no _ = ≡.refl

  -- Vanishing on RL gives vanishing on every earlier column.
  dominated : ∀ {m RL} (j : Fin d₃) → toℕ j ≡ m → Stage m RL → ∀ φ → Ann φ (Earlier (cols T) j) → Ann φ RL
  dominated {m} {RL} j ≡.refl S φ a = go RL (from S)
    where
      go : ∀ RL′ → All (λ c → Σ (Fin d₃) λ l → Σ (Fin d₂) λ y → toℕ l ℕ.< toℕ j × c ≡ col T l y) RL′ → Ann φ RL′
      go [] [] = []
      go (c ∷ cs) ((l , y , lj , ≡.refl) ∷ r) = earlier-col T φ lj a y ∷ go cs r

  stage-step : ∀ {m RL} (j : Fin d₃) → toℕ j ≡ m → Stage m RL →
               Stage (ℕ.suc m) (rcols T j (proj₁ (pivots T j)) RL)
  stage-step {m} {RL} j ≡.refl S = record
    { stair = absorb T j (proj₂ (pivots T j)) RL (dominated j ≡.refl S) (stair S)
    ; from = rcols-all T j (λ y → (j , y , ℕP.n<1+n (toℕ j) , ≡.refl)) (proj₁ (pivots T j))
        (All.map (λ { (l , y , lt , e) → l , y , ℕP.m<n⇒m<1+n lt , e }) (from S))
    ; span = sp
    ; len = ≡.trans (rcols-length T j (proj₁ (pivots T j)) RL)
        (≡.trans (≡.cong (rk T j ℕ.+_) (len S))
          (≡.trans (ℕP.+-comm (rk T j) _) (≡.sym (prefix-sum-step (rk T) j))))
    }
    where
      ks = proj₁ (pivots T j)
      sp : ∀ φ → Ann φ (rcols T j ks RL) → ∀ l y → toℕ l ℕ.< ℕ.suc (toℕ j) → dot φ (col T l y) ≈ 0#
      sp φ a l y lt with rcols-split T j ks RL φ a
      ... | ak , ar with ℕP.<-cmp (toℕ l) (toℕ j)
      ...   | tri< lj _ _ = span S φ ar l y lj
      ...   | tri≈ _ e _ with FinP.toℕ-injective e
      ...     | ≡.refl = greedy-spans T j (Earlier (cols T) j) (allFin d₂) φ
                (earlier-ann T φ j (λ l′ l′j y′ → span S φ ar l′ y′ l′j)) ak (∈-allFin y)
      sp φ a l y (s≤s le) | ak , ar | tri> _ _ gt = ⊥-elim (ℕP.<⇒≱ gt le)

  stages : ∀ m → m ≤ d₃ → Σ (List (Vec d₁)) (Stage m)
  stages ℕ.zero _ = [] , stage-zero
  stages (ℕ.suc m) lt with stages m (ℕP.<⇒≤ lt)
  ... | RL , S = rcols T j (proj₁ (pivots T j)) RL , stage-step j (FinP.toℕ-fromℕ< lt) S
    where j = fromℕ< lt

  -- The pivots of all slices.
  kept : List (Vec d₁)
  kept = proj₁ (stages d₃ ℕP.≤-refl)

  kept-stair : Stair kept
  kept-stair = stair (proj₂ (stages d₃ ℕP.≤-refl))

  kept-length : length kept ≡ Σℕ (rk T)
  kept-length = ≡.trans (len (proj₂ (stages d₃ ℕP.≤-refl))) (sum-cong-≋ (λ k → full k))
    where
      open import Algebra.Properties.CommutativeMonoid.Sum ℕP.+-0-commutativeMonoid using (sum-cong-≋)
      full : ∀ k → sel (toℕ k ℕP.<? d₃) (rk T k) ≡ rk T k
      full k with toℕ k ℕP.<? d₃
      ... | yes _ = ≡.refl
      ... | no ¬lt = ⊥-elim (¬lt (FinP.toℕ<n k))

  -- A functional vanishes on the pivots iff it vanishes on every column.
  kept-ann : ∀ φ → Ann φ kept → ∀ l y → dot φ (col T l y) ≈ 0#
  kept-ann φ a l y = span (proj₂ (stages d₃ ℕP.≤-refl)) φ a l y (FinP.toℕ<n l)

  ann-kept : ∀ φ → (∀ l y → dot φ (col T l y) ≈ 0#) → Ann φ kept
  ann-kept φ h = go kept (from (proj₂ (stages d₃ ℕP.≤-refl)))
    where
      go : ∀ RL → All (λ c → Σ (Fin d₃) λ l → Σ (Fin d₂) λ y → toℕ l ℕ.< d₃ × c ≡ col T l y) RL → Ann φ RL
      go [] [] = []
      go (c ∷ cs) ((l , y , _ , ≡.refl) ∷ r) = h l y ∷ go cs r
