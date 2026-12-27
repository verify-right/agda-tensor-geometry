{-# OPTIONS --safe --without-K #-}

-- Linear independence of the standard polytabloids (James, LNM 682, Theorem 8.4).
--
-- Vectors of the permutation module M^λ are functions Tabloid ℓ n → ℤ (coordinates in the
-- tabloid basis).  The polytabloid of a tableau t has the coordinates
-- `Arithmetic.PolytabloidTriangular.coef (pos t)`.  A finite ℤ-combination of polytabloids
-- of pairwise distinct standard tableaux that vanishes has all coefficients 0.
--
-- Proof (James).  Two ingredients:
--   * `std-tabloid-injective`: a row-standard tableau is determined by its tabloid.  Induct
--     on the column of a cell: the entry of t in row r and column c is the least entry of
--     row r not used in the columns to its left, and the rows of a tabloid are sets.
--   * triangularity (`Arithmetic.PolytabloidTriangular`): the coordinate of {t} in e_t is 1,
--     and every other tabloid with nonzero coordinate lies strictly below {t} in dominance.
-- Take a term whose tabloid {t} is maximal for ◁ among the terms.  No other term has {t} in
-- its support, since that tabloid would equal or dominate the tabloid of that term, and equal
-- tabloids force equal tableaux.  The coordinate of {t} in the combination is the
-- coefficient of e_t, so it is 0.  Remove the term and repeat.
--
-- The coefficient ring is ℤ.  The module is faithful, unlike `Fin n → V` in
-- `Arithmetic.PolytabloidVector` (see `Arithmetic.PolytabloidTriangular`).

module Arithmetic.StandardPolytabloidIndependence where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin.Base using (Fin; toℕ)
import Data.Fin.Base as Fin
import Data.Fin.Properties as FinP
open import Data.Integer.Base using (ℤ; _+_; _*_; +_)
open import Data.Integer.Properties
  using (+-identityˡ; +-identityʳ; *-identityʳ; *-zeroˡ; *-zeroʳ; +-assoc; _≟_)
open import Data.List.Base using (List; []; _∷_; _++_; length)
import Data.List.Relation.Unary.All as All
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All.Properties as AllP
open import Data.Nat.Base using (ℕ; zero; suc) renaming (_<_ to _<ℕ_)
open import Data.Nat.Induction using (<-rec)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (∃; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
import Data.Vec.Base as Vec
import Data.Vec.Properties as VecP
open import Relation.Binary.Definitions using (Tri; tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary using (Dec; yes; no; ¬_)

open import Arithmetic.TabloidDominance using (Tabloid; _◁_; _◁?_; ◁-trans; ◁-irrefl)
import Arithmetic.TabloidDominance as TD
open import Arithmetic.GarnirTableau using (rowOf; colOf)
open import Arithmetic.ColumnReadOrder using (module Tableaux)
import Arithmetic.TableauPosBridge as TPB
open import Arithmetic.PolytabloidTriangular using (coef; coef-below; coef-leading; _≈T_)

------------------------------------------------------------------------
-- A maximal element of a nonempty list for a decidable strict partial order

module Maximal {A : Set} (_<_ : A → A → Set)
               (<-trans : ∀ {a b c} → a < b → b < c → a < c)
               (<-irrefl : ∀ {a} → ¬ (a < a))
               (_<?_ : ∀ a b → Dec (a < b)) where

  -- x ∷ l splits around an element m that lies below no element of the list
  maximal : ∀ (x : A) l →
    ∃ λ l₁ → ∃ λ m → ∃ λ l₂ → (x ∷ l ≡ l₁ ++ m ∷ l₂) × All (λ y → ¬ (m < y)) (x ∷ l)
  maximal x [] = [] , x , [] , refl , (<-irrefl ∷ [])
  maximal x (y ∷ l) with maximal y l
  ... | l₁ , m , l₂ , eq , mx with m <? x
  ...   | yes m<x = [] , x , y ∷ l , refl ,
                    (<-irrefl ∷ All.map (λ {z} nmz xz → nmz (<-trans m<x xz)) mx)
  ...   | no ¬m<x = x ∷ l₁ , m , l₂ , cong (x ∷_) eq , (¬m<x ∷ mx)

------------------------------------------------------------------------
-- Lists with a distinguished middle element

private
  all-mid : ∀ {A : Set} {P : A → Set} {x} (a : List A) {b} → All P (a ++ x ∷ b) → P x
  all-mid [] (px ∷ _) = px
  all-mid (_ ∷ a) (_ ∷ ps) = all-mid a ps

  all-remove : ∀ {A : Set} {P : A → Set} {x} (a : List A) {b} → All P (a ++ x ∷ b) → All P (a ++ b)
  all-remove [] (_ ∷ ps) = ps
  all-remove (_ ∷ a) (p ∷ ps) = p ∷ all-remove a ps

  all-insert : ∀ {A : Set} {P : A → Set} {x} {a b : List A} → All P a → P x → All P b →
    All P (a ++ x ∷ b)
  all-insert pa px pb = AllP.++⁺ pa (px ∷ pb)

------------------------------------------------------------------------

module _ {n ℓ : ℕ} (cell : Fin n → ℕ × ℕ)
         (rowBound : ∀ i → proj₂ (cell i) <ℕ ℓ)
         (cell-inj : ∀ {i j} → cell i ≡ cell j → i ≡ j) where
  open Tableaux cell

  private
    pos = TPB.pos cell rowBound cell-inj
    at = TPB.at cell rowBound cell-inj
    at-entry = TPB.at-entry cell rowBound cell-inj
    at-unique = TPB.at-unique cell rowBound cell-inj

    -- the tabloid {t}
    rows : Tableau → Tabloid ℓ n
    rows t = rowOf (pos t)

    toℕ-rows : ∀ t x → toℕ (rows t x) ≡ row (at t x)
    toℕ-rows t x = FinP.toℕ-fromℕ< (rowBound (at t x))

  ----------------------------------------------------------------------
  -- Column-standard tableaux have column-standard tabloids (the hypothesis of Lemma 8.3)

  colstd-rows : ∀ t → ColumnStandard t → TD.ColumnStandard (rows t) (colOf (pos t))
  colstd-rows t cst x y cxy x<y = go (ℕP.<-cmp (row (at t x)) (row (at t y)))
    where
    go : Tri (row (at t x) <ℕ row (at t y)) (row (at t x) ≡ row (at t y)) (row (at t y) <ℕ row (at t x)) →
         toℕ (rows t x) <ℕ toℕ (rows t y)
    go (tri< lt _ _) = subst₂′ (sym (toℕ-rows t x)) (sym (toℕ-rows t y)) lt
      where subst₂′ : ∀ {a a′ b b′ : ℕ} → a ≡ a′ → b ≡ b′ → a <ℕ b → a′ <ℕ b′
            subst₂′ refl refl p = p
    go (tri≈ _ eq _) = ⊥-elim (ℕP.<-irrefl (cong toℕ xy) x<y)
      where
      xy : x ≡ y
      xy = trans (sym (at-entry t x))
             (trans (cong (entry t) (cell-inj (cong₂ _,_ cxy eq))) (at-entry t y))
    go (tri> _ _ gt) = ⊥-elim (ℕP.<-asym x<y y<x)
      where
      y<x : toℕ y <ℕ toℕ x
      y<x = subst₂′ (cong toℕ (at-entry t y)) (cong toℕ (at-entry t x))
              (cst (at t y) (at t x) (sym cxy) gt)
        where subst₂′ : ∀ {a a′ b b′ : ℕ} → a ≡ a′ → b ≡ b′ → a <ℕ b → a′ <ℕ b′
              subst₂′ refl refl p = p

  ----------------------------------------------------------------------
  -- A row-standard tableau is determined by its tabloid

  private
    -- least-entry step: assuming the cells in columns left of i agree, entry t′ i ≤ entry t i
    step : ∀ (t t′ : Tableau) → RowStandard t′ → (∀ x → rows t′ x ≡ rows t x) → ∀ i →
      (∀ j → col j <ℕ col i → entry t j ≡ entry t′ j) →
      entry t i ≡ entry t′ i ⊎ entry t′ i Fin.< entry t i
    step t t′ rs′ rEq i ih = go (ℕP.<-cmp (col j) (col i))
      where
      a = entry t i
      j = at t′ a
      ej : entry t′ j ≡ a
      ej = at-entry t′ a
      rj : row j ≡ row i
      rj = trans (sym (toℕ-rows t′ a))
             (trans (cong toℕ (rEq a))
               (trans (toℕ-rows t a) (cong row (at-unique t i a refl))))
      go : Tri (col j <ℕ col i) (col j ≡ col i) (col i <ℕ col j) →
           entry t i ≡ entry t′ i ⊎ entry t′ i Fin.< entry t i
      go (tri< lt _ _) = ⊥-elim (ℕP.<-irrefl (cong col jeqi) lt)
        where jeqi : j ≡ i
              jeqi = distinct t j i (trans (ih j lt) ej)
      go (tri≈ _ ceq _) = inj₁ (trans (sym ej) (cong (entry t′) (cell-inj (cong₂ _,_ ceq rj))))
      go (tri> _ _ gt) = inj₂ (subst (λ w → entry t′ i Fin.< w) ej (rs′ i j (sym rj) gt))

    combine : ∀ {a b : Fin n} → (a ≡ b ⊎ b Fin.< a) → (b ≡ a ⊎ a Fin.< b) → a ≡ b
    combine (inj₁ e) _ = e
    combine (inj₂ _) (inj₁ e) = sym e
    combine (inj₂ p) (inj₂ q) = ⊥-elim (ℕP.<-asym p q)

  std-tabloid-injective : ∀ t t′ → RowStandard t → RowStandard t′ →
    (∀ x → rows t x ≡ rows t′ x) → word t ≡ word t′
  std-tabloid-injective t t′ rs rs′ r =
    trans (sym (VecP.tabulate∘lookup (word t)))
      (trans (VecP.tabulate-cong (λ i → all-eq i)) (VecP.tabulate∘lookup (word t′)))
    where
    all-eq : ∀ i → entry t i ≡ entry t′ i
    all-eq i = <-rec (λ c → ∀ i → col i ≡ c → entry t i ≡ entry t′ i) rec (col i) i refl
      where
      rec : ∀ c → (∀ {c′} → c′ <ℕ c → ∀ j → col j ≡ c′ → entry t j ≡ entry t′ j) →
            ∀ i → col i ≡ c → entry t i ≡ entry t′ i
      rec c ih i ci = combine (step t t′ rs′ (λ x → sym (r x)) i ihL)
                              (step t′ t rs r i (λ j lt → sym (ihL j lt)))
        where
        ihL : ∀ j → col j <ℕ col i → entry t j ≡ entry t′ j
        ihL j lt = ih (subst (col j <ℕ_) ci lt) j refl

  ----------------------------------------------------------------------
  -- Combinations of polytabloids

  Term : Set
  Term = ℤ × Tableau

  -- the coordinate ρ of Σ c_k e_{t_k}
  comb : List Term → Tabloid ℓ n → ℤ
  comb [] ρ = + 0
  comb ((c , t) ∷ l) ρ = c * coef (pos t) ρ + comb l ρ

  -- tableaux of distinct words
  data Distinct : List Term → Set where
    []  : Distinct []
    _∷_ : ∀ {c t l} → All (λ q → word t ≢ word (proj₂ q)) l → Distinct l → Distinct ((c , t) ∷ l)

  private
    comb-++ : ∀ a b ρ → comb (a ++ b) ρ ≡ comb a ρ + comb b ρ
    comb-++ [] b ρ = sym (+-identityˡ (comb b ρ))
    comb-++ ((c , t) ∷ a) b ρ =
      trans (cong (λ w → c * coef (pos t) ρ + w) (comb-++ a b ρ))
        (sym (+-assoc (c * coef (pos t) ρ) (comb a ρ) (comb b ρ)))

    comb-zero : ∀ T ρ → All (λ q → coef (pos (proj₂ q)) ρ ≡ + 0) T → comb T ρ ≡ + 0
    comb-zero [] ρ [] = refl
    comb-zero ((c , t) ∷ T) ρ (z ∷ zs) =
      trans (cong₂ _+_ (trans (cong (c *_) z) (*-zeroʳ c)) (comb-zero T ρ zs)) refl

    distinct-split : ∀ {c t} (l₁ : List Term) {l₂} → Distinct (l₁ ++ (c , t) ∷ l₂) →
      All (λ q → word (proj₂ q) ≢ word t) l₁ × All (λ q → word t ≢ word (proj₂ q)) l₂
      × Distinct (l₁ ++ l₂)
    distinct-split [] (d ∷ ds) = [] , d , ds
    distinct-split (p ∷ l₁) (d ∷ ds) with distinct-split l₁ ds
    ... | a₁ , a₂ , dd = all-mid l₁ d ∷ a₁ , a₂ , (all-remove l₁ d ∷ dd)

  -- the order on terms: dominance of the tabloids
  _<ᵀ_ : Term → Term → Set
  p <ᵀ q = rows (proj₂ p) ◁ rows (proj₂ q)

  open Maximal _<ᵀ_ ◁-trans ◁-irrefl (λ p q → rows (proj₂ p) ◁? rows (proj₂ q))

  private
    StdT : Term → Set
    StdT p = Standard (proj₂ p)

    -- a term other than the maximal one does not meet the tabloid {m}
    others-zero : ∀ (m : Term) → RowStandard (proj₂ m) → ∀ T → All StdT T → All (λ q → ¬ (m <ᵀ q)) T →
      All (λ q → word (proj₂ q) ≢ word (proj₂ m)) T →
      All (λ q → coef (pos (proj₂ q)) (rows (proj₂ m)) ≡ + 0) T
    others-zero m sm [] _ _ _ = []
    others-zero m sm (q ∷ T) (sq ∷ sT) (mq ∷ mT) (dq ∷ dT) =
      point (coef (pos (proj₂ q)) (rows (proj₂ m)) ≟ + 0) ∷ others-zero m sm T sT mT dT
      where
      point : Dec (coef (pos (proj₂ q)) (rows (proj₂ m)) ≡ + 0) →
              coef (pos (proj₂ q)) (rows (proj₂ m)) ≡ + 0
      point (yes z) = z
      point (no nz) = go (coef-below (pos (proj₂ q)) (colstd-rows (proj₂ q) (proj₁ sq))
                            (rows (proj₂ m)) nz)
        where
        go : rows (proj₂ m) ≈T rows (proj₂ q) ⊎ rows (proj₂ m) ◁ rows (proj₂ q) →
             coef (pos (proj₂ q)) (rows (proj₂ m)) ≡ + 0
        go (inj₁ eq) = ⊥-elim (dq (sym (std-tabloid-injective (proj₂ m) (proj₂ q) sm (proj₂ sq) eq)))
        go (inj₂ lt) = ⊥-elim (mq lt)

    -- the split case: the maximal term m = (c , t) has coefficient 0
    split-coeff : ∀ (c : ℤ) t (l₁ l₂ : List Term) →
      All StdT (l₁ ++ (c , t) ∷ l₂) → Distinct (l₁ ++ (c , t) ∷ l₂) →
      All (λ q → ¬ ((c , t) <ᵀ q)) (l₁ ++ (c , t) ∷ l₂) →
      (∀ ρ → comb (l₁ ++ (c , t) ∷ l₂) ρ ≡ + 0) → c ≡ + 0
    split-coeff c t l₁ l₂ std dist mx h =
      trans (sym (trans (+-identityˡ _) (trans (+-identityʳ _) (*-identityʳ c))))
        (trans (sym eq) (h (rows t)))
      where
      sm : Standard t
      sm = all-mid l₁ std
      ds = distinct-split {c} {t} l₁ dist
      z₁ : All (λ q → coef (pos (proj₂ q)) (rows t) ≡ + 0) l₁
      z₁ = others-zero (c , t) (proj₂ sm) l₁ (AllP.++⁻ˡ l₁ std) (AllP.++⁻ˡ l₁ mx) (proj₁ ds)
      z₂ : All (λ q → coef (pos (proj₂ q)) (rows t) ≡ + 0) l₂
      z₂ = others-zero (c , t) (proj₂ sm) l₂ (All.tail (AllP.++⁻ʳ l₁ std))
             (All.tail (AllP.++⁻ʳ l₁ mx)) (All.map (λ {q} d e → d (sym e)) (proj₁ (proj₂ ds)))
      eq : comb (l₁ ++ (c , t) ∷ l₂) (rows t) ≡ + 0 + (c * + 1 + + 0)
      eq = trans (comb-++ l₁ ((c , t) ∷ l₂) (rows t))
             (cong₂ _+_ (comb-zero l₁ (rows t) z₁)
               (cong₂ _+_ (cong (c *_) (coef-leading (pos t) (colstd-rows t (proj₁ sm))))
                          (comb-zero l₂ (rows t) z₂)))

    -- removing a term of coefficient 0 does not change the combination
    drop-zero : ∀ t (l₁ l₂ : List Term) ρ →
      comb (l₁ ++ (+ 0 , t) ∷ l₂) ρ ≡ comb (l₁ ++ l₂) ρ
    drop-zero t l₁ l₂ ρ =
      trans (comb-++ l₁ ((+ 0 , t) ∷ l₂) ρ)
        (trans (cong (λ w → comb l₁ ρ + w) (cong (λ w → w + comb l₂ ρ) (*-zeroˡ (coef (pos t) ρ))))
          (trans (cong (λ w → comb l₁ ρ + w) (+-identityˡ (comb l₂ ρ)))
                 (sym (comb-++ l₁ l₂ ρ))))

  Zeros : List Term → Set
  Zeros = All (λ p → proj₁ p ≡ + 0)

  private
    independent : ∀ k (l : List Term) → length l ≡ k → All StdT l → Distinct l →
      (∀ ρ → comb l ρ ≡ + 0) → Zeros l
    independent zero [] _ _ _ _ = []
    independent (suc k) [] ()
    independent zero (_ ∷ _) ()
    independent (suc k) (x ∷ l) len std dist h =
      finish k (x ∷ l) len std dist h (maximal x l)
      where
      finish : ∀ k (L : List Term) → length L ≡ suc k → All StdT L → Distinct L →
        (∀ ρ → comb L ρ ≡ + 0) →
        (∃ λ l₁ → ∃ λ m → ∃ λ l₂ → (L ≡ l₁ ++ m ∷ l₂) × All (λ y → ¬ (m <ᵀ y)) L) → Zeros L
      finish k .(l₁ ++ (c , t) ∷ l₂) len std dist h (l₁ , (c , t) , l₂ , refl , mx) =
        all-insert z₁ c0 z₂
        where
        c0 : c ≡ + 0
        c0 = split-coeff c t l₁ l₂ std dist mx h
        h′ : ∀ ρ → comb (l₁ ++ l₂) ρ ≡ + 0
        h′ ρ = trans (sym (drop-zero t l₁ l₂ ρ))
                 (trans (cong (λ w → comb (l₁ ++ (w , t) ∷ l₂) ρ) (sym c0)) (h ρ))
        len′ : length (l₁ ++ l₂) ≡ k
        len′ = ℕP.suc-injective (trans (sym (lengths l₁ l₂)) len)
          where
          lengths : ∀ (a b : List Term) → length (a ++ (c , t) ∷ b) ≡ suc (length (a ++ b))
          lengths [] b = refl
          lengths (_ ∷ a) b = cong suc (lengths a b)
        rec = independent k (l₁ ++ l₂) len′ (all-remove l₁ std)
                (proj₂ (proj₂ (distinct-split {c} {t} l₁ dist))) h′
        z₁ : Zeros l₁
        z₁ = AllP.++⁻ˡ l₁ rec
        z₂ : Zeros l₂
        z₂ = AllP.++⁻ʳ l₁ rec

  -- James, Theorem 8.4 (independence): the polytabloids of distinct standard tableaux
  standard-polytabloids-independent : ∀ (l : List Term) → All StdT l → Distinct l →
    (∀ ρ → comb l ρ ≡ + 0) → Zeros l
  standard-polytabloids-independent l = independent (length l) l refl
