{-# OPTIONS --safe --without-K #-}
-- Straightening of products of brackets: every array is an integral combination of standard arrays.
--
-- An array T is a list of columns, each a list of entries from {0, …, n−1}. A word w ∈ {1..a}^n (a map from
-- entries to letters) gives the bracket monomial
--     V w T = ∏_{A column of T} ε(w(A₀), w(A₁), …)                               (`V`),
-- with ε the sign of a word. For a bijective filling of the a × k rectangle, V w T is the coefficient at w of the
-- polytabloid of T (`Arithmetic.SpechtStraightening`). T is standard (`Standard`) if the entries increase
-- strictly down every column and T_c(r) < T_{c+1}(r) in every row r that both columns have.
--
-- One step. Sort the columns; this multiplies V by the product of the signs of the columns. If T is not standard, take
-- adjacent columns A, B and the first row r with A_r > B_r, and write
--     A = A′ ++ X,   B = Y ++ B′,   X = (A_r, A_{r+1}, …),   Y = (B₀, …, B_r).
-- If A has at least a entries then |X| + |Y| = |A| + 1 > a, and the belt relation
-- (`Arithmetic.BeltRelation.belt-labels`) replaces the pair A, B by the pairs A′ ++ S, C ++ B′, where (S, C) runs through
-- the other splittings of X ++ Y with |S| = |X|, with coefficients ±1 (`step`).
--
-- Termination. Every entry of Y is smaller than every entry of X, so S ≠ X has a smaller sum than X. Hence
--     Φ(T) = Σ_c (k − c) · (sum of the entries of column c),        c = 0, …, k−1        (`Φ`),
-- decreases strictly: entry sum moves from column c to column c + 1 (`step-reduces`). Φ does not see the order
-- inside a column. So Φ(T) + 1 rounds suffice, where Φ(T) ≤ k·(sum of all entries); no lexicographic order on
-- fillings is needed.
--
-- Results. `straighten T` is an explicit list of pairs (integer, array).
--   * `straighten-value`: V w T = Σ cᵢ V w Tᵢ for all w, if every column of T has at least a entries. (For
--     columns with more than a entries both sides are 0; the relevant case is height a.)
--   * `straighten-standard`: if the entries of T are pairwise different, every Tᵢ is standard, has the column
--     heights of T, and is a rearrangement of the entries of T. This holds for all heights.
-- Bracket monomials with a column shorter than a are not covered by `straighten-value`.
-- References: W. Fulton, Young Tableaux, §7.4 and §8.1; G. D. James, LNM 682, §§7–8. The usual termination
-- arguments order the fillings lexicographically or by dominance; Φ is used here instead.
-- Setting: Chen–Yuan, arXiv:2611.28474v2 (theorem numbers not checked here).
module Arithmetic.BracketStraightening where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _*_)
import Data.Nat.Properties as NP
open import Data.Nat.ListAction using (sum)
open import Data.Nat.ListAction.Properties using (sum-++; sum-↭)
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.Fin.Base using (Fin; toℕ; _<_; _≤_)
open import Data.Fin.Properties using (_<?_; _≤?_; toℕ-injective)
open import Data.List.Base as List using (List; []; _∷_; _++_; length; map; concat)
open import Data.List.Properties using (length-++)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.All as All using (All; []; _∷_)
import Data.List.Relation.Unary.All.Properties as AllP
open import Data.List.Relation.Unary.AllPairs using (AllPairs; []; _∷_)
open import Data.List.Relation.Unary.Linked using (Linked; []; [-]; _∷_)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_; ↭-refl; ↭-sym; ↭-trans; prep; swap; ↭-reflexive)
open import Data.List.Relation.Binary.Permutation.Propositional.Properties using (map⁺; ++⁺; ++⁺ˡ; ++⁺ʳ; ↭-length; shift; ++-assoc)
open import Data.Vec.Base as Vec using (Vec; []; _∷_; toList; fromList)
open import Data.Vec.Properties using (toList∘fromList; length-toList)
import Data.List.Properties as LP
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (⊤; tt)
open import Data.Empty using (⊥-elim)
open import Data.Integer.Base as ZB using (ℤ; +_; -[1+_])
import Data.Integer.Properties as Z
open import Relation.Nullary using (¬_; Dec; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst; subst₂; module ≡-Reasoning)

open import Algebra.Alternating Z.+-*-commutativeRing using (alt-map; alt-cong)
open import Matrix.Determinant.Sign Z.+-*-commutativeRing using (ε; sort; insert; Sorted; sort-sorted; sort-alternating)
open import Ring.IntegerSolver Z.+-*-commutativeRing using (solve; _:=_; _:+_; _:*_; :-_; con)
open import Arithmetic.PluckerExchange Z.+-*-commutativeRing using (sgn)
open import Arithmetic.BeltRelation Z.+-*-commutativeRing

module _ {n : ℕ} where

  -- Columns and arrays with entries in {0, …, n−1}.
  Col Array : Set
  Col = List (Fin n)
  Array = List Col

  -- Formal integral combinations of arrays.
  Comb : Set
  Comb = List (ℤ × Array)

  total : Col → ℕ
  total A = sum (map toℕ A)

  heights : Array → List ℕ
  heights = map length

  ----------------------------------------------------------------------
  -- Standard arrays

  -- A_r < B_r in every row r that both columns have.
  data Below : Col → Col → Set where
    endˡ : ∀ {B} → Below [] B
    endʳ : ∀ {A} → Below A []
    _∷_  : ∀ {x y A B} → x < y → Below A B → Below (x ∷ A) (y ∷ B)

  Rows : Array → Set
  Rows = Linked Below

  Columns : Array → Set
  Columns = All (AllPairs _<_)

  Standard : Array → Set
  Standard T = Columns T × Rows T

  ----------------------------------------------------------------------
  -- The first row where two columns violate the order

  -- A = A′ ++ X, B = Y ++ B′, where X starts and Y ends in the first row r with ¬ A_r < B_r.
  data Violation : (A B A′ X Y B′ : Col) → Set where
    stop : ∀ {x y A B} → ¬ x < y → Violation (x ∷ A) (y ∷ B) [] (x ∷ A) (y ∷ []) B
    skip : ∀ {x y A B A′ X Y B′} → x < y → Violation A B A′ X Y B′ → Violation (x ∷ A) (y ∷ B) (x ∷ A′) X (y ∷ Y) B′

  data Compare (A B : Col) : Set where
    rows : Below A B → Compare A B
    cut  : ∀ A′ X Y B′ → Violation A B A′ X Y B′ → Compare A B

  private
    compare-cons : ∀ {x y A B} → Dec (x < y) → Compare A B → Compare (x ∷ A) (y ∷ B)
    compare-cons {x} {y} {A} {B} (no x≮y) _ = cut [] (x ∷ A) (y ∷ []) B (stop x≮y)
    compare-cons (yes x<y) (rows b) = rows (x<y ∷ b)
    compare-cons {x} {y} (yes x<y) (cut A′ X Y B′ v) = cut (x ∷ A′) X (y ∷ Y) B′ (skip x<y v)

  compare : ∀ A B → Compare A B
  compare [] B = rows endˡ
  compare (x ∷ A) [] = rows endʳ
  compare (x ∷ A) (y ∷ B) = compare-cons (x <? y) (compare A B)

  violation-left : ∀ {A B A′ X Y B′} → Violation A B A′ X Y B′ → A ≡ A′ ++ X
  violation-left (stop _) = refl
  violation-left (skip _ v) = cong (_ ∷_) (violation-left v)

  violation-right : ∀ {A B A′ X Y B′} → Violation A B A′ X Y B′ → B ≡ Y ++ B′
  violation-right (stop _) = refl
  violation-right (skip _ v) = cong (_ ∷_) (violation-right v)

  -- |X ++ Y| = |A| + 1.
  violation-length : ∀ {A B A′ X Y B′} → Violation A B A′ X Y B′ → length (X ++ Y) ≡ suc (length A)
  violation-length {A = A} {X = X} {Y} v = trans (length-++ X) (trans (NP.+-comm (length X) (length Y)) (go v))
    where
    go : ∀ {A B A′ X Y B′} → Violation A B A′ X Y B′ → length Y + length X ≡ suc (length A)
    go (stop _) = refl
    go (skip _ v) = cong suc (go v)

  -- An entry of Y separates Y from X.
  violation-bound : ∀ {A B A′ X Y B′} → Violation A B A′ X Y B′ → AllPairs _<_ A → AllPairs _<_ B →
    All (λ x → All (λ y → ¬ x ≡ y) B) A →
    Σ (Fin n) (λ m → m ∈ Y × All (λ x → m < x) X × All (λ y → y ≤ m) Y)
  violation-bound {x ∷ A} {y ∷ B} (stop x≮y) (x<A ∷ _) _ ((x≢y ∷ _) ∷ _) =
    y , here refl , (y<x ∷ All.map (NP.<-trans y<x) x<A) , (NP.≤-refl ∷ [])
    where
    y<x : y < x
    y<x = NP.≤∧≢⇒< (NP.≮⇒≥ x≮y) (λ e → x≢y (sym (toℕ-injective e)))
  violation-bound (skip x<y v) (_ ∷ incA) (y<B ∷ incB) (_ ∷ ne)
    with violation-bound v incA incB (All.map (λ { (_ ∷ q) → q }) ne)
  ... | m , m∈Y , lo , hi = m , there m∈Y , lo , (NP.<⇒≤ (All.lookup y<B (subst (m ∈_) (sym (violation-right v)) (∈-++ˡ m∈Y))) ∷ hi)
    where open import Data.List.Membership.Propositional.Properties using () renaming (∈-++⁺ˡ to ∈-++ˡ)

  ----------------------------------------------------------------------
  -- Splittings of X ++ Y other than (X, Y)

  others : Col → Col → List (ℤ × Col × Col)
  others [] Y = []
  others (x ∷ X) Y = map (relabel (+ 1) (consˡ x)) (others X Y)
    ++ map (relabel (sgn (suc (length X))) (consʳ x)) (sel (suc (length X)) (X ++ Y))

  -- The splitting (X, Y) comes first, with sign + 1.
  sel-first : ∀ X Y → sel (length X) (X ++ Y) ≡ (+ 1 , X , Y) ∷ others X Y
  sel-first [] Y = refl
  sel-first (x ∷ X) Y = cong (λ l → map (relabel (+ 1) (consˡ x)) l ++ map (relabel (sgn (suc (length X))) (consʳ x)) (sel (suc (length X)) (X ++ Y)))
    (sel-first X Y)

  -- s has length p and s ++ c rearranges z.
  Splits : ℕ → Col → Col × Col → Set
  Splits p z (s , c) = length s ≡ p × s ++ c ↭ z

  sel-splits : ∀ p z → Points (Splits p z) (sel p z)
  sel-splits zero z = (refl , ↭-refl) ∷ []
  sel-splits (suc p) [] = []
  sel-splits (suc p) (x ∷ z) = AllP.++⁺
    (points-relabel (+ 1) (consˡ x) (All.map (λ { (e , q) → cong suc e , prep x q }) (sel-splits p z)))
    (points-relabel (sgn (suc p)) (consʳ x)
      (All.map (λ { {_ , s , c} (e , q) → e , ↭-trans (shift x s c) (prep x q) }) (sel-splits (suc p) z)))

  others-splits : ∀ X Y → Points (Splits (length X) (X ++ Y)) (others X Y)
  others-splits X Y with subst (Points (Splits (length X) (X ++ Y))) (sel-first X Y) (sel-splits (length X) (X ++ Y))
  ... | _ ∷ q = q

  module _ {m : ℕ} where
    -- p entries that are at most m have sum at most p·m.
    sel-total : ∀ p {Y} → All (λ y → toℕ y ℕ.≤ m) Y → Points (λ t → total (proj₁ t) ℕ.≤ p * m) (sel p Y)
    sel-total zero _ = ℕ.z≤n ∷ []
    sel-total (suc p) [] = []
    sel-total (suc p) {y ∷ Y} (y≤m ∷ hi) = AllP.++⁺
      (points-relabel (+ 1) (consˡ y) (All.map (NP.+-mono-≤ y≤m) (sel-total p hi)))
      (points-relabel (sgn (suc p)) (consʳ y) (sel-total (suc p) hi))

    -- |X| + j entries of X ++ Y have sum at most ΣX + j·m.
    sel-above : ∀ j {X Y} → All (λ x → m ℕ.< toℕ x) X → All (λ y → toℕ y ℕ.≤ m) Y →
      ∀ p → p ≡ length X + j → Points (λ t → total (proj₁ t) ℕ.≤ total X + j * m) (sel p (X ++ Y))
    sel-above j [] hi _ refl = sel-total j hi
    sel-above j {x ∷ X} (m<x ∷ lo) hi _ refl = AllP.++⁺
      (points-relabel (+ 1) (consˡ x) (All.map (λ {t} le → NP.≤-trans (NP.+-monoʳ-≤ (toℕ x) le)
        (NP.≤-reflexive (sym (NP.+-assoc (toℕ x) (total X) (j * m))))) (sel-above j lo hi _ refl)))
      (points-relabel (sgn (suc (length X + j))) (consʳ x) (All.map (λ {t} le → NP.≤-trans le bound)
        (sel-above (suc j) lo hi _ (sym (NP.+-suc (length X) j)))))
      where
      bound : total X + suc j * m ℕ.≤ (toℕ x + total X) + j * m
      bound = NP.≤-trans (NP.≤-reflexive (lemma (total X) m (j * m))) (NP.+-monoˡ-≤ (j * m) (NP.+-monoˡ-≤ (total X) (NP.<⇒≤ m<x)))
        where
        lemma : ∀ s m q → s + (m + q) ≡ (m + s) + q
        lemma = solve-∀

    -- Every other splitting puts a smaller sum on the left.
    others-total : ∀ {X Y} → All (λ x → m ℕ.< toℕ x) X → All (λ y → toℕ y ℕ.≤ m) Y →
      Points (λ t → total (proj₁ t) ℕ.< total X) (others X Y)
    others-total [] hi = []
    others-total {x ∷ X} (m<x ∷ lo) hi = AllP.++⁺
      (points-relabel (+ 1) (consˡ x) (All.map (NP.+-monoʳ-< (toℕ x)) (others-total lo hi)))
      (points-relabel (sgn (suc (length X))) (consʳ x) (All.map (λ {t} le → NP.≤-<-trans le bound)
        (sel-above 1 lo hi _ (sym (NP.+-comm (length X) 1)))))
      where
      bound : total X + 1 * m ℕ.< toℕ x + total X
      bound = subst₂ ℕ._<_ (trans (NP.+-comm m (total X)) (cong (λ q → total X + q) (sym (NP.*-identityˡ m)))) refl (NP.+-monoˡ-< (total X) m<x)

  ----------------------------------------------------------------------
  -- One step on an array with sorted columns

  exchanged : Col → Col → Array → Col × Col → Array
  exchanged A′ B′ T (S , C) = (A′ ++ S) ∷ (C ++ B′) ∷ T

  exchange : (A′ X Y B′ : Col) → Array → Comb
  exchange A′ X Y B′ T = map (relabel (ZB.- + 1) (exchanged A′ B′ T)) (others X Y)

  private
    join : ∀ {A B T} → Compare A B → Rows (B ∷ T) ⊎ Comb → Rows (A ∷ B ∷ T) ⊎ Comb
    join {T = T} (cut A′ X Y B′ _) _ = inj₂ (exchange A′ X Y B′ T)
    join (rows b) (inj₁ r) = inj₁ (b ∷ r)
    join {A} (rows b) (inj₂ l) = inj₂ (map (relabel (+ 1) (A ∷_)) l)

  -- Either the rows of T increase, or a combination that replaces T.
  step : ∀ T → Rows T ⊎ Comb
  step [] = inj₁ []
  step (A ∷ []) = inj₁ [-]
  step (A ∷ B ∷ T) = join (compare A B) (step (B ∷ T))

  -- A property of the replacing combination, if there is one.
  Replaced : ∀ {T} → (Comb → Set) → Rows T ⊎ Comb → Set
  Replaced P (inj₁ _) = ⊤
  Replaced P (inj₂ l) = P l

  ----------------------------------------------------------------------
  -- The weight decreases

  Φ : Array → ℕ
  Φ [] = 0
  Φ (A ∷ T) = suc (length T) * total A + Φ T

  -- T′ has the heights and the entries of T.
  Reach : Array → Array → Set
  Reach T T′ = heights T′ ≡ heights T × concat T′ ↭ concat T

  reach-trans : ∀ {T T′ T″} → Reach T T′ → Reach T′ T″ → Reach T T″
  reach-trans (h , p) (h′ , p′) = trans h′ h , ↭-trans p′ p

  Smaller : Array → Array → Set
  Smaller T T′ = Reach T T′ × Φ T′ ℕ.< Φ T

  private
    heights-length : ∀ T T′ → heights T′ ≡ heights T → length T′ ≡ length T
    heights-length [] [] _ = refl
    heights-length (_ ∷ T) (_ ∷ T′) e = cong suc (heights-length T T′ (∷-injectiveʳ e))
      where open import Data.List.Properties using (∷-injectiveʳ)

    total-↭ : ∀ {A B : Col} → A ↭ B → total A ≡ total B
    total-↭ p = sum-↭ (map⁺ toℕ p)

    total-++ : ∀ (A B : Col) → total (A ++ B) ≡ total A + total B
    total-++ A B = trans (cong sum (map-++ toℕ A B)) (sum-++ (map toℕ A) (map toℕ B))
      where open import Data.List.Properties using (map-++)

    -- Φ in terms of the first column and the first two columns together.
    Φ-two : ∀ A B T → Φ (A ∷ B ∷ T) ≡ total A + (suc (length T) * total (A ++ B) + Φ T)
    Φ-two A B T = trans (lemma (length T) (total A) (total B) (Φ T))
      (cong (λ s → total A + (suc (length T) * s + Φ T)) (sym (total-++ A B)))
      where
      lemma : ∀ l a b f → suc (suc l) * a + (suc l * b + f) ≡ a + (suc l * (a + b) + f)
      lemma = solve-∀

  smaller-cons : ∀ A {T T′} → Smaller T T′ → Smaller (A ∷ T) (A ∷ T′)
  smaller-cons A {T} {T′} ((h , p) , lt) = (cong (length A ∷_) h , ++⁺ˡ A p) ,
    subst (λ l → suc l * total A + Φ T′ ℕ.< suc (length T) * total A + Φ T) (sym (heights-length T T′ h))
      (NP.+-monoʳ-< (suc (length T) * total A) lt)

  private
    regroup : ∀ (A′ S C B′ : Col) → (A′ ++ S) ++ (C ++ B′) ↭ A′ ++ ((S ++ C) ++ B′)
    regroup A′ S C B′ = ↭-reflexive (trans (LP.++-assoc A′ S (C ++ B′)) (cong (A′ ++_) (sym (LP.++-assoc S C B′))))

    exchanged-heights : ∀ A′ X Y B′ T {t} → Splits (length X) (X ++ Y) t →
      heights (exchanged A′ B′ T t) ≡ heights ((A′ ++ X) ∷ (Y ++ B′) ∷ T)
    exchanged-heights A′ X Y B′ T {S , C} (e , q) = cong₂ (λ i j → i ∷ j ∷ heights T)
      (trans (length-++ A′) (trans (cong (λ q → length A′ + q) e) (sym (length-++ A′))))
      (trans (length-++ C) (trans (cong (_+ length B′) len-C) (sym (length-++ Y))))
      where
      len-C : length C ≡ length Y
      len-C = NP.+-cancelˡ-≡ (length X) _ _ (trans (cong (_+ length C) (sym e))
        (trans (sym (length-++ S)) (trans (↭-length q) (length-++ X))))

    exchanged-smaller : ∀ A′ X Y B′ T {t} → Splits (length X) (X ++ Y) t → total (proj₁ t) ℕ.< total X →
      Smaller ((A′ ++ X) ∷ (Y ++ B′) ∷ T) (exchanged A′ B′ T t)
    exchanged-smaller A′ X Y B′ T {S , C} (e , q) lt = (exchanged-heights A′ X Y B′ T (e , q) , perm) , weight
      where
      two : (A′ ++ S) ++ (C ++ B′) ↭ (A′ ++ X) ++ (Y ++ B′)
      two = ↭-trans (regroup A′ S C B′) (↭-trans (++⁺ˡ A′ (++⁺ʳ B′ q)) (↭-sym (regroup A′ X Y B′)))
      perm : (A′ ++ S) ++ ((C ++ B′) ++ concat T) ↭ (A′ ++ X) ++ ((Y ++ B′) ++ concat T)
      perm = ↭-trans (↭-sym (++-assoc (A′ ++ S) (C ++ B′) (concat T)))
        (↭-trans (++⁺ʳ (concat T) two) (++-assoc (A′ ++ X) (Y ++ B′) (concat T)))
      weight : Φ ((A′ ++ S) ∷ (C ++ B′) ∷ T) ℕ.< Φ ((A′ ++ X) ∷ (Y ++ B′) ∷ T)
      weight = subst₂ ℕ._<_ (sym (Φ-two (A′ ++ S) (C ++ B′) T)) (sym (Φ-two (A′ ++ X) (Y ++ B′) T))
        (subst (λ s → total (A′ ++ S) + (suc (length T) * s + Φ T) ℕ.< _) (sym (total-↭ two))
          (NP.+-monoˡ-< _ (subst₂ ℕ._<_ (sym (total-++ A′ S)) (sym (total-++ A′ X)) (NP.+-monoʳ-< (total A′) lt))))

    unique-++ : ∀ (xs : Col) {ys} → Unique (xs ++ ys) → Unique ys × All (λ x → All (λ y → ¬ x ≡ y) ys) xs
    unique-++ [] u = u , []
    unique-++ (x ∷ xs) (h ∷ u) with unique-++ xs u
    ... | uy , cross = uy , (AllP.++⁻ʳ xs h ∷ cross)

    exchange-reduces : ∀ {A B A′ X Y B′} T → Violation A B A′ X Y B′ → AllPairs _<_ A → AllPairs _<_ B →
      All (λ x → All (λ y → ¬ x ≡ y) B) A → Points (Smaller (A ∷ B ∷ T)) (exchange A′ X Y B′ T)
    exchange-reduces {A′ = A′} {X} {Y} {B′} T v incA incB ne with violation-bound v incA incB ne | violation-left v | violation-right v
    ... | m , _ , lo , hi | refl | refl = points-relabel (ZB.- + 1) (exchanged A′ B′ T)
      (All.zipWith (λ (sp , lt) → exchanged-smaller A′ X Y B′ T sp lt) (others-splits X Y , others-total lo hi))

    join-reduces : ∀ {A B T} (c : Compare A B) (o : Rows (B ∷ T) ⊎ Comb) → AllPairs _<_ A → AllPairs _<_ B →
      All (λ x → All (λ y → ¬ x ≡ y) B) A → Replaced (Points (Smaller (B ∷ T))) o →
      Replaced (Points (Smaller (A ∷ B ∷ T))) (join c o)
    join-reduces {T = T} (cut _ _ _ _ v) _ incA incB ne _ = exchange-reduces T v incA incB ne
    join-reduces (rows b) (inj₁ r) _ _ _ _ = tt
    join-reduces {A} (rows b) (inj₂ l) _ _ _ h = points-relabel (+ 1) (A ∷_) (All.map (smaller-cons A) h)

  -- Every array of the step has the heights and entries of T, and a smaller weight.
  step-reduces : ∀ T → Columns T → Unique (concat T) → Replaced (Points (Smaller T)) (step T)
  step-reduces [] _ _ = tt
  step-reduces (A ∷ []) _ _ = tt
  step-reduces (A ∷ B ∷ T) (incA ∷ incB ∷ inc) u =
    join-reduces (compare A B) (step (B ∷ T)) incA incB (All.map (AllP.++⁻ˡ B) (proj₂ (unique-++ A u)))
      (step-reduces (B ∷ T) (incB ∷ inc) (proj₁ (unique-++ A u)))

  ----------------------------------------------------------------------
  -- Sorting the columns

  sortCol : Col → Col
  sortCol A = toList (sort (fromList A))

  signCol : Col → ℤ
  signCol A = ε (fromList A)

  sortArray : Array → Array
  sortArray = map sortCol

  signArray : Array → ℤ
  signArray [] = + 1
  signArray (A ∷ T) = signCol A ZB.* signArray T

  private
    insert-↭ : ∀ {d} (x : Fin n) (v : Vec (Fin n) d) → toList (insert x v) ↭ x ∷ toList v
    insert-↭ x [] = ↭-refl
    insert-↭ x (y ∷ v) with x ≤? y
    ... | yes _ = ↭-refl
    ... | no _ = ↭-trans (prep y (insert-↭ x v)) (swap y x ↭-refl)

    sort-↭ : ∀ {d} (v : Vec (Fin n) d) → toList (sort v) ↭ toList v
    sort-↭ [] = ↭-refl
    sort-↭ (x ∷ v) = ↭-trans (insert-↭ x (sort v)) (prep x (sort-↭ v))

  sortCol-↭ : ∀ A → sortCol A ↭ A
  sortCol-↭ A = subst (sortCol A ↭_) (toList∘fromList A) (sort-↭ (fromList A))

  sort-reach : ∀ T → Reach T (sortArray T)
  sort-reach [] = refl , ↭-refl
  sort-reach (A ∷ T) = cong₂ _∷_ (↭-length (sortCol-↭ A)) (proj₁ (sort-reach T)) , ++⁺ (sortCol-↭ A) (proj₂ (sort-reach T))

  sort-Φ : ∀ T → Φ (sortArray T) ≡ Φ T
  sort-Φ [] = refl
  sort-Φ (A ∷ T) = cong₂ _+_ (cong₂ (λ l s → suc l * s) (heights-length T (sortArray T) (proj₁ (sort-reach T))) (total-↭ (sortCol-↭ A))) (sort-Φ T)

  private
    -- A sorted word without repeated letters increases strictly.
    strict : ∀ {d} (v : Vec (Fin n) d) → Sorted v → Unique (toList v) → AllPairs _<_ (toList v)
    strict [] _ _ = []
    strict (x ∷ []) _ _ = [] ∷ []
    strict (x ∷ y ∷ v) (x≤y , s) ((x≢y ∷ _) ∷ u) with strict (y ∷ v) s u
    ... | y<v ∷ inc = (x<y ∷ All.map (NP.<-trans x<y) y<v) ∷ y<v ∷ inc
      where
      x<y : x < y
      x<y = NP.≤∧≢⇒< x≤y (λ e → x≢y (toℕ-injective e))

    unique-↭ : ∀ {A B : Col} → A ↭ B → Unique A → Unique B
    unique-↭ p u = Unique-resp-↭ (↭⇒↭ₛ p) u
      where
      open import Data.List.Relation.Binary.Permutation.Propositional using (↭⇒↭ₛ)
      open import Relation.Binary.PropositionalEquality using (setoid)
      open import Data.List.Relation.Binary.Permutation.Setoid.Properties (setoid (Fin n)) using (Unique-resp-↭)

    unique-left : ∀ (xs : Col) {ys} → Unique (xs ++ ys) → Unique xs
    unique-left [] _ = []
    unique-left (x ∷ xs) (h ∷ u) = AllP.++⁻ˡ xs h ∷ unique-left xs u

  sort-columns : ∀ T → Unique (concat T) → Columns (sortArray T)
  sort-columns [] _ = []
  sort-columns (A ∷ T) u =
    strict (sort (fromList A)) (sort-sorted (fromList A)) (unique-↭ (↭-sym (sortCol-↭ A)) (unique-left A u))
    ∷ sort-columns T (proj₁ (unique-++ A u))

  ----------------------------------------------------------------------
  -- The rewriting

  private
    continue : ∀ {T} → (Array → Comb) → Rows T ⊎ Comb → Comb
    continue {T} next (inj₁ _) = (+ 1 , T) ∷ []
    continue next (inj₂ l) = bind l next

  -- N rounds of: sort the columns, then replace a nonstandard array by its step.
  rounds : ℕ → Array → Comb
  rounds zero T = (+ 1 , T) ∷ []
  rounds (suc N) T = map (relabel (signArray T) (λ U → U)) (continue (rounds N) (step (sortArray T)))

  straighten : Array → Comb
  straighten T = rounds (suc (Φ T)) T

  -- A standard array with the heights and entries of T.
  StandardOf : Array → Array → Set
  StandardOf T U = Standard U × Reach T U

  private
    continue-standard : ∀ {N T} (next : Array → Comb) → Columns T → Φ T ℕ.≤ N →
      (∀ {U} → Reach T U → Φ U ℕ.< N → Points (StandardOf U) (next U)) →
      (o : Rows T ⊎ Comb) → Replaced (Points (Smaller T)) o → Points (StandardOf T) (continue next o)
    continue-standard next inc _ _ (inj₁ r) _ = ((inc , r) , (refl , ↭-refl)) ∷ []
    continue-standard next inc le ih (inj₂ l) red = points-bind l next
      (All.map (λ {t} (re , lt) → All.map (λ (s , re′) → s , reach-trans re re′) (ih re (NP.<-≤-trans lt le))) red)

  -- More than Φ(T) rounds end in standard arrays.
  rounds-standard : ∀ N T → Unique (concat T) → Φ T ℕ.< N → Points (StandardOf T) (rounds N T)
  rounds-standard (suc N) T u (ℕ.s≤s le) = points-relabel (signArray T) (λ U → U)
    (All.map (λ (s , re) → s , reach-trans (sort-reach T) re)
      (continue-standard (rounds N) (sort-columns T u) (subst (ℕ._≤ N) (sym (sort-Φ T)) le)
        (λ {U} re lt → rounds-standard N U (unique-↭ (↭-sym (proj₂ re)) u′) lt)
        (step (sortArray T)) (step-reduces (sortArray T) (sort-columns T u) u′)))
    where
    u′ : Unique (concat (sortArray T))
    u′ = unique-↭ (↭-sym (proj₂ (sort-reach T))) u

  straighten-standard : ∀ T → Unique (concat T) → Points (StandardOf T) (straighten T)
  straighten-standard T u = rounds-standard (suc (Φ T)) T u NP.≤-refl

  ----------------------------------------------------------------------
  -- The value of the bracket monomial is preserved

  module _ {a : ℕ} (w : Fin n → Fin a) where

    -- The bracket of a column and the bracket monomial of an array at the word w.
    bracket : Col → ℤ
    bracket A = br (map w A)

    V : Array → ℤ
    V [] = + 1
    V (A ∷ T) = bracket A ZB.* V T

    -- Every column has at least a entries.
    Tall : Array → Set
    Tall T = All (a ℕ.≤_) (heights T)

    private
      bracket-alternating : AltL bracket
      bracket-alternating = altl λ d → alt-cong (λ v → cong br (VP.toList-map w v)) (alt-map w (AltL.at br-alternating d))
        where import Data.Vec.Properties as VP

      bracket-sort : ∀ A → bracket A ≡ signCol A ZB.* bracket (sortCol A)
      bracket-sort A = trans (cong bracket (sym (toList∘fromList A))) (sort-alternating (AltL.at bracket-alternating (length A)) (fromList A))

    V-sort : ∀ T → V T ≡ signArray T ZB.* V (sortArray T)
    V-sort [] = refl
    V-sort (A ∷ T) = trans (cong₂ ZB._*_ (bracket-sort A) (V-sort T))
      (solve 4 (λ s b t v → (s :* b) :* (t :* v) := (s :* t) :* (b :* v)) refl (signCol A) (bracket (sortCol A)) (signArray T) (V (sortArray T)))

    private
      exchange-value : ∀ {A B A′ X Y B′} T → Violation A B A′ X Y B′ → a ℕ.≤ length A →
        lc (exchange A′ X Y B′ T) V ≡ V (A ∷ B ∷ T)
      exchange-value {A} {B} {A′} {X} {Y} {B′} T v le = begin
        lc (exchange A′ X Y B′ T) V                          ≡⟨ lc-relabel (ZB.- + 1) (exchanged A′ B′ T) (others X Y) V ⟩
        (ZB.- + 1) ZB.* lc (others X Y) (λ t → V (exchanged A′ B′ T t))
                                                             ≡⟨ cong ((ZB.- + 1) ZB.*_) (lc-cong {l = others X Y} (All.universal (λ t → sym (Z.*-assoc (bracket (A′ ++ proj₁ (proj₂ t))) _ (V T))) (others X Y))) ⟩
        (ZB.- + 1) ZB.* lc (others X Y) (λ t → pair t ZB.* V T)
                                                             ≡⟨ cong ((ZB.- + 1) ZB.*_) (lc-*ʳ (others X Y) pair (V T)) ⟩
        (ZB.- + 1) ZB.* (rest ZB.* V T)                      ≡⟨ solve 3 (λ h r t → (:- con (+ 1)) :* (r :* t) := h :* t :+ (:- ((con (+ 1) :* h :+ r) :* t))) refl (pair (X , Y)) rest (V T) ⟩
        pair (X , Y) ZB.* V T ZB.+ (ZB.- ((+ 1 ZB.* pair (X , Y) ZB.+ rest) ZB.* V T))
                                                             ≡⟨ cong (λ z → pair (X , Y) ZB.* V T ZB.+ (ZB.- (z ZB.* V T))) relation ⟩
        pair (X , Y) ZB.* V T ZB.+ (+ 0)                     ≡⟨ Z.+-identityʳ _ ⟩
        pair (X , Y) ZB.* V T                                ≡⟨ Z.*-assoc (bracket (A′ ++ X)) (bracket (Y ++ B′)) (V T) ⟩
        V ((A′ ++ X) ∷ (Y ++ B′) ∷ T)                        ≡⟨ sym (cong₂ (λ P Q → V (P ∷ Q ∷ T)) (violation-left v) (violation-right v)) ⟩
        V (A ∷ B ∷ T)                                        ∎
        where
        open ≡-Reasoning
        pair : Col × Col → ℤ
        pair t = bracket (A′ ++ proj₁ t) ZB.* bracket (proj₂ t ++ B′)
        rest = lc (others X Y) pair
        relation : + 1 ZB.* pair (X , Y) ZB.+ rest ≡ + 0
        relation = trans (sym (cong (λ l → lc l pair) (sel-first X Y)))
          (belt-labels w (length X) A′ B′ (X ++ Y) (subst (a ℕ.<_) (sym (violation-length v)) (ℕ.s≤s le)))

      join-value : ∀ {A B T} (c : Compare A B) (o : Rows (B ∷ T) ⊎ Comb) → a ℕ.≤ length A →
        Replaced (λ l → lc l V ≡ V (B ∷ T)) o → Replaced (λ l → lc l V ≡ V (A ∷ B ∷ T)) (join c o)
      join-value {T = T} (cut _ _ _ _ v) _ le _ = exchange-value T v le
      join-value (rows b) (inj₁ r) _ _ = tt
      join-value {A} {B} {T} (rows b) (inj₂ l) _ e = trans (lc-relabel (+ 1) (A ∷_) l V) (trans (Z.*-identityˡ _)
        (trans (lc-cong {l = l} (All.universal (λ t → Z.*-comm (bracket A) (V (proj₂ t))) l))
        (trans (lc-*ʳ l V (bracket A)) (trans (cong (ZB._* bracket A) e) (Z.*-comm (V (B ∷ T)) (bracket A))))))

    step-value : ∀ T → Tall T → Replaced (λ l → lc l V ≡ V T) (step T)
    step-value [] _ = tt
    step-value (A ∷ []) _ = tt
    step-value (A ∷ B ∷ T) (le ∷ les) = join-value (compare A B) (step (B ∷ T)) le (step-value (B ∷ T) les)

    private
      -- The heights are those of T, so tall columns stay tall.
      reach-tall : ∀ {T U} → Reach T U → Tall T → Tall U
      reach-tall re = subst (All (a ℕ.≤_)) (sym (proj₁ re))

      continue-value : ∀ {T} (next : Array → Comb) (o : Rows T ⊎ Comb) →
        Replaced (Points (λ U → lc (next U) V ≡ V U)) o → Replaced (λ l → lc l V ≡ V T) o → lc (continue next o) V ≡ V T
      continue-value {T} next (inj₁ _) _ _ = trans (Z.+-identityʳ _) (Z.*-identityˡ (V T))
      continue-value next (inj₂ l) h e = trans (lc-bind l next V) (trans (lc-cong h) e)

      -- The step keeps the heights; no condition on the entries is needed.
      step-heights : ∀ T → Replaced (Points (λ U → heights U ≡ heights T)) (step T)
      step-heights [] = tt
      step-heights (A ∷ []) = tt
      step-heights (A ∷ B ∷ T) = join-heights (compare A B) (step (B ∷ T)) (step-heights (B ∷ T))
        where
        join-heights : ∀ {A B T} (c : Compare A B) (o : Rows (B ∷ T) ⊎ Comb) →
          Replaced (Points (λ U → heights U ≡ heights (B ∷ T))) o → Replaced (Points (λ U → heights U ≡ heights (A ∷ B ∷ T))) (join c o)
        join-heights {T = T} (cut A′ X Y B′ v) _ _ = points-relabel (ZB.- + 1) (exchanged A′ B′ T)
          (All.map (λ sp → trans (exchanged-heights A′ X Y B′ T sp)
            (sym (cong₂ (λ P Q → heights (P ∷ Q ∷ T)) (violation-left v) (violation-right v)))) (others-splits X Y))
        join-heights (rows b) (inj₁ r) _ = tt
        join-heights {A} (rows b) (inj₂ l) h = points-relabel (+ 1) (A ∷_) (All.map (cong (length A ∷_)) h)

    -- Any number of rounds preserves the value; the entries of T may repeat.
    rounds-value : ∀ N T → Tall T → lc (rounds N T) V ≡ V T
    rounds-value zero T _ = trans (Z.+-identityʳ _) (Z.*-identityˡ (V T))
    rounds-value (suc N) T tall = trans (lc-relabel (signArray T) (λ U → U) (continue (rounds N) (step S)) V)
      (trans (cong (signArray T ZB.*_) (continue-value (rounds N) (step S) (each (step S) (step-heights S)) (step-value S tallS)))
        (sym (V-sort T)))
      where
      S = sortArray T
      tallS : Tall S
      tallS = reach-tall (sort-reach T) tall
      each : (o : Rows S ⊎ Comb) → Replaced (Points (λ U → heights U ≡ heights S)) o →
        Replaced (Points (λ U → lc (rounds N U) V ≡ V U)) o
      each (inj₁ _) _ = tt
      each (inj₂ l) h = All.map (λ {t} e → rounds-value N (proj₂ t) (subst (All (a ℕ.≤_)) (sym e) tallS)) h

    straighten-value : ∀ T → Tall T → lc (straighten T) V ≡ V T
    straighten-value T = rounds-value (suc (Φ T)) T
