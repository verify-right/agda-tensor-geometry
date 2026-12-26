{-# OPTIONS --safe --without-K #-}
-- Every polytabloid of rectangular shape is an integral combination of standard polytabloids.
--
-- A tableau t of shape a × k is a bijection from boxes to entries, and v_t is its polytabloid in the ε-form
-- (`Arithmetic.SpechtVector`): v_t(w) = ∏_c ε(w_{t(c,0)}, …, w_{t(c,a−1)}).
--
-- Theorem (`straighten-polytabloid`). For every tableau t the explicit list `straightenTab t` of pairs
-- (cᵢ, sᵢ), cᵢ an integer and sᵢ a standard tableau, satisfies v_t(w) = Σᵢ cᵢ v_{sᵢ}(w) for every word w.
--
-- Proof. Write t as the array of its columns (`columns`). Its bracket monomial is v_t (`V-columns`), so
-- `Arithmetic.BracketStraightening` applies: the columns have exactly a entries. Conversely, a standard array with
-- the heights and the entries of t is the array of a standard tableau (`standard-tableau`): the entries are
-- pairwise different and exhaust 0, …, ka−1, which gives the inverse map.
-- The list may name the same standard tableau more than once; coefficients are not collected.
-- References: W. Fulton, Young Tableaux, §7.4; G. D. James, LNM 682, §8 (Theorem 8.4).
-- Setting: Chen–Yuan, arXiv:2611.28474v2 (theorem numbers not checked here).
module Arithmetic.SpechtStraightening where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin; zero; suc; _↑ˡ_; _↑ʳ_; splitAt; _<_)
open import Data.Fin.Properties using (<-cmp; <-irrefl; splitAt-↑ˡ; splitAt-↑ʳ)
open import Data.List.Base as List using (List; []; _∷_; _++_; length; concat; replicate)
open import Data.List.Properties using (tabulate-cong; length-tabulate; tabulate-lookup; ∷-injective)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-tabulate⁺; ∈-tabulate⁻)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All.Properties as AllP
open import Data.List.Relation.Unary.AllPairs using (AllPairs; []; _∷_)
open import Data.List.Relation.Unary.Linked using ([]; [-]; _∷_)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
import Data.List.Relation.Unary.Unique.Propositional.Properties as UniqueP
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_; ↭-sym)
open import Data.List.Relation.Binary.Permutation.Propositional.Properties using (∈-resp-↭)
open import Data.Vec.Base as Vec using (Vec; []; _∷_; toList; fromList; lookup)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using ([_,_])
open import Data.Empty using (⊥-elim)
open import Data.Integer.Base as ZB using (ℤ; +_)
import Data.Integer.Properties as Z
open import Relation.Nullary using (¬_)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst; subst₂)

open import Matrix.Determinant.Sign Z.+-*-commutativeRing using (ε; Pr; sgn)
open import Tensor.WordBasis using (Word; Perm)
open import Tensor.SpechtColumns using (size; column-vector)
open import Arithmetic.SpechtVector using (rect; box; v; ColumnIncreasing)
open import Arithmetic.SpechtStandard using (RowIncreasing; StdTab; tab)
open import Arithmetic.BeltRelation Z.+-*-commutativeRing using (lc; br; Points)
open import Arithmetic.BracketStraightening

------------------------------------------------------------------------
-- A filling of the rectangle as an array of columns

columns : ∀ {n} a k → (Fin (size (rect a k)) → Fin n) → Array {n}
columns a zero f = []
columns a (suc k) f = List.tabulate (λ r → f (r ↑ˡ size (rect a k))) ∷ columns a k (λ b → f (a ↑ʳ b))

private
  tabulate-++ : ∀ {A : Set} a {m} (f : Fin (a + m) → A) →
    List.tabulate (λ r → f (r ↑ˡ m)) ++ List.tabulate (λ b → f (a ↑ʳ b)) ≡ List.tabulate f
  tabulate-++ zero f = refl
  tabulate-++ (suc a) f = cong (f zero ∷_) (tabulate-++ a (λ i → f (suc i)))

columns-heights : ∀ {n} a k (f : Fin (size (rect a k)) → Fin n) → heights (columns a k f) ≡ replicate k a
columns-heights a zero f = refl
columns-heights a (suc k) f = cong₂ _∷_ (length-tabulate _) (columns-heights a k _)

columns-entries : ∀ {n} a k (f : Fin (size (rect a k)) → Fin n) → concat (columns a k f) ≡ List.tabulate f
columns-entries a zero f = refl
columns-entries a (suc k) f = trans (cong (List.tabulate _ ++_) (columns-entries a k _)) (tabulate-++ a f)

------------------------------------------------------------------------
-- The bracket monomial of the columns is the polytabloid

private
  Pr-list : ∀ {m d} (x : Fin m) (u : Vec (Fin m) d) → Pr x (fromList (toList u)) ≡ Pr x u
  Pr-list x [] = refl
  Pr-list x (y ∷ u) = cong (sgn x y ZB.*_) (Pr-list x u)

  ε-list : ∀ {m d} (u : Vec (Fin m) d) → ε (fromList (toList u)) ≡ ε u
  ε-list [] = refl
  ε-list (x ∷ u) = cong₂ ZB._*_ (Pr-list x u) (ε-list u)

  map-tabulate : ∀ {A B : Set} {d} (w : A → B) (f : Fin d → A) → List.map w (List.tabulate f) ≡ toList (Vec.tabulate (λ i → w (f i)))
  map-tabulate {d = zero} w f = refl
  map-tabulate {d = suc d} w f = cong (w (f zero) ∷_) (map-tabulate w (λ i → f (suc i)))

  take-tabulate : ∀ {A : Set} a {m} (f : Fin (a + m) → A) → Vec.take a (Vec.tabulate f) ≡ Vec.tabulate (λ r → f (r ↑ˡ m))
  take-tabulate zero f = refl
  take-tabulate (suc a) f = cong (f zero ∷_) (take-tabulate a (λ i → f (suc i)))

  drop-tabulate : ∀ {A : Set} a {m} (f : Fin (a + m) → A) → Vec.drop a (Vec.tabulate f) ≡ Vec.tabulate (λ b → f (a ↑ʳ b))
  drop-tabulate zero f = refl
  drop-tabulate (suc a) f = drop-tabulate a (λ i → f (suc i))

V-columns : ∀ {n} a k (w : Fin n → Fin a) (f : Fin (size (rect a k)) → Fin n) →
  V w (columns a k f) ≡ column-vector a (rect a k) (Vec.tabulate (λ b → w (f b)))
V-columns a zero w f = refl
V-columns a (suc k) w f = cong₂ ZB._*_
  (trans (cong br (map-tabulate w (λ r → f (r ↑ˡ size (rect a k))))) (trans (ε-list (Vec.tabulate (λ r → w (f (r ↑ˡ size (rect a k)))))) (cong ε (sym (take-tabulate a (λ b → w (f b)))))))
  (trans (V-columns a k w (λ b → f (a ↑ʳ b))) (cong (column-vector a (rect a k)) (sym (drop-tabulate a (λ b → w (f b))))))

------------------------------------------------------------------------
-- Every array of the right heights comes from a filling

private
  columns-cong : ∀ {n} a k {f g : Fin (size (rect a k)) → Fin n} → (∀ b → f b ≡ g b) → columns a k f ≡ columns a k g
  columns-cong a zero e = refl
  columns-cong a (suc k) e = cong₂ _∷_ (tabulate-cong (λ r → e _)) (columns-cong a k (λ b → e _))

  read-column : ∀ {n a} (A : Col {n}) → length A ≡ a → Σ (Fin a → Fin n) (λ f → List.tabulate f ≡ A)
  read-column A refl = List.lookup A , tabulate-lookup A

read : ∀ {n} a k (U : Array {n}) → heights U ≡ replicate k a → Σ (Fin (size (rect a k)) → Fin n) (λ f → columns a k f ≡ U)
read a zero [] e = (λ ()) , refl
read a (suc k) (A ∷ U) e with read-column A (proj₁ (∷-injective e)) | read a k U (proj₂ (∷-injective e))
... | f , fA | g , gU = h , cong₂ _∷_
  (trans (tabulate-cong (λ r → cong [ f , g ] (splitAt-↑ˡ a r (size (rect a k))))) fA)
  (trans (columns-cong a k (λ b → cong [ f , g ] (splitAt-↑ʳ a (size (rect a k)) b))) gU)
  where
  h : Fin (a + size (rect a k)) → Fin _
  h b = [ f , g ] (splitAt a b)

------------------------------------------------------------------------
-- Standard arrays are standard tableaux

private
  tabulate-pairs : ∀ {A : Set} {R : A → A → Set} {d} (f : Fin d → A) → AllPairs R (List.tabulate f) → ∀ i j → i < j → R (f i) (f j)
  tabulate-pairs f (h ∷ _) zero (suc j) _ = AllP.tabulate⁻ h j
  tabulate-pairs f (_ ∷ p) (suc i) (suc j) (ℕ.s≤s i<j) = tabulate-pairs (λ i → f (suc i)) p i j i<j

  unique-injective : ∀ {A : Set} {d} (f : Fin d → A) → Unique (List.tabulate f) → ∀ i j → f i ≡ f j → i ≡ j
  unique-injective f u i j e with <-cmp i j
  ... | tri< i<j _ _ = ⊥-elim (tabulate-pairs f u i j i<j e)
  ... | tri≈ _ i≡j _ = i≡j
  ... | tri> _ _ j<i = ⊥-elim (tabulate-pairs f u j i j<i (sym e))

  below-at : ∀ {n d} (f g : Fin d → Fin n) → Below (List.tabulate f) (List.tabulate g) → ∀ r → f r < g r
  below-at f g (x<y ∷ _) zero = x<y
  below-at f g (_ ∷ b) (suc r) = below-at (λ i → f (suc i)) (λ i → g (suc i)) b r

  columns-increase : ∀ {n} a k (f : Fin (size (rect a k)) → Fin n) → Columns (columns a k f) →
    ∀ (c : Fin k) (r r′ : Fin a) → r < r′ → f (box c r) < f (box c r′)
  columns-increase a (suc k) f (inc ∷ _) zero r r′ = tabulate-pairs (λ r → f (r ↑ˡ size (rect a k))) inc r r′
  columns-increase a (suc k) f (_ ∷ incs) (suc c) r r′ = columns-increase a k (λ b → f (a ↑ʳ b)) incs c r r′

  rows-increase : ∀ {n} a k (f : Fin (size (rect a k)) → Fin n) → Rows (columns a k f) →
    ∀ (r : Fin a) (c c′ : Fin k) → c < c′ → f (box c r) < f (box c′ r)
  rows-increase a (suc (suc k)) f (b ∷ _) r zero (suc zero) _ = below-at _ _ b r
  rows-increase a (suc (suc k)) f (b ∷ bs) r zero (suc (suc c′)) _ =
    NP.<-trans (below-at _ _ b r) (rows-increase a (suc k) (λ b → f (a ↑ʳ b)) bs r zero (suc c′) (ℕ.s≤s ℕ.z≤n))
  rows-increase a (suc (suc k)) f (_ ∷ bs) r (suc c) (suc c′) (ℕ.s≤s c<c′) = rows-increase a (suc k) (λ b → f (a ↑ʳ b)) bs r c c′ c<c′

-- The array of a tableau.
array : ∀ a k → Perm (size (rect a k)) → Array {size (rect a k)}
array a k t = columns a k (Perm.π t)

array-unique : ∀ a k (t : Perm (size (rect a k))) → Unique (concat (array a k t))
array-unique a k t = subst Unique (sym (columns-entries a k (Perm.π t)))
  (UniqueP.tabulate⁺ (λ {i} {j} e → trans (sym (Perm.π⁻¹π t i)) (trans (cong (Perm.π⁻¹ t) e) (Perm.π⁻¹π t j))))

private
  -- An injective filling with the entries of t is a tableau.
  bijection : ∀ a k (t : Perm (size (rect a k))) (f : Fin (size (rect a k)) → Fin (size (rect a k))) →
    concat (columns a k f) ↭ concat (array a k t) → Unique (concat (columns a k f)) → Σ (Perm (size (rect a k))) (λ s → ∀ b → Perm.π s b ≡ f b)
  bijection a k t f p u = record
    { π = f ; π⁻¹ = λ e → proj₁ (preimage e)
    ; π⁻¹π = λ b → unique-injective f (subst Unique (columns-entries a k f) u) _ _ (sym (proj₂ (preimage (f b))))
    ; ππ⁻¹ = λ e → sym (proj₂ (preimage e)) } , λ b → refl
    where
    preimage : ∀ e → Σ (Fin (size (rect a k))) (λ b → e ≡ f b)
    preimage e = ∈-tabulate⁻ (subst (e ∈_) (columns-entries a k f) (∈-resp-↭ (↭-sym p)
      (subst (e ∈_) (sym (columns-entries a k (Perm.π t))) (subst (_∈ List.tabulate (Perm.π t)) (Perm.ππ⁻¹ t e) (∈-tabulate⁺ (Perm.π⁻¹ t e))))))

-- A standard array with the heights and entries of t is the array of a standard tableau.
standard-tableau : ∀ a k (t : Perm (size (rect a k))) {U} → StandardOf (array a k t) U → Σ (StdTab a k) (λ s → array a k (tab s) ≡ U)
standard-tableau a k t {U} (std , h , p) = build (read a k U (trans h (columns-heights a k (Perm.π t))))
  where
  build : Σ (Fin (size (rect a k)) → Fin (size (rect a k))) (λ f → columns a k f ≡ U) → Σ (StdTab a k) (λ s → array a k (tab s) ≡ U)
  build (f , refl) = record { tab = proj₁ s ; col-inc = columns-increase a k f (proj₁ std) ; row-inc = rows-increase a k f (proj₂ std) } , refl
    where
    s = bijection a k t f p (unique-↭ (↭-sym p) (array-unique a k t))

------------------------------------------------------------------------
-- The straightening of a polytabloid

private
  attach : ∀ {A B : Set} {P : A → Set} (f : ∀ {x} → P x → B) (l : List (ℤ × A)) → Points P l → List (ℤ × B)
  attach f [] [] = []
  attach f ((c , x) ∷ l) (p ∷ ps) = (c , f p) ∷ attach f l ps

  lc-attach : ∀ {A B : Set} {P : A → Set} (f : ∀ {x} → P x → B) (l : List (ℤ × A)) (ps : Points P l) (g : B → ℤ) (h : A → ℤ) →
    (∀ {x} (p : P x) → g (f p) ≡ h x) → lc (attach f l ps) g ≡ lc l h
  lc-attach f [] [] g h e = refl
  lc-attach f ((c , x) ∷ l) (p ∷ ps) g h e = cong₂ (λ i j → c ZB.* i ZB.+ j) (e p) (lc-attach f l ps g h e)

straightenTab : ∀ a k → Perm (size (rect a k)) → List (ℤ × StdTab a k)
straightenTab a k t = attach (λ q → proj₁ (standard-tableau a k t q)) (straighten (array a k t)) (straighten-standard (array a k t) (array-unique a k t))

straighten-polytabloid : ∀ a k (t : Perm (size (rect a k))) (w : Word a (size (rect a k))) →
  v a k t w ≡ lc (straightenTab a k t) (λ s → v a k (tab s) w)
straighten-polytabloid a k t w = trans (sym (V-columns a k (lookup w) (Perm.π t)))
  (trans (sym (straighten-value (lookup w) (array a k t) tall))
    (sym (lc-attach (λ q → proj₁ (standard-tableau a k t q)) (straighten (array a k t)) (straighten-standard (array a k t) (array-unique a k t))
      (λ s → v a k (tab s) w) (V (lookup w))
      (λ q → trans (sym (V-columns a k (lookup w) (Perm.π (tab (proj₁ (standard-tableau a k t q)))))) (cong (V (lookup w)) (proj₂ (standard-tableau a k t q)))))))
  where
  tall : Tall (lookup w) (array a k t)
  tall = subst (All (a ℕ.≤_)) (sym (columns-heights a k (Perm.π t))) (AllP.replicate⁺ k NP.≤-refl)
