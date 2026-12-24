{-# OPTIONS --safe --without-K #-}
-- Products of sparse-plus-low-rank factorizations under the per-row and per-column budget.
--
-- `Per-comp`: if every row and every column of the support L has at most τ positions and those of L′ at most τ′, the
-- composed support `comp L L′` of `Matrix.SparseFactor` has at most τ·τ′ positions in every row and column.
-- `mult-Per`: SFτ r τ M and SFτ r′ τ′ M′ give SFτ (r′+r) (τ·τ′) (M·M′).
-- Proof: counting positions of comp L L′ counts pairs (x, y) ∈ L × L′ with col x = row y (`cnt-comp`):
--     cnt q (comp L L′) = Σ_{x∈L} Σ_{y∈L′} [col x = row y]·[q (row x, col y)].
--   * rows: for q = "row = i₀" the inner sum over y is ≤ τ′ when row x = i₀ and 0 otherwise; the outer sum has ≤ τ terms;
--   * columns: exchange the two sums (`sumL-comm`); for q = "column = j₀" the inner sum over x is ≤ τ when col y = j₀;
--     the outer sum has ≤ τ′ terms.
-- This is the double counting of a bipartite graph with degrees ≤ τ on one side and ≤ τ′ on the other.
open import Algebra.Bundles using (CommutativeRing)
module Matrix.SparseFactorPer {c ℓ} (R : CommutativeRing c ℓ) where

open import Matrix.SparseFactor R
open import Matrix.Base (CommutativeRing.semiring R) using (Matrix; _·_)
open import Data.Nat.Base as ℕ using (ℕ; _≤_; z≤n)
import Data.Nat.Properties as ℕP
open import Data.Fin.Base using (Fin)
open import Data.Fin.Properties using (_≟_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.List.Base using (List; []; _∷_; _++_)
import Data.List.Relation.Unary.All as All
open import Algebra.FoldMap as FoldMap using (rules)
open import Data.Maybe.Base using (Maybe)
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Relation.Nullary.Decidable using (yes; no; ⌊_⌋)
open import Relation.Nullary.Negation using (contradiction)
import Relation.Binary.PropositionalEquality as P
open P using (_≡_; refl; sym; trans; cong; cong₂)
open import Algebra.Properties.CommutativeSemigroup ℕP.+-commutativeSemigroup using () renaming (medial to +-medial)

------------------------------------------------------------------------
-- Sums over lists

sumL : ∀ {A : Set} → (A → ℕ) → List A → ℕ
sumL f [] = 0
sumL f (x ∷ xs) = f x ℕ.+ sumL f xs

private
  sumL-rules : ∀ {A : Set} {f : A → ℕ} → FoldMap.IsFoldMap ℕP.+-0-monoid f (sumL f)
  sumL-rules = rules refl λ _ _ → refl

sumL-++ : ∀ {A : Set} (f : A → ℕ) xs ys → sumL f (xs ++ ys) ≡ sumL f xs ℕ.+ sumL f ys
sumL-++ f = FoldMap.Laws.++-homo ℕP.+-0-monoid {h = sumL f} sumL-rules

sumL-cong : ∀ {A : Set} {f g : A → ℕ} → (∀ x → f x ≡ g x) → ∀ xs → sumL f xs ≡ sumL g xs
sumL-cong e xs = FoldMap.Laws.cong ℕP.+-0-monoid sumL-rules sumL-rules (All.universal e xs)

sumL-+ : ∀ {A : Set} (f g : A → ℕ) xs → sumL (λ x → f x ℕ.+ g x) xs ≡ sumL f xs ℕ.+ sumL g xs
sumL-+ f g = FoldMap.Laws.unique ℕP.+-0-monoid sumL-rules
  (FoldMap.CommutativeLaws.∙-homo ℕP.+-0-commutativeMonoid sumL-rules sumL-rules)

sumL-mono : ∀ {A : Set} {f g : A → ℕ} → (∀ x → f x ≤ g x) → ∀ xs → sumL f xs ≤ sumL g xs
sumL-mono h [] = z≤n
sumL-mono h (x ∷ xs) = ℕP.+-mono-≤ (h x) (sumL-mono h xs)

-- Exchanging the order of summation.
sumL-comm : ∀ {A B : Set} (f : A → B → ℕ) xs ys →
  sumL (λ x → sumL (λ y → f x y) ys) xs ≡ sumL (λ y → sumL (λ x → f x y) xs) ys
sumL-comm f [] ys = sym (go ys)
  where go : ∀ ys → sumL (λ _ → 0) ys ≡ 0
        go [] = refl
        go (_ ∷ ys) = go ys
sumL-comm f (x ∷ xs) ys = trans (cong (sumL (f x) ys ℕ.+_) (sumL-comm f xs ys))
  (sym (sumL-+ (f x) (λ y → sumL (λ x′ → f x′ y) xs) ys))

-- A constant d on the entries satisfying P.
sum-if : ∀ {A : Set} (d : ℕ) (P : A → Bool) xs → sumL (λ x → if P x then d else 0) xs ≡ d ℕ.* cnt P xs
sum-if d P [] = sym (ℕP.*-zeroʳ d)
sum-if d P (x ∷ xs) with P x
... | true = trans (cong (d ℕ.+_) (sum-if d P xs)) (sym (trans (ℕP.*-distribˡ-+ d 1 (cnt P xs)) (cong (ℕ._+ d ℕ.* cnt P xs) (ℕP.*-identityʳ d))))
... | false = sum-if d P xs

-- Σ_y [P y]·[b] ≤ (if b then τ′ else 0) when P holds at most τ′ times.
inner-bound : ∀ {A : Set} (b : Bool) (P : A → Bool) xs {τ′} → cnt P xs ≤ τ′ →
  sumL (λ y → if P y then (if b then 1 else 0) else 0) xs ≤ (if b then τ′ else 0)
inner-bound true P xs h = P.subst (_≤ _) (sym (trans (sum-if 1 P xs) (ℕP.+-identityʳ _))) h
inner-bound false P xs h = P.subst (_≤ 0) (sym (sum-if 0 P xs)) z≤n

------------------------------------------------------------------------
-- Counting the positions of comp L L′

eqb-sym : ∀ {k} (a b : Fin k) → ⌊ a ≟ b ⌋ ≡ ⌊ b ≟ a ⌋
eqb-sym a b with a ≟ b | b ≟ a
... | yes _ | yes _ = refl
... | no _ | no _ = refl
... | yes e | no n = contradiction (sym e) n
... | no n | yes e = contradiction (sym e) n

cnt-cong : ∀ {A : Set} {P Q : A → Bool} → (∀ x → P x ≡ Q x) → ∀ xs → cnt P xs ≡ cnt Q xs
cnt-cong e [] = refl
cnt-cong e (x ∷ xs) = cong₂ (λ b n → (if b then 1 else 0) ℕ.+ n) (e x) (cnt-cong e xs)

cnt-catM : ∀ {A B : Set} (q : B → Bool) (f : A → Maybe B) xs → cnt q (catM f xs) ≡ sumL (λ x → cnt q (maybeList (f x))) xs
cnt-catM q f [] = refl
cnt-catM q f (x ∷ xs) = trans (cnt-++ q (maybeList (f x)) (catM f xs)) (cong (cnt q (maybeList (f x)) ℕ.+_) (cnt-catM q f xs))

-- Pairs (x, y) ∈ L × L′ with col x = row y and q (row x, col y).
H : ∀ {m k n} → (Pos m n → Bool) → Pos m k → Pos k n → ℕ
H q x y = if ⌊ proj₂ x ≟ proj₁ y ⌋ then (if q (proj₁ x , proj₂ y) then 1 else 0) else 0

cnt-match : ∀ {m k n} (q : Pos m n → Bool) (i : Fin m) (l : Fin k) (y : Pos k n) →
  cnt q (maybeList (match i l y)) ≡ H q (i , l) y
cnt-match q i l (l′ , j) with l ≟ l′
... | yes _ = ℕP.+-identityʳ _
... | no _ = refl

cnt-comp : ∀ {m k n} (q : Pos m n → Bool) (L : List (Pos m k)) (L′ : List (Pos k n)) →
  cnt q (comp L L′) ≡ sumL (λ x → sumL (λ y → H q x y) L′) L
cnt-comp q [] L′ = refl
cnt-comp q ((i , l) ∷ L) L′ = trans (cnt-++ q (catM (match i l) L′) (comp L L′))
  (cong₂ ℕ._+_ (trans (cnt-catM q (match i l) L′) (sumL-cong (cnt-match q i l) L′)) (cnt-comp q L L′))

------------------------------------------------------------------------
-- The bounds

row-bound : ∀ {τ τ′ m k n} {L : List (Pos m k)} {L′ : List (Pos k n)} →
  (∀ i → cnt (rowIs i) L ≤ τ) → (∀ l → cnt (rowIs l) L′ ≤ τ′) → ∀ i → cnt (rowIs i) (comp L L′) ≤ τ′ ℕ.* τ
row-bound {τ} {τ′} {L = L} {L′} rL rL′ i₀ = ℕP.≤-trans (ℕP.≤-reflexive (cnt-comp (rowIs i₀) L L′))
  (ℕP.≤-trans (sumL-mono step L) (ℕP.≤-trans (ℕP.≤-reflexive (sum-if τ′ (rowIs i₀) L)) (ℕP.*-monoʳ-≤ τ′ (rL i₀))))
  where
  step : ∀ x → sumL (λ y → H (rowIs i₀) x y) L′ ≤ (if rowIs i₀ x then τ′ else 0)
  step x = inner-bound (⌊ proj₁ x ≟ i₀ ⌋) (λ y → ⌊ proj₂ x ≟ proj₁ y ⌋) L′
    (ℕP.≤-trans (ℕP.≤-reflexive (cnt-cong (λ y → eqb-sym (proj₂ x) (proj₁ y)) L′)) (rL′ (proj₂ x)))

col-bound : ∀ {τ τ′ m k n} {L : List (Pos m k)} {L′ : List (Pos k n)} →
  (∀ l → cnt (colIs l) L ≤ τ) → (∀ j → cnt (colIs j) L′ ≤ τ′) → ∀ j → cnt (colIs j) (comp L L′) ≤ τ′ ℕ.* τ
col-bound {τ} {τ′} {L = L} {L′} cL cL′ j₀ = ℕP.≤-trans (ℕP.≤-reflexive (trans (cnt-comp (colIs j₀) L L′) (sumL-comm (H (colIs j₀)) L L′)))
  (ℕP.≤-trans (sumL-mono step L′) (ℕP.≤-trans (ℕP.≤-reflexive (sum-if τ (colIs j₀) L′)) (ℕP.≤-trans (ℕP.*-monoʳ-≤ τ (cL′ j₀)) (ℕP.≤-reflexive (ℕP.*-comm τ τ′)))))
  where
  step : ∀ y → sumL (λ x → H (colIs j₀) x y) L ≤ (if colIs j₀ y then τ else 0)
  step y = inner-bound (⌊ proj₂ y ≟ j₀ ⌋) (λ x → ⌊ proj₂ x ≟ proj₁ y ⌋) L (cL (proj₁ y))

Per-comp : ∀ {τ τ′ m k n} {L : List (Pos m k)} {L′ : List (Pos k n)} → Per τ L → Per τ′ L′ → Per (τ ℕ.* τ′) (comp L L′)
Per-comp {τ} {τ′} {L = L} {L′} (rL , cL) (rL′ , cL′) =
  (λ i → P.subst (cnt (rowIs i) (comp L L′) ≤_) (ℕP.*-comm τ′ τ) (row-bound {L = L} {L′ = L′} rL rL′ i)) ,
  (λ j → P.subst (cnt (colIs j) (comp L L′) ≤_) (ℕP.*-comm τ′ τ) (col-bound {L = L} {L′ = L′} cL cL′ j))

mult-Per : ∀ {m k n r r′ τ τ′} {M : Matrix m k} {M′ : Matrix k n} → SFτ r τ M → SFτ r′ τ′ M′ → SFτ (r′ ℕ.+ r) (τ ℕ.* τ′) (M · M′)
mult-Per {τ = τ} {τ′ = τ′} X Y = mult {B = Per τ} {B′ = Per τ′} {B″ = Per (τ ℕ.* τ′)} (λ {L} {L′} → Per-comp {L = L} {L′ = L′}) X Y
