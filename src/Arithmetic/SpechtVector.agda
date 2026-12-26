{-# OPTIONS --safe --without-K #-}
-- Words and polytabloids of a rectangular tableau.
--
-- Setting. A rectangular tableau has `a` rows and `k` columns, d = k·a boxes. The boxes are numbered
-- column by column: `box c r` is the box in column c, row r. A tableau is a bijection t from boxes to the
-- entries 1..d (`Tensor.WordBasis.Perm`; `t.π b` is the entry in box b).
--
--  * The word of t is ρ_t : entries → rows, ρ_t(e) = row of the box holding e (`rho`). It indexes the
--    basis tensor w_t = e_{ρ_t} of V^{⊗d}, V = ℤ^a.
--  * The column group C_t consists of the permutations of entries that preserve every column of t.
--  * The polytabloid is v_t = Σ_{σ ∈ C_t} sgn(σ) w_{σ·t}. Its coefficient at a word w is the product
--    over the columns of the sign ε of the letters of w placed in that column,
--        v_t(w) = ∏_c ε(w_{t(c,0)}, …, w_{t(c,a−1)}),
--    where ε vanishes on words with a repeated letter (`Matrix.Determinant.Sign`). This is
--    `Tensor.SpechtColumns.tableau-vector`; this module reuses it unchanged and does not prove the
--    equality of the two descriptions of v_t. The results below are stated for the ε-form.
--
-- Results.
--   * `rho-act`:       reading ρ_t through t gives the row word of the diagram: ρ_t(t b) = row of b.
--   * `v-pivot`:       v_t(ρ_t) = +1 (the coefficient of w_t is one).
--   * `v-columns`:     v_t(w) ≠ 0 ⇒ the letters of w in every column of t are distinct.
--   * `ColumnIncreasing t`: entries increase down each column (half of "t is standard").
-- Source: Chen–Yuan, arXiv:2611.28474v2 (theorem numbers not checked here); James, The Representation
-- Theory of the Symmetric Groups, LNM 682, §§3–8 for polytabloids.
module Arithmetic.SpechtVector where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_)
open import Data.List.Base using (List; replicate)
open import Data.Fin.Base as Fin using (Fin; zero; suc; _↑ˡ_; _↑ʳ_; splitAt; join; toℕ; _<_)
open import Data.Fin.Properties using (join-splitAt)
open import Data.Vec.Base using (Vec; []; _∷_; _++_; lookup; take; drop; allFin)
open import Data.Vec.Properties using (lookup-++ˡ; lookup-++ʳ; lookup-allFin)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Integer.Base as ZB using (ℤ; +_)
import Data.Integer.Properties as Z
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)

open import Matrix.Determinant.Sign Z.+-*-commutativeRing using (ε; Pr; sgn; sgn-self; ε-identity)
open import Tensor.WordBasis using (Word; Perm; act)
open import Tensor.WordPermutation using (inv; act-inv)
open import Tensor.SpechtColumns using (Shape; size; column-vector; tableau-vector; column-vector-++)

------------------------------------------------------------------------
-- Words with distinct letters

-- A nonzero sign has no repeated letter.
Pr-no-repeat : ∀ {m d} (x : Fin m) (v : Vec (Fin m) d) → ¬ Pr x v ≡ + 0 → ∀ j → lookup v j ≡ x → ⊥
Pr-no-repeat x (b ∷ v) ne zero e = ne (trans (cong (λ y → sgn x y ZB.* Pr x v) e)
  (trans (cong (ZB._* Pr x v) (sgn-self x)) refl))
Pr-no-repeat x (b ∷ v) ne (suc j) e = Pr-no-repeat x v (λ z → ne (trans (cong (sgn x b ZB.*_) z) (Z.*-zeroʳ (sgn x b)))) j e

ε-injective : ∀ {m d} (u : Vec (Fin m) d) → ¬ ε u ≡ + 0 → ∀ i j → lookup u i ≡ lookup u j → i ≡ j
ε-injective (a ∷ v) ne zero zero e = refl
ε-injective (a ∷ v) ne zero (suc j) e =
  ⊥-elim (Pr-no-repeat a v (λ z → ne (trans (cong (ZB._* ε v) z) refl)) j (sym e))
ε-injective (a ∷ v) ne (suc i) zero e =
  ⊥-elim (Pr-no-repeat a v (λ z → ne (trans (cong (ZB._* ε v) z) refl)) i e)
ε-injective (a ∷ v) ne (suc i) (suc j) e =
  cong suc (ε-injective v (λ z → ne (trans (cong (Pr a v ZB.*_) z) (Z.*-zeroʳ (Pr a v)))) i j e)

-- A product of integers is nonzero only if both factors are.
*-nonzero : ∀ {x y : ℤ} → ¬ x ZB.* y ≡ + 0 → ¬ x ≡ + 0 × ¬ y ≡ + 0
*-nonzero {x} {y} ne = (λ z → ne (trans (cong (ZB._* y) z) refl)) , (λ z → ne (trans (cong (x ZB.*_) z) (Z.*-zeroʳ x)))

------------------------------------------------------------------------
-- The rectangle: k columns of height a, boxes numbered column by column

rect : ℕ → ℕ → Shape
rect a k = replicate k a

-- The row word of the diagram: row r in every box (c, r).
rowword : ∀ a k → Word a (size (rect a k))
rowword a zero = []
rowword a (suc k) = allFin a ++ rowword a k

-- The box in column c and row r.
box : ∀ {a k} → Fin k → Fin a → Fin (size (rect a k))
box {a} {suc k} zero r = r ↑ˡ size (rect a k)
box {a} {suc k} (suc c) r = a ↑ʳ box c r

lookup-rowword : ∀ {a k} (c : Fin k) (r : Fin a) → lookup (rowword a k) (box c r) ≡ r
lookup-rowword {a} {suc k} zero r = trans (lookup-++ˡ (allFin a) (rowword a k) r) (lookup-allFin r)
lookup-rowword {a} {suc k} (suc c) r = trans (lookup-++ʳ (allFin a) (rowword a k) (box c r)) (lookup-rowword c r)

-- Every box has a column and a row.
box-surjective : ∀ {a} k (b : Fin (size (rect a k))) → Σ (Fin k) (λ c → Σ (Fin a) (λ r → box c r ≡ b))
box-surjective {a} (suc k) b = go (splitAt a b) (join-splitAt a (size (rect a k)) b)
  where
  go : ∀ s → join a (size (rect a k)) s ≡ b → Σ (Fin (suc k)) (λ c → Σ (Fin a) (λ r → box c r ≡ b))
  go (inj₁ r) e = zero , r , e
  go (inj₂ b′) e with box-surjective k b′
  ... | c , r , refl = suc c , r , e

------------------------------------------------------------------------
-- Tableaux, their words and polytabloids

-- ρ_t(e) = row of the box holding the entry e.
rho : ∀ a k → Perm (size (rect a k)) → Word a (size (rect a k))
rho a k t = act (inv t) (rowword a k)

rho-act : ∀ a k (t : Perm (size (rect a k))) → act t (rho a k t) ≡ rowword a k
rho-act a k t = act-inv (inv t) (rowword a k)

-- The polytabloid coefficient function v_t(w).
v : ∀ a k → Perm (size (rect a k)) → Word a (size (rect a k)) → ℤ
v a k = tableau-vector a (rect a k)

column-vector-rowword : ∀ a k → column-vector a (rect a k) (rowword a k) ≡ + 1
column-vector-rowword a zero = refl
column-vector-rowword a (suc k) =
  trans (column-vector-++ a a (rect a k) (allFin a) (rowword a k))
        (trans (cong₂′ (ε-identity a) (column-vector-rowword a k)) refl)
  where
  cong₂′ : ∀ {x x′ y y′ : ℤ} → x ≡ x′ → y ≡ y′ → x ZB.* y ≡ x′ ZB.* y′
  cong₂′ refl refl = refl

-- The coefficient of w_t in v_t is one.
v-pivot : ∀ a k (t : Perm (size (rect a k))) → v a k t (rho a k t) ≡ + 1
v-pivot a k t = trans (cong (column-vector a (rect a k)) (rho-act a k t)) (column-vector-rowword a k)

-- Entries increase down every column.
ColumnIncreasing : ∀ a k → Perm (size (rect a k)) → Set
ColumnIncreasing a k t = ∀ (c : Fin k) (r r′ : Fin a) → r < r′ → Perm.π t (box c r) < Perm.π t (box c r′)

-- Letters in a column of the box-indexed word x are distinct.
ColumnsDistinct : ∀ a k → Word a (size (rect a k)) → Set
ColumnsDistinct a k x = ∀ (c : Fin k) (r r′ : Fin a) → lookup x (box c r) ≡ lookup x (box c r′) → r ≡ r′

private
  lookup-take : ∀ {A : Set} m {n} (x : Vec A (m + n)) (i : Fin m) → lookup (take m x) i ≡ lookup x (i ↑ˡ n)
  lookup-take zero x ()
  lookup-take (suc m) (y ∷ x) zero = refl
  lookup-take (suc m) (y ∷ x) (suc i) = lookup-take m x i

  lookup-drop : ∀ {A : Set} m {n} (x : Vec A (m + n)) (i : Fin n) → lookup (drop m x) i ≡ lookup x (m ↑ʳ i)
  lookup-drop zero x i = refl
  lookup-drop (suc m) (y ∷ x) i = lookup-drop m x i

-- v_t(w) ≠ 0 forces distinct letters in every column of (the box-indexed word) w.
column-vector-distinct : ∀ a k (x : Word a (size (rect a k))) → ¬ column-vector a (rect a k) x ≡ + 0 → ColumnsDistinct a k x
column-vector-distinct a (suc k) x ne zero r r′ e =
  ε-injective (take a x) (proj₁ (*-nonzero {ε (take a x)} {column-vector a (rect a k) (drop a x)} ne)) r r′
    (trans (lookup-take a x r) (trans e (sym (lookup-take a x r′))))
column-vector-distinct a (suc k) x ne (suc c) r r′ e =
  column-vector-distinct a k (drop a x) (proj₂ (*-nonzero {ε (take a x)} {column-vector a (rect a k) (drop a x)} ne)) c r r′
    (trans (lookup-drop a x (box {a} {k} c r)) (trans e (sym (lookup-drop a x (box {a} {k} c r′)))))

-- v_t(w) ≠ 0 ⇒ the letters of w on the entries of each column of t are distinct.
v-columns : ∀ a k (t : Perm (size (rect a k))) (w : Word a (size (rect a k))) → ¬ v a k t w ≡ + 0 →
  ∀ c (r r′ : Fin a) → lookup w (Perm.π t (box c r)) ≡ lookup w (Perm.π t (box c r′)) → r ≡ r′
v-columns a k t w ne c r r′ e =
  column-vector-distinct a k (act t w) ne c r r′
    (trans (lookup∘tab c r) (trans e (sym (lookup∘tab c r′))))
  where
  open import Data.Vec.Properties using (lookup∘tabulate)
  lookup∘tab : ∀ c r → lookup (act t w) (box c r) ≡ lookup w (Perm.π t (box c r))
  lookup∘tab c r = lookup∘tabulate (λ i → lookup w (Perm.π t i)) (box c r)
