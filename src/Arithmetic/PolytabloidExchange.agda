{-# OPTIONS --safe --without-K #-}
-- Two relations between polytabloids of a rectangular shape: transpositions in a column, and column exchange.
--
-- Shape a × k over the alphabet {1..a}. The columns are as long as the alphabet. For a tableau t and entries
-- x, y let (x y)t be t with the entries x and y exchanged.
--   * `polytabloid-product`: v_t(w) = Π_c ε(w_{t(c,1)}, …, w_{t(c,a)}).
--   * `column-swap`:         v_{(x y)t} = − v_t for two different entries x, y of one column.
--   * `column-exchange`:     Σ_q v_{(t(c,q) y)t} = v_t for a column c and an entry y in another column.
-- `column-exchange` is the Garnir relation for one full column and one box of another column. Because every column is as
-- long as the alphabet, it holds for the two columns in either order. It follows from `E-exchange`
-- (`Arithmetic.SignExchange`): only the factors of two columns change, and the product of the others is common to all terms.
-- For columns of different lengths the column c must be at least as long as the column of y; that case is not treated here.
-- References: W. Fulton, Young Tableaux, §7.4 and §8.1; G. D. James, LNM 682, §7 (Garnir relations).
module Arithmetic.PolytabloidExchange where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin; zero; suc; _↑ˡ_; _↑ʳ_)
open import Data.Fin.Properties using (_≟_; suc-injective; ↑ˡ-injective; ↑ʳ-injective)
open import Data.Fin.Permutation.Components using (transpose)
open import Data.Vec.Base using (Vec; []; _∷_; lookup; tabulate; take; drop)
open import Data.Vec.Properties using (tabulate-cong)
open import Data.Empty using (⊥-elim)
open import Data.Integer.Base as ZB using (ℤ; +_; -_; _*_)
import Data.Integer.Properties as Z
open import Data.Integer.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:=_; _:*_)
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂)
open import Algebra.Bundles using (CommutativeRing)

private module R = CommutativeRing Z.+-*-commutativeRing

open import Matrix.Determinant.Sign Z.+-*-commutativeRing using (ε)
open import Algebra.Properties.CommutativeMonoid.Sum R.+-commutativeMonoid using (sum; sum-cong-≋)
open import Algebra.Properties.Semiring.Sum R.semiring using (*-distribʳ-sum)
open import Tensor.WordBasis using (Word; Perm; act)
open import Tensor.WordActionCompose using (_∘ₚ_)
open import Tensor.SpechtColumns using (size; column-vector)
open import Arithmetic.SpechtVector using (rect; box; v)
open import Arithmetic.SpechtStandard using (box-col-injective)
open import Arithmetic.PolytabloidAction using (swapₚ)
open import Arithmetic.SignExchange

------------------------------------------------------------------------
-- Boxes and entries

box-row-injective : ∀ {a k} (c : Fin k) {r r′ : Fin a} → box c r ≡ box c r′ → r ≡ r′
box-row-injective {a} {suc k} zero e = ↑ˡ-injective (size (rect a k)) _ _ e
box-row-injective {a} {suc k} (suc c) e = box-row-injective {a} {k} c (↑ʳ-injective a _ _ e)

module _ {a k : ℕ} (t : Perm (size (rect a k))) where

  -- The entry in column c and row r.
  entry : Fin k → Fin a → Fin (size (rect a k))
  entry c r = Perm.π t (box c r)

  private
    entry-injective : ∀ {c c′ r r′} → entry c r ≡ entry c′ r′ → box {a} {k} c r ≡ box c′ r′
    entry-injective e = trans (sym (Perm.π⁻¹π t _)) (trans (cong (Perm.π⁻¹ t) e) (Perm.π⁻¹π t _))

  entry-column : ∀ {c c′ r r′} → entry c r ≡ entry c′ r′ → c ≡ c′
  entry-column e = box-col-injective (entry-injective e)

  entry-row : ∀ {c r r′} → entry c r ≡ entry c r′ → r ≡ r′
  entry-row {c} e = box-row-injective {a} {k} c (entry-injective e)

------------------------------------------------------------------------
-- Finite products

prod : ∀ {k} → (Fin k → ℤ) → ℤ
prod {zero} F = + 1
prod {suc k} F = F zero * prod (λ c → F (suc c))

prod-cong : ∀ {k} {F G : Fin k → ℤ} → (∀ c → F c ≡ G c) → prod F ≡ prod G
prod-cong {zero} e = refl
prod-cong {suc k} e = cong₂ _*_ (e zero) (prod-cong (λ c → e (suc c)))

-- F with the factor c taken out.
prod-factor : ∀ {k} (F : Fin k → ℤ) c → prod F ≡ F c * prod (F [ c ≔ + 1 ])
prod-factor F zero = cong (F zero *_) (sym (Z.*-identityˡ _))
prod-factor {suc k} F (suc c) = trans (cong (F zero *_) (prod-factor (λ i → F (suc i)) c))
  (trans (solve 3 (λ x y z → x :* (y :* z) := y :* (x :* z)) refl (F zero) (F (suc c)) (prod ((λ i → F (suc i)) [ c ≔ + 1 ])))
    (cong (λ p → F (suc c) * (F zero * p)) (prod-cong shift)))
  where
  shift : ∀ i → ((λ i → F (suc i)) [ c ≔ + 1 ]) i ≡ (F [ suc c ≔ + 1 ]) (suc i)
  shift i = go (i ≟ c)
    where
    go : Dec (i ≡ c) → ((λ i → F (suc i)) [ c ≔ + 1 ]) i ≡ (F [ suc c ≔ + 1 ]) (suc i)
    go (yes refl) = trans (≔-at (λ i → F (suc i)) c (+ 1)) (sym (≔-at F (suc c) (+ 1)))
    go (no ne) = trans (≔-off (λ i → F (suc i)) c (+ 1) ne) (sym (≔-off F (suc c) (+ 1) (λ e → ne (suc-injective e))))

-- The product of the factors outside c and c′.
others : ∀ {k} → (Fin k → ℤ) → Fin k → Fin k → ℤ
others F c c′ = prod ((F [ c ≔ + 1 ]) [ c′ ≔ + 1 ])

private
  ≔-cong : ∀ {k} {F G : Fin k → ℤ} c x → (∀ i → i ≢ c → F i ≡ G i) → ∀ i → (F [ c ≔ x ]) i ≡ (G [ c ≔ x ]) i
  ≔-cong {F = F} {G} c x e i = go (i ≟ c)
    where
    go : Dec (i ≡ c) → (F [ c ≔ x ]) i ≡ (G [ c ≔ x ]) i
    go (yes refl) = trans (≔-at F c x) (sym (≔-at G c x))
    go (no ne) = trans (≔-off F c x ne) (trans (e i ne) (sym (≔-off G c x ne)))

prod-factor₂ : ∀ {k} (F : Fin k → ℤ) {c c′} → c ≢ c′ → prod F ≡ (F c * F c′) * others F c c′
prod-factor₂ F {c} {c′} ne = trans (prod-factor F c)
  (trans (cong (F c *_) (trans (prod-factor (F [ c ≔ + 1 ]) c′)
      (cong (_* others F c c′) (≔-off F c (+ 1) (λ e → ne (sym e))))))
    (sym (Z.*-assoc (F c) (F c′) (others F c c′))))

others-cong : ∀ {k} {F G : Fin k → ℤ} c c′ → (∀ i → i ≢ c → i ≢ c′ → F i ≡ G i) → others F c c′ ≡ others G c c′
others-cong {F = F} {G} c c′ e = prod-cong (≔-cong c′ (+ 1) step)
  where
  step : ∀ i → i ≢ c′ → (F [ c ≔ + 1 ]) i ≡ (G [ c ≔ + 1 ]) i
  step i ne′ = ≔-cong′ (i ≟ c)
    where
    ≔-cong′ : Dec (i ≡ c) → (F [ c ≔ + 1 ]) i ≡ (G [ c ≔ + 1 ]) i
    ≔-cong′ (yes refl) = trans (≔-at F c (+ 1)) (sym (≔-at G c (+ 1)))
    ≔-cong′ (no ne) = trans (≔-off F c (+ 1) ne) (trans (e i ne ne′) (sym (≔-off G c (+ 1) ne)))

------------------------------------------------------------------------
-- The polytabloid as a product over the columns

private
  take-tabulate : ∀ {X : Set} m {n} (f : Fin (m ℕ.+ n) → X) → take m (tabulate f) ≡ tabulate (λ i → f (i ↑ˡ n))
  take-tabulate zero f = refl
  take-tabulate (suc m) f = cong (f zero ∷_) (take-tabulate m (λ i → f (suc i)))

  drop-tabulate : ∀ {X : Set} m {n} (f : Fin (m ℕ.+ n) → X) → drop m (tabulate f) ≡ tabulate (λ i → f (m ↑ʳ i))
  drop-tabulate zero f = refl
  drop-tabulate (suc m) f = drop-tabulate m (λ i → f (suc i))

  columns-product : ∀ a k (f : Fin (size (rect a k)) → Fin a) →
    column-vector a (rect a k) (tabulate f) ≡ prod (λ c → E (λ r → f (box {a} {k} c r)))
  columns-product a zero f = refl
  columns-product a (suc k) f = cong₂ _*_ (cong ε (take-tabulate a f))
    (trans (cong (column-vector a (rect a k)) (drop-tabulate a f)) (columns-product a k (λ i → f (a ↑ʳ i))))

module _ (a k : ℕ) (t : Perm (size (rect a k))) (w : Word a (size (rect a k))) where

  -- The letters of w at the entries of column c.
  column : Fin k → Fin a → Fin a
  column c r = lookup w (entry {a} {k} t c r)

  polytabloid-product : v a k t w ≡ prod (λ c → E (column c))
  polytabloid-product = columns-product a k (λ b → lookup w (Perm.π t b))

module _ (a k : ℕ) (t : Perm (size (rect a k))) (w : Word a (size (rect a k))) where

  private
    col : Fin k → Fin a → Fin a
    col = column a k t w

    ent : Fin k → Fin a → Fin (size (rect a k))
    ent = entry {a} {k} t

    -- the columns of (x y)t
    col′ : (x y : Fin (size (rect a k))) → Fin k → Fin a → Fin a
    col′ x y c r = lookup w (transpose x y (ent c r))

    outside : ∀ {c q c′ q′} i → i ≢ c → i ≢ c′ → ∀ r → col′ (ent c q) (ent c′ q′) i r ≡ col i r
    outside {c} {q} {c′} {q′} i ne ne′ r = cong (lookup w)
      (transpose-other (ent c q) (ent c′ q′) (λ e → ne (entry-column {a} {k} t e)) (λ e → ne′ (entry-column {a} {k} t e)))

  -- Exchanging two entries of one column changes the sign.
  column-swap : ∀ c {q q′} → q ≢ q′ → v a k (t ∘ₚ swapₚ (ent c q) (ent c q′)) w ≡ - v a k t w
  column-swap c {q} {q′} ne = trans (polytabloid-product a k (t ∘ₚ swapₚ (ent c q) (ent c q′)) w)
    (trans (prod-factor F′ c)
      (trans (cong₂ _*_ at (prod-cong (≔-cong c (+ 1) off)))
        (trans (sym (Z.neg-distribˡ-* (F c) (prod (F [ c ≔ + 1 ]))))
          (cong -_ (trans (sym (prod-factor F c)) (sym (polytabloid-product a k t w)))))))
    where
    F F′ : Fin k → ℤ
    F i = E (col i)
    F′ i = E (col′ (ent c q) (ent c q′) i)
    at : F′ c ≡ - F c
    at = E-exchanged (col c) (col′ (ent c q) (ent c q′) c) q q′ ne
      (cong (lookup w) (transpose-left (ent c q) (ent c q′)))
      (cong (lookup w) (transpose-right (ent c q) (ent c q′)))
      (λ r p p′ → cong (lookup w) (transpose-other (ent c q) (ent c q′)
        (λ e → p (entry-row {a} {k} t {c} e)) (λ e → p′ (entry-row {a} {k} t {c} e))))
    off : ∀ i → i ≢ c → F′ i ≡ F i
    off i i≢c = E-cong (outside i i≢c i≢c)

  -- Exchanging one entry of another column with every entry of column c in turn, and adding, gives v_t back.
  column-exchange : ∀ {c c′} → c ≢ c′ → ∀ q′ →
    sum (λ q → v a k (t ∘ₚ swapₚ (ent c q) (ent c′ q′)) w) ≡ v a k t w
  column-exchange {c} {c′} ne q′ = trans (sum-cong-≋ {a} term)
    (trans (sym (*-distribʳ-sum rest (λ q → E (A [ q ≔ B q′ ]) * E (B [ q′ ≔ A q ]))))
      (trans (cong (_* rest) (sym (E-exchange A B q′)))
        (trans (sym (prod-factor₂ F ne)) (sym (polytabloid-product a k t w)))))
    where
    F : Fin k → ℤ
    F i = E (col i)
    A = col c
    B = col c′
    rest : ℤ
    rest = others F c c′
    replaced : ∀ (f g : Fin a → Fin a) i x → g i ≡ x → (∀ r → r ≢ i → g r ≡ f r) → ∀ r → g r ≡ (f [ i ≔ x ]) r
    replaced f g i x at off r = go (r ≟ i)
      where
      go : Dec (r ≡ i) → g r ≡ (f [ i ≔ x ]) r
      go (yes refl) = trans at (sym (≔-at f i x))
      go (no r≢i) = trans (off r r≢i) (sym (≔-off f i x r≢i))
    term : ∀ q → v a k (t ∘ₚ swapₚ (ent c q) (ent c′ q′)) w ≡ (E (A [ q ≔ B q′ ]) * E (B [ q′ ≔ A q ])) * rest
    term q = trans (polytabloid-product a k (t ∘ₚ swapₚ x y) w)
      (trans (prod-factor₂ F′ ne) (cong₂ _*_ (cong₂ _*_ (E-cong inA) (E-cong inB)) (others-cong c c′ (λ i p p′ → E-cong (outside i p p′)))))
      where
      x = ent c q
      y = ent c′ q′
      F′ : Fin k → ℤ
      F′ i = E (col′ x y i)
      inA : ∀ r → col′ x y c r ≡ (A [ q ≔ B q′ ]) r
      inA = replaced A (col′ x y c) q (B q′) (cong (lookup w) (transpose-left x y))
        (λ r r≢q → cong (lookup w) (transpose-other x y (λ e → r≢q (entry-row {a} {k} t {c} e))
          (λ e → ne (entry-column {a} {k} t e))))
      inB : ∀ r → col′ x y c′ r ≡ (B [ q′ ≔ A q ]) r
      inB = replaced B (col′ x y c′) q′ (A q) (cong (lookup w) (transpose-right x y))
        (λ r r≢q′ → cong (lookup w) (transpose-other x y (λ e → ne (sym (entry-column {a} {k} t e)))
          (λ e → r≢q′ (entry-row {a} {k} t {c′} e))))
