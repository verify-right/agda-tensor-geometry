{-# OPTIONS --safe --without-K #-}
-- X_m v_t is content(m) · v_t plus terms at words that come after ρ_t in lexicographic order.
--
-- Shape a × k, t a standard tableau, m an entry of t in column c′ and row r′ (counted from 0). ρ_t is the word of t:
-- its letter at the position e is the row of the entry e. The content of the box is c′ − r′.
--
-- Theorem (`jm-leading`). (X_m ▷ v_t)(w) = (c′ − r′) · v_t(w) for every word w that is not after ρ_t.
-- Equivalently (`jm-remainder`), if the two sides differ at w, then w is after ρ_t.
--
-- Proof. X_m ▷ v_t = Σ_{e<m} v_{(e m)t}; group the entries e by columns c of t.
--   * c = c′. The entries e < m are those in the rows r < r′; each gives −v_t (`column-swap`). Sum: −r′ v_t.
--   * c < c′. The sum over all e in column c is v_t (`column-exchange`), and the terms with e > m vanish at w
--             (`swap-leading`). Sum: v_t(w). There are c′ such columns.
--   * c > c′. The terms with e < m vanish at w (`swap-leading`). Sum: 0.
-- `swap-leading`: if x < y are entries of a standard tableau and y lies in a column to the left of x, then
-- v_{(x y)t}(w) ≠ 0 only for w after ρ_t.
--
-- This is the triangularity of the Jucys–Murphy elements on the standard basis, for rectangular shapes.
-- Example: a = 2, k = 1, d = 2. X_1 v_t = v_{(0 1)t} = − v_t, and the entry 1 has content 0 − 1.
-- `examples/python/jucys_murphy_polytabloids.py` checks the statement for the shapes 2×1 to 4×2.
-- References: G. E. Murphy, A new construction of Young's seminormal representation of the symmetric groups,
-- J. Algebra 69 (1981) 287–297; A. Mathas, Iwahori–Hecke Algebras and Schur Algebras of the Symmetric Group, AMS 1999,
-- Chapter 3 (for the Murphy basis). The proof here is by the exchange relation and is specific to rectangles.
module Arithmetic.JucysMurphyLeading where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; z≤n; s≤s)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin; zero; suc; toℕ; _<_; _≤_)
open import Data.Fin.Properties using (_≟_; <-cmp; <-irrefl; <-trans; toℕ<n; toℕ-injective)
open import Data.Fin.Permutation.Components using (transpose)
open import Data.Vec.Base using (_∷_; lookup)
open import Data.Vec.Properties using (lookup∘tabulate; ≡-dec)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Integer.Base as ZB using (ℤ; +_; -_; _+_; _-_; _*_)
import Data.Integer.Properties as Z
open import Data.Integer.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:=_; _:*_; _:+_; :-_)
open import Relation.Nullary using (¬_; Dec; yes; no)
open import Relation.Binary.Definitions using (Tri; tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
open import Algebra.Bundles using (CommutativeRing)

private module R = CommutativeRing Z.+-*-commutativeRing

open import Algebra.Properties.CommutativeMonoid.Sum R.+-commutativeMonoid using (sum; sum-cong-≋; sum-permute; ∑-distrib-+)
open import Algebra.Properties.Semiring.Sum R.semiring using (*-distribʳ-sum)
open import Algebra.FinSumSupport R.+-monoid using (sum-zeros; sum-single)
open import Matrix.DeterminantDivisibility using (sum-split)
open import Tensor.WordBasis using (Word; Perm; act)
open import Tensor.WordActionCompose using (_∘ₚ_)
open import Tensor.WordCovariance using (perm↔)
open import Tensor.SpechtColumns using (size)
open import Arithmetic.RangeSumReindex using (S)
open import Arithmetic.JucysMurphyRecursion using (tr)
open import Arithmetic.JucysMurphyGroupAlgebra using (jmE)
open import Arithmetic.JucysMurphyCentral using (eval-jmE)
open import Arithmetic.PermWordAction using (_▷_; wd; wd-cong; wd-ext)
open import Arithmetic.SpechtVector using (rect; rowword; box; lookup-rowword; box-surjective; rho; v; v-columns)
open import Arithmetic.SpechtStandard using (StdTab; tab; col-inc; row-inc)
open import Arithmetic.SpechtLeading using (_<ˡ_; here; there; lex-first; lex-le; rank; <ˡ⇒rank<)
open import Arithmetic.SpechtStandardSort using (lex-cmp)
open import Arithmetic.PolytabloidAction using (swapₚ; ext-swap; act-polytabloid)
open import Arithmetic.PolytabloidExchange using (entry; entry-column; column-swap; column-exchange)
open import Arithmetic.SignExchange using (transpose-left; transpose-right; transpose-other)

------------------------------------------------------------------------
-- Sums over an initial segment

-- 1 if j < m, else 0
below : ℕ → ℕ → ℤ
below _ zero = + 0
below zero (suc m) = + 1
below (suc j) (suc m) = below j m

below-< : ∀ {j m} → j ℕ.< m → below j m ≡ + 1
below-< {zero} (s≤s _) = refl
below-< {suc j} (s≤s l) = below-< l

below-≥ : ∀ {j m} → m ℕ.≤ j → below j m ≡ + 0
below-≥ z≤n = refl
below-≥ (s≤s l) = below-≥ l

private
  S-shift : ∀ n f → S (suc n) f ≡ f 0 + S n (λ i → f (suc i))
  S-shift zero f = refl
  S-shift (suc n) f = trans (cong (_+_ (f (suc n))) (S-shift n f))
    (solve 3 (λ x y z → x :+ (y :+ z) := y :+ (x :+ z)) refl (f (suc n)) (f 0) (S n (λ i → f (suc i))))

S-below : ∀ {d} m f → m ℕ.≤ d → S m f ≡ sum {d} (λ e → below (toℕ e) m * f (toℕ e))
S-below {d} zero f _ = sym (sum-zeros {d} (λ e → + 0 * f (toℕ e)) (λ e → Z.*-zeroˡ (f (toℕ e))))
S-below {suc d} (suc m) f (s≤s l) = trans (S-shift m f)
  (cong₂ _+_ (sym (Z.*-identityˡ (f 0))) (S-below {d} m (λ i → f (suc i)) l))

-- Σ_{j<m} x = m x
sum-below : ∀ {d} m x → m ℕ.≤ d → sum {d} (λ e → below (toℕ e) m * x) ≡ + m * x
sum-below {d} m x l = trans (sym (S-below {d} m (λ _ → x) l)) (const m)
  where
  const : ∀ m → S m (λ _ → x) ≡ + m * x
  const zero = sym (Z.*-zeroˡ x)
  const (suc m) = trans (cong (_+_ x) (const m)) (sym (Z.suc-* (+ m) x))

------------------------------------------------------------------------
-- X_m ▷ v_t as a sum over the boxes

private
  sum-boxes : ∀ a k (f : Fin (size (rect a k)) → ℤ) → sum f ≡ sum {k} (λ c → sum {a} (λ r → f (box c r)))
  sum-boxes a zero f = refl
  sum-boxes a (suc k) f = trans (sum-split a (size (rect a k)) f)
    (cong (_+_ (sum {a} (λ r → f (box {a} {suc k} zero r)))) (sum-boxes a k _))

-- (X_μ ▷ T)(w) = Σ_{e<μ} T(w with the letters at e and μ exchanged), for every tensor T.
jm-sum : ∀ a d (μ : Fin d) (T : Word a d → ℤ) w →
  _▷_ a d (jmE (toℕ μ)) T w ≡ sum {d} (λ e → below (toℕ e) (toℕ μ) * T (act (swapₚ e μ) w))
jm-sum a d μ T w = trans (eval-jmE (λ g → T (wd a d g w)) (toℕ μ))
  (trans (S-below {d} (toℕ μ) (λ i → T (wd a d (tr i (toℕ μ)) w)) (NP.<⇒≤ (toℕ<n μ)))
    (sum-cong-≋ {d} (λ e → cong (λ z → below (toℕ e) (toℕ μ) * T z)
      (trans (wd-cong a d (ext-swap e μ) w) (wd-ext a d (swapₚ e μ) w)))))

module _ (a k : ℕ) (t : Perm (size (rect a k))) (μ : Fin (size (rect a k))) (w : Word a (size (rect a k))) where
  private
    d = size (rect a k)

  -- The value at w of the polytabloid of t with the entries e and μ exchanged.
  exchanged : Fin d → ℤ
  exchanged e = v a k (t ∘ₚ swapₚ e μ) w

  jm-boxes : _▷_ a d (jmE (toℕ μ)) (v a k t) w ≡
    sum {k} (λ c → sum {a} (λ r → below (toℕ (entry {a} {k} t c r)) (toℕ μ) * exchanged (entry {a} {k} t c r)))
  jm-boxes = trans (jm-sum a d μ (v a k t) w)
    (trans (sum-cong-≋ {d} (λ e → cong (below (toℕ e) (toℕ μ) *_) (act-polytabloid a k (swapₚ e μ) t w)))
      (trans (sum-permute {d} {d} summand (perm↔ t))
        (sum-boxes a k (λ b → summand (Perm.π t b)))))
    where
    summand : Fin d → ℤ
    summand e = below (toℕ e) (toℕ μ) * exchanged e

------------------------------------------------------------------------
-- The leading word after an exchange

private
  -- The first difference of u <ˡ v.
  lex-split : ∀ {a n} {p q : Word a n} → p <ˡ q →
    Σ (Fin n) (λ i → (∀ j → j < i → lookup p j ≡ lookup q j) × lookup p i < lookup q i)
  lex-split (here l) = zero , (λ _ ()) , l
  lex-split (there {x = z} {u = p} {v = q} l) = suc i , agree , proj₂ (proj₂ (lex-split l))
    where
    i = proj₁ (lex-split l)
    agree : ∀ j → j < suc i → lookup (z ∷ p) j ≡ lookup (z ∷ q) j
    agree zero _ = refl
    agree (suc j) (s≤s j<i) = proj₁ (proj₂ (lex-split l)) j j<i

module _ {a k : ℕ} (u : StdTab a k) where
  private
    d = size (rect a k)
    t = tab u
    ρ = rho a k t
    ent : Fin k → Fin a → Fin d
    ent = entry {a} {k} t

  rho-entry : ∀ c r → lookup ρ (ent c r) ≡ r
  rho-entry c r = trans (lookup∘tabulate (λ i → lookup (rowword a k) (Perm.π⁻¹ t i)) (ent c r))
    (trans (cong (lookup (rowword a k)) (Perm.π⁻¹π t (box c r))) (lookup-rowword c r))

  private
    col-≤ : ∀ c {r r′} → r ≤ r′ → ent c r ≤ ent c r′
    col-≤ c {r} {r′} le = go (<-cmp r r′)
      where
      go : Tri (r < r′) (r ≡ r′) (r′ < r) → ent c r ≤ ent c r′
      go (tri< lt _ _) = NP.<⇒≤ (col-inc u c r r′ lt)
      go (tri≈ _ e _) = NP.≤-reflexive (cong (λ s → toℕ (ent c s)) e)
      go (tri> _ _ gt) = ⊥-elim (NP.<⇒≱ gt le)

  -- w′ is w with the letters at x = t(c₁,r₁) and y = t(c₂,r₂) exchanged; only the letter at y is needed.
  leading-exchange : ∀ {c₁ r₁ c₂ r₂} → c₂ < c₁ → ent c₁ r₁ < ent c₂ r₂ → ∀ (w w′ : Word a d) →
    lookup w′ (ent c₂ r₂) ≡ lookup w (ent c₁ r₁) →
    (∀ i → i ≢ ent c₁ r₁ → i ≢ ent c₂ r₂ → lookup w′ i ≡ lookup w i) →
    ¬ v a k t w′ ≡ + 0 → ρ <ˡ w
  leading-exchange {c₁} {r₁} {c₂} {r₂} c₂<c₁ x<y w w′ at off nz = compare (≡-dec _≟_ ρ w′)
    where
    x y : Fin d
    x = ent c₁ r₁
    y = ent c₂ r₂

    unchanged : ∀ i → i < x → lookup w′ i ≡ lookup w i
    unchanged i i<x = off i (λ e → <-irrefl e i<x) (λ e → <-irrefl e (<-trans i<x x<y))

    -- the rows 0..r₁ of the column c₂ hold entries < x
    early : ∀ {s} → s ≤ r₁ → ent c₂ s < x
    early {s} le = NP.≤-<-trans (col-≤ c₂ le) (row-inc u r₁ c₂ c₁ c₂<c₁)

    agree-to-x : (∀ i → i < x → lookup ρ i ≡ lookup w′ i) → ρ <ˡ w
    agree-to-x agree = lex-first ρ w x (λ i l → trans (agree i l) (unchanged i l))
      (subst (_< lookup w x) (sym (rho-entry c₁ r₁)) (larger (<-cmp r₁ (lookup w x))))
      where
      not-early : lookup w x ≤ r₁ → ⊥
      not-early le = <-irrefl (cong (ent c₂) same-row) (<-trans (early le) x<y)
        where
        s = lookup w x
        same-row : s ≡ r₂
        same-row = v-columns a k t w′ nz c₂ s r₂
          (trans (sym (agree (ent c₂ s) (early le))) (trans (rho-entry c₂ s) (sym at)))
      larger : Tri (r₁ < lookup w x) (r₁ ≡ lookup w x) (lookup w x < r₁) → r₁ < lookup w x
      larger (tri< l _ _) = l
      larger (tri≈ _ e _) = ⊥-elim (not-early (NP.≤-reflexive (cong toℕ (sym e))))
      larger (tri> _ _ g) = ⊥-elim (not-early (NP.<⇒≤ g))

    differ : ∀ {p} → (∀ q → q < p → lookup ρ q ≡ lookup w′ q) → lookup ρ p < lookup w′ p → Dec (p < x) → ρ <ˡ w
    differ {p} agree lt (yes p<x) = lex-first ρ w p
      (λ q l → trans (agree q l) (unchanged q (<-trans l p<x))) (subst (lookup ρ p <_) (unchanged p p<x) lt)
    differ {p} agree lt (no p≮x) = agree-to-x (λ i l → agree i (NP.<-≤-trans l (NP.≮⇒≥ p≮x)))

    compare : Dec (ρ ≡ w′) → ρ <ˡ w
    compare (yes e) = agree-to-x (λ i _ → cong (λ z → lookup z i) e)
    compare (no ne) = from (lex-le a k t (col-inc u) w′ nz)
      where
      from : ρ ≡ w′ ⊎ ρ <ˡ w′ → ρ <ˡ w
      from (inj₁ e) = ⊥-elim (ne e)
      from (inj₂ l) = differ (proj₁ (proj₂ (lex-split l))) (proj₂ (proj₂ (lex-split l))) (_ NP.<? _)

  -- v_{(x y)t}(w) = 0 at words w not after ρ_t, for x < y with y in a column to the left of x. Both orders of the pair.
  swap-leading : ∀ {c₁ r₁ c₂ r₂} → c₂ < c₁ → ent c₁ r₁ < ent c₂ r₂ → ∀ w → ¬ ρ <ˡ w →
    v a k (t ∘ₚ swapₚ (ent c₁ r₁) (ent c₂ r₂)) w ≡ + 0 × v a k (t ∘ₚ swapₚ (ent c₂ r₂) (ent c₁ r₁)) w ≡ + 0
  swap-leading {c₁} {r₁} {c₂} {r₂} c₂<c₁ x<y w nl =
    vanish x y (transpose-right x y) (λ i p q → transpose-other x y p q) ,
    vanish y x (transpose-left y x) (λ i p q → transpose-other y x q p)
    where
    x y : Fin d
    x = ent c₁ r₁
    y = ent c₂ r₂
    vanish : ∀ p q → transpose p q y ≡ x → (∀ i → i ≢ x → i ≢ y → transpose p q i ≡ i) →
      v a k (t ∘ₚ swapₚ p q) w ≡ + 0
    vanish p q at off = trans (sym (act-polytabloid a k (swapₚ p q) t w)) (go (v a k t w′ Z.≟ + 0))
      where
      w′ : Word a d
      w′ = act (swapₚ p q) w
      letter : ∀ i → lookup w′ i ≡ lookup w (transpose p q i)
      letter = lookup∘tabulate (λ i → lookup w (transpose p q i))
      go : Dec (v a k t w′ ≡ + 0) → v a k t w′ ≡ + 0
      go (yes z) = z
      go (no nz) = ⊥-elim (nl (leading-exchange c₂<c₁ x<y w w′ (trans (letter y) (cong (lookup w) at))
        (λ i i≢x i≢y → trans (letter i) (cong (lookup w) (off i i≢x i≢y))) nz))

  ----------------------------------------------------------------------
  -- The theorem

  module _ (c′ : Fin k) (r′ : Fin a) (w : Word a d) (nl : ¬ ρ <ˡ w) where
    private
      μ = ent c′ r′
      V = v a k t w
      g : Fin d → ℤ
      g = exchanged a k t μ w

      T : Fin k → Fin a → ℤ
      T c r = below (toℕ (ent c r)) (toℕ μ) * g (ent c r)

      left-column : ∀ c → c < c′ → sum {a} (T c) ≡ V
      left-column c c<c′ = trans (sum-cong-≋ {a} (λ r → full r (<-cmp (ent c r) μ)))
        (column-exchange a k t w {c} {c′} c≢c′ r′)
        where
        c≢c′ : c ≢ c′
        c≢c′ e = <-irrefl e c<c′
        full : ∀ r → Tri (ent c r < μ) (ent c r ≡ μ) (μ < ent c r) → T c r ≡ g (ent c r)
        full r (tri< l _ _) = trans (cong (_* g (ent c r)) (below-< l)) (Z.*-identityˡ _)
        full r (tri≈ _ e _) = ⊥-elim (c≢c′ (entry-column {a} {k} t e))
        full r (tri> _ _ l) = trans (cong (below (toℕ (ent c r)) (toℕ μ) *_) z) (trans (Z.*-zeroʳ (below (toℕ (ent c r)) (toℕ μ))) (sym z))
          where
          z : g (ent c r) ≡ + 0
          z = proj₂ (swap-leading c<c′ l w nl)

      right-column : ∀ c → c′ < c → sum {a} (T c) ≡ + 0
      right-column c c′<c = sum-zeros {a} (T c) (λ r → none r (<-cmp (ent c r) μ))
        where
        none : ∀ r → Tri (ent c r < μ) (ent c r ≡ μ) (μ < ent c r) → T c r ≡ + 0
        none r (tri< l _ _) = trans (cong (below (toℕ (ent c r)) (toℕ μ) *_) (proj₁ (swap-leading c′<c l w nl)))
          (Z.*-zeroʳ (below (toℕ (ent c r)) (toℕ μ)))
        none r (tri≈ _ e _) = ⊥-elim (<-irrefl (sym (entry-column {a} {k} t e)) c′<c)
        none r (tri> _ _ l) = trans (cong (_* g (ent c r)) (below-≥ (NP.<⇒≤ l))) (Z.*-zeroˡ (g (ent c r)))

      same-column : sum {a} (T c′) ≡ + toℕ r′ * (- V)
      same-column = trans (sum-cong-≋ {a} (λ r → row r (<-cmp r r′)))
        (sum-below {a} (toℕ r′) (- V) (NP.<⇒≤ (toℕ<n r′)))
        where
        row : ∀ r → Tri (r < r′) (r ≡ r′) (r′ < r) → T c′ r ≡ below (toℕ r) (toℕ r′) * (- V)
        row r (tri< l r≢r′ _) = cong₂ _*_ (trans (below-< (col-inc u c′ r r′ l)) (sym (below-< l)))
          (column-swap a k t w c′ r≢r′)
        row r (tri≈ _ refl _) = trans (trans (cong (_* g (ent c′ r)) (below-≥ (NP.≤-refl {toℕ μ}))) (Z.*-zeroˡ (g (ent c′ r))))
          (sym (trans (cong (_* (- V)) (below-≥ (NP.≤-refl {toℕ r}))) (Z.*-zeroˡ (- V))))
        row r (tri> _ _ l) = trans (trans (cong (_* g (ent c′ r)) (below-≥ (NP.<⇒≤ (col-inc u c′ r′ r l)))) (Z.*-zeroˡ (g (ent c′ r))))
          (sym (trans (cong (_* (- V)) (below-≥ (NP.<⇒≤ l))) (Z.*-zeroˡ (- V))))

      -- the contribution of the column c′ alone
      own : Fin k → ℤ
      own c with c ≟ c′
      ... | yes _ = + toℕ r′ * (- V)
      ... | no _ = + 0

      own-at : own c′ ≡ + toℕ r′ * (- V)
      own-at with c′ ≟ c′
      ... | yes _ = refl
      ... | no ne = ⊥-elim (ne refl)

      own-off : ∀ c → c ≢ c′ → own c ≡ + 0
      own-off c ne with c ≟ c′
      ... | yes e = ⊥-elim (ne e)
      ... | no _ = refl

      columns : ∀ c → Tri (c < c′) (c ≡ c′) (c′ < c) → sum {a} (T c) ≡ below (toℕ c) (toℕ c′) * V + own c
      columns c (tri< l ne _) = trans (left-column c l)
        (sym (trans (cong₂ _+_ (trans (cong (_* V) (below-< l)) (Z.*-identityˡ V)) (own-off c ne)) (Z.+-identityʳ V)))
      columns c (tri≈ _ refl _) = trans same-column
        (sym (trans (cong₂ _+_ (trans (cong (_* V) (below-≥ (NP.≤-refl {toℕ c}))) (Z.*-zeroˡ V)) own-at) (Z.+-identityˡ _)))
      columns c (tri> _ ne l) = trans (right-column c l)
        (sym (cong₂ _+_ (trans (cong (_* V) (below-≥ (NP.<⇒≤ l))) (Z.*-zeroˡ V)) (own-off c ne)))

    jm-leading : _▷_ a d (jmE (toℕ (ent c′ r′))) (v a k t) w ≡ (+ toℕ c′ - + toℕ r′) * v a k t w
    jm-leading = trans (jm-boxes a k t μ w)
      (trans (sum-cong-≋ {k} (λ c → columns c (<-cmp c c′)))
        (trans (∑-distrib-+ {k} (λ c → below (toℕ c) (toℕ c′) * V) own)
          (trans (cong₂ _+_ (sum-below {k} (toℕ c′) V (NP.<⇒≤ (toℕ<n c′))) (trans (sum-single {k} own c′ own-off) own-at))
            (solve 3 (λ c r x → c :* x :+ r :* (:- x) := (c :+ (:- r)) :* x) refl (+ toℕ c′) (+ toℕ r′) V))))

  -- X_m v_t − content(m) v_t is supported on the words after ρ_t.
  jm-remainder : ∀ c′ r′ w →
    ¬ _▷_ a d (jmE (toℕ (ent c′ r′))) (v a k t) w ≡ (+ toℕ c′ - + toℕ r′) * v a k t w → ρ <ˡ w
  jm-remainder c′ r′ w ne = go (lex-cmp ρ w)
    where
    go : ρ ≡ w ⊎ (ρ <ˡ w ⊎ w <ˡ ρ) → ρ <ˡ w
    go (inj₁ e) = ⊥-elim (ne (jm-leading c′ r′ w (λ l → NP.<-irrefl (cong rank e) (<ˡ⇒rank< l))))
    go (inj₂ (inj₁ l)) = l
    go (inj₂ (inj₂ g)) = ⊥-elim (ne (jm-leading c′ r′ w (λ l → NP.<-asym (<ˡ⇒rank< l) (<ˡ⇒rank< g))))
