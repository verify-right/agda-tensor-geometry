{-# OPTIONS --safe --without-K #-}
-- The Specht lattice of a rectangular shape is a module over the permutations, and X_m preserves it.
--
-- Setting. Shape a × k, d = k·a boxes; a tableau t is a bijection from boxes to entries and v_t its polytabloid
-- (`Arithmetic.SpechtVector`). A permutation σ of the entries acts on tensors by (σ·T)(w) = T(σ·w), and
-- a formal sum y ∈ ℤ[Perm] by y ▷ T (`Arithmetic.PermWordAction`). The Specht lattice is the set of integral
-- combinations of all polytabloids (`InSpan` of `Arithmetic.SpechtStandardBasis`).
--
-- Results.
--   * `act-polytabloid`: σ·v_t = v_{σt}, where σt has the entry σ(t(b)) in the box b.
--   * `▷-span`:          if every term of y is a permutation of the d entries (`PermE`), then y ▷ − maps the Specht
--                        lattice into itself.
--   * `jm-polytabloid`:  X_m ▷ v_t = Σ_{j<m} v_{(j m)t}.
--   * `jm-span`:         X_m ▷ v_t lies in the Specht lattice; `jm-preserves-span` is the same for every member.
-- No straightening is needed: (j m)t is again a tableau, and the lattice is spanned by the polytabloids of all
-- tableaux. Coordinates in the standard basis: `Arithmetic.JucysMurphyMatrix`.
-- References: G. D. James, The Representation Theory of the Symmetric Groups, LNM 682, §4 (4.3–4.5);
-- A. Okounkov, A. Vershik, Selecta Math. 2 (1996) 581–605, §2, for X_m.
module Arithmetic.PolytabloidAction where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _<_; _≤_)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin; toℕ; fromℕ<)
open import Data.Fin.Properties using (_≟_; toℕ<n; toℕ-injective; toℕ-fromℕ<)
open import Data.Fin.Permutation.Components using (transpose; transpose-inverse)
open import Data.Integer.Base as ZB using (ℤ; +_)
import Data.Integer.Properties as Z
open import Data.List.Base as List using (List; []; _∷_; _++_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Nullary.Decidable using (yes; no; Dec)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)

open import Tensor.WordBasis using (Word; Perm; act)
open import Tensor.WordActionCompose using (_∘ₚ_)
open import Tensor.WordCovariance using (tableau-vector-act)
open import Tensor.SpechtColumns using (size)
open import Arithmetic.BeltRelation Z.+-*-commutativeRing using (lc; lc-++; lc-relabel; relabel)
open import Arithmetic.FinPermExtension using (ext; ext-lt; ext-ge)
open import Arithmetic.JucysMurphyRecursion using (tr; jm₀)
open import Arithmetic.JucysMurphyGroupAlgebra using (jmE; mapOne)
open import Arithmetic.RangeSumReindex using (tr-at; tr-end; tr-away)
open import Arithmetic.PermGroupAlgebra using (Elt; _≈_) renaming (Perm to Endo)
open import Arithmetic.PermWordAction using (Tensor; _·_; _▷_; wd; wd-cong; wd-ext)
open import Arithmetic.SpechtVector using (rect; v)
open import Arithmetic.SpechtStandardBasis using (InSpan)

------------------------------------------------------------------------
-- σ·v_t = v_{σt}

act-polytabloid : ∀ a k (σ t : Perm (size (rect a k))) (w : Word a (size (rect a k))) →
  _·_ a _ σ (v a k t) w ≡ v a k (t ∘ₚ σ) w
act-polytabloid a k σ t = tableau-vector-act a (rect a k) t σ

------------------------------------------------------------------------
-- Transpositions of entries

swapₚ : ∀ {d} → Fin d → Fin d → Perm d
swapₚ i j = record { π = transpose i j ; π⁻¹ = transpose j i
  ; π⁻¹π = λ x → transpose-inverse j i ; ππ⁻¹ = λ x → transpose-inverse i j }

toℕ-transpose : ∀ {d} (i j x : Fin d) → toℕ (transpose i j x) ≡ tr (toℕ i) (toℕ j) (toℕ x)
toℕ-transpose i j x with x ≟ i
... | yes refl = sym (tr-at (toℕ i) (toℕ j))
... | no x≢i with x ≟ j
...   | yes refl = sym (tr-end (toℕ i) (toℕ j))
...   | no x≢j = sym (tr-away (toℕ i) (toℕ j) (toℕ x) (λ e → x≢i (toℕ-injective e)) (λ e → x≢j (toℕ-injective e)))

-- (i j), extended by the identity, is the transposition of ℕ used in X_m
ext-swap : ∀ {d} (i j : Fin d) → tr (toℕ i) (toℕ j) ≈ ext (swapₚ i j)
ext-swap {d} i j n = go (n NP.<? d)
  where
  go : Dec (n < d) → tr (toℕ i) (toℕ j) n ≡ ext (swapₚ i j) n
  go (yes n<d) = sym (trans (ext-lt (swapₚ i j) n<d)
    (trans (toℕ-transpose i j (fromℕ< n<d)) (cong (tr (toℕ i) (toℕ j)) (toℕ-fromℕ< n<d))))
  go (no n≮d) = trans (tr-away (toℕ i) (toℕ j) n (far i) (far j)) (sym (ext-ge (swapₚ i j) (NP.≮⇒≥ n≮d)))
    where
    far : ∀ (l : Fin d) → n ≡ toℕ l → _
    far l e = n≮d (subst (_< d) (sym e) (toℕ<n l))

------------------------------------------------------------------------
-- Formal sums of permutations preserve the span of the polytabloids

IsPerm : ℕ → Endo → Set
IsPerm d g = Σ (Perm d) (λ σ → g ≈ ext σ)

PermE : ℕ → Elt Endo → Set
PermE d = All (λ cg → IsPerm d (proj₂ cg))

-- The combination of tableaux obtained by applying every term of y to every term of l.
translate : ∀ {d} {y} → PermE d y → List (ℤ × Perm d) → List (ℤ × Perm d)
translate [] l = []
translate {y = (c , _) ∷ _} ((σ , _) ∷ ps) l = List.map (relabel c (_∘ₚ σ)) l ++ translate ps l

▷-lc : ∀ a k {y} (ps : PermE (size (rect a k)) y) l w →
  _▷_ a _ y (λ u → lc l (λ t → v a k t u)) w ≡ lc (translate ps l) (λ t → v a k t w)
▷-lc a k [] l w = refl
▷-lc a k {(c , g) ∷ y} ((σ , e) ∷ ps) l w = sym
  (trans (lc-++ (List.map (relabel c (_∘ₚ σ)) l) (translate ps l) (λ t → v a k t w))
    (cong₂ ZB._+_
      (trans (lc-relabel c (_∘ₚ σ) l (λ t → v a k t w)) (cong (c ZB.*_) (sym (step l))))
      (sym (▷-lc a k ps l w))))
  where
  word : wd a _ g w ≡ act σ w
  word = trans (wd-cong a _ e w) (wd-ext a _ σ w)
  step : ∀ l → lc l (λ t → v a k t (wd a _ g w)) ≡ lc l (λ t → v a k (t ∘ₚ σ) w)
  step [] = refl
  step ((b , t) ∷ l) = cong₂ (λ p q → b ZB.* p ZB.+ q)
    (trans (cong (v a k t) word) (act-polytabloid a k σ t w)) (step l)

▷-span : ∀ a k {y x} → PermE (size (rect a k)) y → InSpan a k x → InSpan a k (_▷_ a _ y x)
▷-span a k {y} {x} ps (l , e) = translate ps l ,
  λ w → trans (Arithmetic.PermWordAction.▷-ext a _ y e w) (▷-lc a k ps l w)

polytabloid-in-span : ∀ a k t → InSpan a k (v a k t)
polytabloid-in-span a k t = (+ 1 , t) ∷ [] ,
  λ w → sym (trans (Z.+-identityʳ _) (Z.*-identityˡ (v a k t w)))

------------------------------------------------------------------------
-- The Jucys–Murphy element

jm₀-perm : ∀ {d m} → m < d → ∀ r → r ≤ m → PermE d (mapOne (jm₀ r m))
jm₀-perm m<d zero _ = []
jm₀-perm {d} {m} m<d (suc j) j<m =
  (swapₚ (fromℕ< j<d) (fromℕ< m<d) , term) ∷ jm₀-perm m<d j (NP.<⇒≤ j<m)
  where
  j<d = NP.<-trans j<m m<d
  term : tr j m ≈ ext (swapₚ (fromℕ< j<d) (fromℕ< m<d))
  term n = trans (cong₂ (λ p q → tr p q n) (sym (toℕ-fromℕ< j<d)) (sym (toℕ-fromℕ< m<d)))
    (ext-swap (fromℕ< j<d) (fromℕ< m<d) n)

jm-perm : ∀ {d m} → m < d → PermE d (jmE m)
jm-perm {m = m} m<d = jm₀-perm m<d m NP.≤-refl

-- The list of the tableaux (j m)t, j = m−1, …, 0, each with coefficient 1.
jm-tableaux : ∀ {d m} → m < d → Perm d → List (ℤ × Perm d)
jm-tableaux m<d t = translate (jm-perm m<d) ((+ 1 , t) ∷ [])

jm-polytabloid : ∀ a k {m} (m<d : m < size (rect a k)) t w →
  _▷_ a _ (jmE m) (v a k t) w ≡ lc (jm-tableaux m<d t) (λ s → v a k s w)
jm-polytabloid a k m<d t = proj₂ (▷-span a k (jm-perm m<d) (polytabloid-in-span a k t))

jm-span : ∀ a k {m} → m < size (rect a k) → ∀ t → InSpan a k (_▷_ a _ (jmE m) (v a k t))
jm-span a k m<d t = ▷-span a k (jm-perm m<d) (polytabloid-in-span a k t)

jm-preserves-span : ∀ a k {m x} → m < size (rect a k) → InSpan a k x → InSpan a k (_▷_ a _ (jmE m) x)
jm-preserves-span a k m<d = ▷-span a k (jm-perm m<d)
