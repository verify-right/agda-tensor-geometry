{-# OPTIONS --safe --without-K #-}
-- Graded determinant bounds from the permutation expansion.
--
-- A filtration of a commutative ring R is a family of predicates F k ⊆ R, k : ℕ, closed under 0, +, − and
-- with F a · F b ⊆ F (a + b) and 1 ∈ F 0, together with a relation `a ⊑ b` such that F a ⊆ F b whenever a ⊑ b.
--   * degree filtration:     F k = {x | deg x ≤ k}, a ⊑ b iff a ≤ b   (F ascends);
--   * valuation filtration:  F k = {x | p^k ∣ x},   a ⊑ b iff b ≤ a   (F descends).
-- Theorem `det-grade`: let each entry A i j be 0 or lie in F k for some k admitted by a relation Rl i j k.
-- If every permutation σ and every choice of admitted indices kᵢ (i.e. Rl i (σ i) kᵢ) satisfy Σ kᵢ ⊑ K,
-- then det A ∈ F K. Words that are not permutations contribute ε σ = 0 (`Matrix.Determinant.Sign.ε-repeated`);
-- for permutations Σᵢ c(σ i) = Σⱼ c j (`perm-vsum`). No division and no decidability of equality in R is used.
-- Corollaries: `degree-bound` (balanced inequality degree(Mᵢⱼ) + rᵢ ≤ γ + cⱼ gives degree + Σ rᵢ ≤ nγ + Σ cⱼ for
-- every nonzero term) and the integer lower bound `valuation-bound`: p^K ∣ det A when every permutation term
-- has valuation ≥ K; the Smith budget (`Arithmetic.SmithBudget`) is the complementary upper bound.
-- Source: RationalAbc/Elimination/DeterminantPower.lean (alpoge-lean-deobfuscated), the Leibniz argument; constructive
-- counterpart generalizing the ideal-power statement to graded predicates.
open import Algebra.Bundles using (CommutativeRing)
module Arithmetic.DeterminantGrading {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R hiding (zero; suc)
open import Level using (Level; _⊔_) renaming (suc to lsuc)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_)
import Data.Nat.Properties as NP
open import Data.Fin.Base as Fin using (Fin; toℕ)
open import Data.Fin.Properties using (_≤?_; <-cmp)
open import Data.Vec.Base using (Vec; []; _∷_; lookup; tabulate; allFin)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Nullary using (yes; no)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality as E using (_≡_)
import Relation.Binary.Reasoning.Setoid as Reasoning
open import Matrix.Determinant R using (box; term; D; det)
open import Matrix.Determinant.Sign R using (ε; sgn; Pr; sort; insert; Increasing; sort-classify; ε-repeated; increasing-identity)
open import Matrix.Base semiring using (Matrix)
open import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid using (sum)
open import Arithmetic.DeterminantBudget using (sumN; sumN-+)

private
  variable m n d : ℕ

------------------------------------------------------------------------
-- Sums of weights along a word

vsum : (Fin m → ℕ) → Vec (Fin m) d → ℕ
vsum c [] = 0
vsum c (a ∷ v) = c a ℕ.+ vsum c v

+-swap : ∀ x y z → x ℕ.+ (y ℕ.+ z) ≡ y ℕ.+ (x ℕ.+ z)
+-swap x y z = E.trans (E.sym (NP.+-assoc x y z)) (E.trans (E.cong (λ t → t ℕ.+ z) (NP.+-comm x y)) (NP.+-assoc y x z))

insert-vsum : (c : Fin m → ℕ) (a : Fin m) (v : Vec (Fin m) d) → vsum c (insert a v) ≡ c a ℕ.+ vsum c v
insert-vsum c a [] = E.refl
insert-vsum c a (b ∷ v) with a ≤? b
... | yes _ = E.refl
... | no _ = E.trans (E.cong (λ z → c b ℕ.+ z) (insert-vsum c a v)) (+-swap (c b) (c a) (vsum c v))

sort-vsum : (c : Fin m → ℕ) (v : Vec (Fin m) d) → vsum c (sort v) ≡ vsum c v
sort-vsum c [] = E.refl
sort-vsum c (a ∷ v) = E.trans (insert-vsum c a (sort v)) (E.cong (λ z → c a ℕ.+ z) (sort-vsum c v))

vsum-tabulate : (c : Fin m → ℕ) (f : Fin d → Fin m) → vsum c (tabulate f) ≡ sumN (λ i → c (f i))
vsum-tabulate {d = zero} c f = E.refl
vsum-tabulate {d = suc d} c f = E.cong (λ z → c (f Fin.zero) ℕ.+ z) (vsum-tabulate c (λ i → f (Fin.suc i)))

vsum-lookup : (c : Fin m → ℕ) (σ : Vec (Fin m) d) → vsum c σ ≡ sumN (λ i → c (lookup σ i))
vsum-lookup c [] = E.refl
vsum-lookup c (a ∷ σ) = E.cong (λ z → c a ℕ.+ z) (vsum-lookup c σ)

sumN-mono : (f g : Fin n → ℕ) → (∀ i → f i ℕ.≤ g i) → sumN f ℕ.≤ sumN g
sumN-mono {zero} f g h = NP.≤-refl
sumN-mono {suc n} f g h = NP.+-mono-≤ (h Fin.zero) (sumN-mono (λ i → f (Fin.suc i)) (λ i → g (Fin.suc i)) (λ i → h (Fin.suc i)))

sumN-const : (n γ : ℕ) → sumN {n} (λ _ → γ) ≡ n ℕ.* γ
sumN-const zero γ = E.refl
sumN-const (suc n) γ = E.cong (λ z → γ ℕ.+ z) (sumN-const n γ)

-- A word whose sorted form is increasing is a permutation of 0, …, n − 1: its weight sum is Σⱼ c j.
perm-vsum : (c : Fin n → ℕ) (σ : Vec (Fin n) n) → Increasing 0 (sort σ) → vsum c σ ≡ sumN c
perm-vsum {n} c σ inc = E.trans (E.sym (sort-vsum c σ))
  (E.trans (E.cong (vsum c) (increasing-identity (sort σ) inc)) (vsum-tabulate c (λ i → i)))

------------------------------------------------------------------------
-- Filtrations

record Filtration (f : Level) : Set (c ⊔ ℓ ⊔ lsuc f) where
  field
    F : ℕ → Carrier → Set f
    _⊑_ : ℕ → ℕ → Set
    F-cong : ∀ {k x y} → x ≈ y → F k x → F k y
    F-mono : ∀ {a b x} → a ⊑ b → F a x → F b x
    F-0 : ∀ k → F k 0#
    F-1 : F 0 1#
    F-+ : ∀ {k x y} → F k x → F k y → F k (x + y)
    F-neg : ∀ {k x} → F k x → F k (- x)
    F-* : ∀ {a b x y} → F a x → F b y → F (a ℕ.+ b) (x * y)

module _ {f} (Fl : Filtration f) where
  open Filtration Fl

  F-sum : ∀ {k n} (g : Fin n → Carrier) → (∀ i → F k (g i)) → F k (sum g)
  F-sum {n = zero} g h = F-0 _
  F-sum {n = suc n} g h = F-+ (h Fin.zero) (F-sum (λ i → g (Fin.suc i)) (λ i → h (Fin.suc i)))

  F-box : ∀ {k} (G : Vec (Fin m) d → Carrier) → (∀ v → F k (G v)) → F k (box G)
  F-box {d = zero} G h = h []
  F-box {d = suc d} G h = F-sum _ (λ a → F-box (λ v → G (a ∷ v)) (λ v → h (a ∷ v)))

  F-sgn : (a b : Fin m) → F 0 (sgn a b)
  F-sgn a b with <-cmp a b
  ... | tri< _ _ _ = F-1
  ... | tri≈ _ _ _ = F-0 0
  ... | tri> _ _ _ = F-neg F-1

  Pr-in : ∀ (a : Fin m) (v : Vec (Fin m) d) → F 0 (Pr a v)
  Pr-in a [] = F-1
  Pr-in a (b ∷ v) = F-* (F-sgn a b) (Pr-in a v)

  F-ε : (σ : Vec (Fin m) d) → F 0 (ε σ)
  F-ε [] = F-1
  F-ε (a ∷ v) = F-* (Pr-in a v) (F-ε v)

  -- A product of entries, each zero or graded, is zero or graded with the sum of the indices.
  term-in : (A : Fin d → Fin m → Carrier) (Rl : Fin d → Fin m → ℕ → Set) →
    (∀ i j → A i j ≈ 0# ⊎ Σ ℕ (λ k → F k (A i j) × Rl i j k)) → (σ : Vec (Fin m) d) →
    term (tabulate A) σ ≈ 0# ⊎
    Σ (Fin d → ℕ) (λ ks → F (sumN ks) (term (tabulate A) σ) × (∀ i → Rl i (lookup σ i) (ks i)))
  term-in {d = zero} A Rl h [] = inj₂ ((λ ()) , F-1 , λ ())
  term-in {d = suc d} A Rl h (a ∷ σ) with h Fin.zero a | term-in (λ i → A (Fin.suc i)) (λ i → Rl (Fin.suc i)) (λ i j → h (Fin.suc i) j) σ
  ... | inj₁ z | _ = inj₁ (trans (*-congʳ z) (zeroˡ _))
  ... | inj₂ _ | inj₁ z = inj₁ (trans (*-congˡ z) (zeroʳ _))
  ... | inj₂ (k , fk , rk) | inj₂ (ks , fks , rks) = inj₂ (cons , F-* fk fks , rel)
    where
    cons : Fin (suc d) → ℕ
    cons Fin.zero = k
    cons (Fin.suc i) = ks i
    rel : ∀ i → Rl i (lookup (a ∷ σ) i) (cons i)
    rel Fin.zero = rk
    rel (Fin.suc i) = rks i

  -- The graded determinant bound.
  det-grade : (A : Matrix n n) (Rl : Fin n → Fin n → ℕ → Set) (K : ℕ) →
    (∀ i j → A i j ≈ 0# ⊎ Σ ℕ (λ k → F k (A i j) × Rl i j k)) →
    (∀ (σ : Vec (Fin n) n) (ks : Fin n → ℕ) → Increasing 0 (sort σ) → (∀ i → Rl i (lookup σ i) (ks i)) → sumN ks ⊑ K) →
    F K (det A)
  det-grade {n} A Rl K h G = F-box _ summand
    where
    summand : ∀ σ → F K (ε σ * term (tabulate A) σ)
    summand σ with sort-classify σ
    ... | inj₂ adj = F-cong (sym (trans (*-congʳ (ε-repeated σ adj)) (zeroˡ _))) (F-0 K)
    ... | inj₁ inc with term-in A Rl h σ
    ...   | inj₁ z = F-cong (sym (trans (*-congˡ z) (zeroʳ _))) (F-0 K)
    ...   | inj₂ (ks , fks , rks) = F-mono (G σ ks inc rks) (F-* (F-ε σ) fks)

  -- Balanced inequalities. If A i j is 0 or lies in F k with k + rᵢ ≤ γ + cⱼ, and a ≤ b implies a ⊑ b, then
  -- det A ∈ F K for every K with K + Σ rᵢ = nγ + Σ cⱼ; i.e. every nonzero term has index + Σ rᵢ ≤ nγ + Σ cⱼ.
  balanced : (A : Matrix n n) (r c : Fin n → ℕ) (γ K : ℕ) → (∀ {a b} → a ℕ.≤ b → a ⊑ b) →
    K ℕ.+ sumN r ≡ n ℕ.* γ ℕ.+ sumN c →
    (∀ i j → A i j ≈ 0# ⊎ Σ ℕ (λ k → F k (A i j) × (k ℕ.+ r i ℕ.≤ γ ℕ.+ c j))) → F K (det A)
  balanced {n} A r c γ K up eq h = det-grade A (λ i j k → k ℕ.+ r i ℕ.≤ γ ℕ.+ c j) K h G
    where
    G : ∀ σ ks → Increasing 0 (sort σ) → (∀ i → ks i ℕ.+ r i ℕ.≤ γ ℕ.+ c (lookup σ i)) → sumN ks ⊑ K
    G σ ks inc rel = up (NP.+-cancelʳ-≤ (sumN r) (sumN ks) K (E.subst (sumN ks ℕ.+ sumN r ℕ.≤_) (E.sym eq) total))
      where
      total : sumN ks ℕ.+ sumN r ℕ.≤ n ℕ.* γ ℕ.+ sumN c
      total = NP.≤-trans (NP.≤-reflexive (E.sym (sumN-+ ks r)))
              (NP.≤-trans (sumN-mono (λ i → ks i ℕ.+ r i) (λ i → γ ℕ.+ c (lookup σ i)) rel)
                (NP.≤-reflexive (E.trans (sumN-+ (λ _ → γ) (λ i → c (lookup σ i)))
                  (E.trans (E.cong₂ ℕ._+_ (sumN-const n γ) (E.sym (vsum-lookup c σ))) (E.cong (λ z → n ℕ.* γ ℕ.+ z) (perm-vsum c σ inc))))))
