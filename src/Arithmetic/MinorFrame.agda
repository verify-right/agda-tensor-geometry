{-# OPTIONS --safe --without-K #-}
-- Frame invariance of the primitive minor height of integer matrices.
--
-- For an integer matrix B (m×n) write D(B) = `minors-gcd B m` and U(B) = `minors-max B m` for the gcd and the
-- maximum of the absolute values of the m×m minors, and H(B) = U(B)/D(B).
-- If d·B = G·B' entrywise, with G square (m×m) and d > 0, then
--   d^m·D(B) = |det G|·D(B'),  d^m·U(B) = |det G|·U(B')       (`frame-gcd`, `frame-max`),
--   U(B)·D(B') = U(B')·D(B), i.e. H(B) = H(B')                  (`frame-height`).
-- No Smith normal form is used. The key step is `minor-product`: every m×m minor of G·M is
-- det(G_{i,·})·det(M_{·,j}), and selecting rows of a square matrix by an arbitrary function multiplies its determinant
-- by 0 or ±1 (`det-select-rows`, from `Matrix.Determinant.Sign.ε` and `det-mul`). Hence
--   |det G| divides, and bounds, |det G_{i,·}|.
-- The result concerns integer matrices; the frame change is stated through the cleared-denominator identity d·B = G·B'.
-- Reference: F. R. Gantmacher, The Theory of Matrices, Vol. 1, Chelsea, 1959, Ch. I §2 (Binet–Cauchy formula).
module Arithmetic.MinorFrame where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; z≤n; s≤s)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin)
open import Data.Fin.Properties using (<-cmp)
open import Data.Vec.Base using (Vec; []; _∷_; map; tabulate)
open import Data.Vec.Properties using (tabulate-∘)
open import Data.Integer.Base as ℤ using (ℤ; +_; ∣_∣)
import Data.Integer.Properties as Z
import Data.Integer.Divisibility.Signed as ZD
open import Data.Integer.Divisibility.Signed using (∣⇒∣ᵤ)
import Data.Nat.Divisibility as ND
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; sym; trans; subst)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
import Algebra.Bundles
open import Matrix.Base (Algebra.Bundles.CommutativeRing.semiring Z.+-*-commutativeRing) using (Matrix; _·_; I; ·-identityˡ)
open import Matrix.Determinant Z.+-*-commutativeRing using (det; det-cong; det-mul; D; weighted-units; det-row-scale; ∏)
import Data.Fin.Base as F
open import Arithmetic.TorsionDeterminantalDivisor using (family-gcd; family-gcd-greatest; minor; choice; minors-gcd; minors-gcd-divides; minors-gcd-greatest)
open import Arithmetic.MinorGcdLaws using (family-gcd-scale; family-gcd-cong)
open import Arithmetic.MinorProductBound using (family-max; family-max-least; family-max-≥; minors-max; minors-max-≥; minors-max-least)
open import Matrix.Determinant.Sign Z.+-*-commutativeRing using (sgn; Pr; ε)

private variable t m n : ℕ

sgn-abs : ∀ {m} (a b : Fin m) → ∣ sgn a b ∣ ≤ 1
sgn-abs a b with <-cmp a b
... | tri< _ _ _ = s≤s z≤n
... | tri≈ _ _ _ = z≤n
... | tri> _ _ _ = s≤s z≤n

mul-abs≤1 : ∀ {x y} → ∣ x ∣ ≤ 1 → ∣ y ∣ ≤ 1 → ∣ x ℤ.* y ∣ ≤ 1
mul-abs≤1 {x} {y} hx hy = subst (_≤ 1) (sym (Z.abs-* x y)) (NP.*-mono-≤ hx hy)

Pr-abs : ∀ {m d} (a : Fin m) (v : Vec (Fin m) d) → ∣ Pr a v ∣ ≤ 1
Pr-abs a [] = s≤s z≤n
Pr-abs a (b ∷ v) = mul-abs≤1 {sgn a b} {Pr a v} (sgn-abs a b) (Pr-abs a v)

ε-abs : ∀ {m d} (v : Vec (Fin m) d) → ∣ ε v ∣ ≤ 1
ε-abs [] = s≤s z≤n
ε-abs (a ∷ v) = mul-abs≤1 {Pr a v} {ε v} (Pr-abs a v) (ε-abs v)

-- The matrix with rows e_{l a}.
rows-of : (Fin t → Fin t) → Matrix t t
rows-of l a c = I (l a) c

det-rows-of : (l : Fin t → Fin t) → det (rows-of l) ≡ ε (tabulate l)
det-rows-of l = trans (cong D (tabulate-∘ I l)) (weighted-units ε (tabulate l))

-- Selecting rows by l multiplies the determinant by ε(l).
det-select-rows : (G : Matrix t t) (l : Fin t → Fin t) → det (λ a b → G (l a) b) ≡ ε (tabulate l) ℤ.* det G
det-select-rows G l = trans (det-cong (λ a b → sym (·-identityˡ G (l a) b)))
  (trans (det-mul (rows-of l) G) (cong (ℤ._* det G) (det-rows-of l)))

abs-select-rows-≤ : (G : Matrix t t) (l : Fin t → Fin t) → ∣ det (λ a b → G (l a) b) ∣ ≤ ∣ det G ∣
abs-select-rows-≤ G l = subst (_≤ ∣ det G ∣) (sym (trans (cong ∣_∣ (det-select-rows G l)) (Z.abs-* (ε (tabulate l)) (det G))))
  (NP.≤-trans (NP.*-monoˡ-≤ ∣ det G ∣ (ε-abs (tabulate l))) (NP.≤-reflexive (NP.*-identityˡ ∣ det G ∣)))

det-divides-select-rows : (G : Matrix t t) (l : Fin t → Fin t) → ∣ det G ∣ ND.∣ ∣ det (λ a b → G (l a) b) ∣
det-divides-select-rows G l = subst (∣ det G ∣ ND.∣_) (sym (trans (cong ∣_∣ (det-select-rows G l)) (Z.abs-* (ε (tabulate l)) (det G))))
  (ND.n∣m*n ∣ ε (tabulate l) ∣)

------------------------------------------------------------------------
-- Minors of a product with a square matrix on the left, for k = number of rows of G.

-- Mj = columns j of M (all rows).
cols : Matrix m n → (Fin m → Fin n) → Matrix m m
cols M j a b = M a (j b)

minor-product : (G : Matrix m m) (M : Matrix m n) (i : Fin m → Fin m) (j : Fin m → Fin n) →
  det (minor (G · M) i j) ≡ det (λ a c → G (i a) c) ℤ.* det (cols M j)
minor-product G M i j = det-mul (λ a c → G (i a) c) (cols M j)

abs-minor-product : (G : Matrix m m) (M : Matrix m n) (i : Fin m → Fin m) (j : Fin m → Fin n) →
  ∣ det (minor (G · M) i j) ∣ ≡ (∣ det (λ a c → G (i a) c) ∣) ℕ.* (∣ det (cols M j) ∣)
abs-minor-product G M i j = trans (cong ∣_∣ (minor-product G M i j)) (Z.abs-* (det (λ a c → G (i a) c)) (det (cols M j)))

idf : (Fin m → Fin m)
idf a = a

-- minors with rows chosen by i are minors of the selected rows of the column block.
abs-minor-rows-≤ : (M : Matrix m n) (i : Fin m → Fin m) (j : Fin m → Fin n) → ∣ det (minor M i j) ∣ ≤ ∣ det (cols M j) ∣
abs-minor-rows-≤ M i j = abs-select-rows-≤ (cols M j) i

minor-rows-divisible : (M : Matrix m n) (i : Fin m → Fin m) (j : Fin m → Fin n) → ∣ det (cols M j) ∣ ND.∣ ∣ det (minor M i j) ∣
minor-rows-divisible M i j = det-divides-select-rows (cols M j) i

-- gcd and maximum of the product.
gcd-product-left : (G : Matrix m m) (M : Matrix m n) → (∣ det G ∣) ℕ.* minors-gcd M m ND.∣ minors-gcd (G · M) m
gcd-product-left {m} G M = minors-gcd-greatest (G · M) m λ i j →
  subst ((∣ det G ∣) ℕ.* minors-gcd M m ND.∣_) (sym (abs-minor-product G M i j))
    (ND.*-pres-∣ (det-divides-select-rows G i) (minors-gcd-divides M m idf j))

scale-greatest : ∀ c (M : Matrix m n) k {d} → (∀ i j → d ND.∣ c ℕ.* (∣ det (minor M i j) ∣)) → d ND.∣ c ℕ.* minors-gcd M k
scale-greatest {m} {n} c M k {d} h = subst (d ND.∣_) (sym eq) (family-gcd-greatest _ λ i → family-gcd-greatest _ λ j → h (choice m k i) (choice n k j))
  where
  open import Data.Nat.Base using (_^_)
  e : Fin (m ^ k) → Fin (n ^ k) → ℕ
  e i j = ∣ det (minor M (choice m k i) (choice n k j)) ∣
  eq : c ℕ.* minors-gcd M k ≡ family-gcd (λ i → family-gcd (λ j → c ℕ.* e i j))
  eq = trans (sym (family-gcd-scale c (λ i → family-gcd (e i))))
    (family-gcd-cong (λ i → sym (family-gcd-scale c (e i))))

gcd-product-right : (G : Matrix m m) (M : Matrix m n) → minors-gcd (G · M) m ND.∣ (∣ det G ∣) ℕ.* minors-gcd M m
gcd-product-right {m} G M = scale-greatest ∣ det G ∣ M m λ i j → ND.∣-trans
  (subst (minors-gcd (G · M) m ND.∣_) (abs-minor-product G M idf j) (minors-gcd-divides (G · M) m idf j))
  (ND.*-monoʳ-∣ ∣ det G ∣ (minor-rows-divisible M i j))

------------------------------------------------------------------------
-- Scaling by a constant and congruence.

family-max-scale : ∀ {k} c (f : Fin k → ℕ) → family-max (λ i → c ℕ.* f i) ≡ c ℕ.* family-max f
family-max-scale {zero} c f = sym (NP.*-zeroʳ c)
family-max-scale {suc k} c f = trans (cong (c ℕ.* f F.zero ℕ.⊔_) (family-max-scale c (λ i → f (F.suc i)))) (sym (NP.*-distribˡ-⊔ c (f F.zero) _))

family-max-cong : ∀ {k} {f g : Fin k → ℕ} → (∀ i → f i ≡ g i) → family-max f ≡ family-max g
family-max-cong {zero} h = refl
family-max-cong {suc k} h = cong₂ ℕ._⊔_ (h F.zero) (family-max-cong (λ i → h (F.suc i)))

prod-const : ∀ {k} c → ∏ {k} (λ _ → + c) ≡ + (c ℕ.^ k)
prod-const {zero} c = refl
prod-const {suc k} c = trans (cong (+ c ℤ.*_) (prod-const {k} c)) (sym (Z.pos-* c (c ℕ.^ k)))

-- k×k minors of c·B are c^k times those of B.
abs-minor-scale : ∀ c (B : Matrix m n) k (i : Fin k → Fin m) (j : Fin k → Fin n) →
  ∣ det (minor (λ a b → + c ℤ.* B a b) i j) ∣ ≡ c ℕ.^ k ℕ.* ∣ det (minor B i j) ∣
abs-minor-scale {m} {n} c B k i j = trans
  (cong ∣_∣ (trans (det-row-scale {n = k} (λ _ → + c) (minor B i j)) (cong (ℤ._* det (minor B i j)) (prod-const {k} c))))
  (Z.abs-* (+ (c ℕ.^ k)) (det (minor B i j)))

double-gcd-scale : ∀ {p q} c (e : Fin p → Fin q → ℕ) →
  family-gcd (λ i → family-gcd (λ j → c ℕ.* e i j)) ≡ c ℕ.* family-gcd (λ i → family-gcd (e i))
double-gcd-scale c e = trans (family-gcd-cong (λ i → family-gcd-scale c (e i))) (family-gcd-scale c (λ i → family-gcd (e i)))

double-max-scale : ∀ {p q} c (e : Fin p → Fin q → ℕ) →
  family-max (λ i → family-max (λ j → c ℕ.* e i j)) ≡ c ℕ.* family-max (λ i → family-max (e i))
double-max-scale c e = trans (family-max-cong (λ i → family-max-scale c (e i))) (family-max-scale c (λ i → family-max (e i)))

double-gcd-cong : ∀ {p q} (e e' : Fin p → Fin q → ℕ) → (∀ i j → e i j ≡ e' i j) →
  family-gcd (λ i → family-gcd (e i)) ≡ family-gcd (λ i → family-gcd (e' i))
double-gcd-cong e e' h = family-gcd-cong (λ i → family-gcd-cong (h i))

double-max-cong : ∀ {p q} (e e' : Fin p → Fin q → ℕ) → (∀ i j → e i j ≡ e' i j) →
  family-max (λ i → family-max (e i)) ≡ family-max (λ i → family-max (e' i))
double-max-cong e e' h = family-max-cong (λ i → family-max-cong (h i))

minors-gcd-scale : ∀ c (B : Matrix m n) k → minors-gcd (λ a b → + c ℤ.* B a b) k ≡ c ℕ.^ k ℕ.* minors-gcd B k
minors-gcd-scale {m} {n} c B k = trans
  (double-gcd-cong (λ i j → ∣ det (minor (λ a b → + c ℤ.* B a b) (choice m k i) (choice n k j)) ∣)
                   (λ i j → c ℕ.^ k ℕ.* ∣ det (minor B (choice m k i) (choice n k j)) ∣)
                   (λ i j → abs-minor-scale c B k (choice m k i) (choice n k j)))
  (double-gcd-scale (c ℕ.^ k) (λ i j → ∣ det (minor B (choice m k i) (choice n k j)) ∣))

minors-max-scale : ∀ c (B : Matrix m n) k → minors-max (λ a b → + c ℤ.* B a b) k ≡ c ℕ.^ k ℕ.* minors-max B k
minors-max-scale {m} {n} c B k = trans
  (double-max-cong (λ i j → ∣ det (minor (λ a b → + c ℤ.* B a b) (choice m k i) (choice n k j)) ∣)
                   (λ i j → c ℕ.^ k ℕ.* ∣ det (minor B (choice m k i) (choice n k j)) ∣)
                   (λ i j → abs-minor-scale c B k (choice m k i) (choice n k j)))
  (double-max-scale (c ℕ.^ k) (λ i j → ∣ det (minor B (choice m k i) (choice n k j)) ∣))

minors-gcd-cong : (A A' : Matrix m n) (k : ℕ) → (∀ a b → A a b ≡ A' a b) → minors-gcd A k ≡ minors-gcd A' k
minors-gcd-cong {m} {n} A A' k h = double-gcd-cong
  (λ i j → ∣ det (minor A (choice m k i) (choice n k j)) ∣) (λ i j → ∣ det (minor A' (choice m k i) (choice n k j)) ∣)
  (λ i j → cong ∣_∣ (det-cong (λ a b → h (choice m k i a) (choice n k j b))))

minors-max-cong : (A A' : Matrix m n) (k : ℕ) → (∀ a b → A a b ≡ A' a b) → minors-max A k ≡ minors-max A' k
minors-max-cong {m} {n} A A' k h = double-max-cong
  (λ i j → ∣ det (minor A (choice m k i) (choice n k j)) ∣) (λ i j → ∣ det (minor A' (choice m k i) (choice n k j)) ∣)
  (λ i j → cong ∣_∣ (det-cong (λ a b → h (choice m k i a) (choice n k j b))))

------------------------------------------------------------------------
-- Maxima, and the equality for products with a square matrix on the left.

max-product-≤ : (G : Matrix m m) (M : Matrix m n) → minors-max (G · M) m ≤ ∣ det G ∣ ℕ.* minors-max M m
max-product-≤ {m} G M = minors-max-least (G · M) m λ i j →
  subst (_≤ ∣ det G ∣ ℕ.* minors-max M m) (sym (abs-minor-product G M i j))
    (NP.*-mono-≤ (abs-select-rows-≤ G i) (minors-max-≥ M m idf j))

max-product-≥ : (G : Matrix m m) (M : Matrix m n) → ∣ det G ∣ ℕ.* minors-max M m ≤ minors-max (G · M) m
max-product-≥ {m} {n} G M = subst (_≤ minors-max (G · M) m) (double-max-scale ∣ det G ∣ e)
  (family-max-least _ λ i → family-max-least _ λ j → each (choice m m i) (choice n m j))
  where
  e : Fin (m ℕ.^ m) → Fin (n ℕ.^ m) → ℕ
  e i j = ∣ det (minor M (choice m m i) (choice n m j)) ∣
  each : ∀ (i : Fin m → Fin m) (j : Fin m → Fin n) → ∣ det G ∣ ℕ.* ∣ det (minor M i j) ∣ ≤ minors-max (G · M) m
  each i j = NP.≤-trans (NP.*-monoʳ-≤ ∣ det G ∣ (abs-minor-rows-≤ M i j))
    (subst (_≤ minors-max (G · M) m) (abs-minor-product G M idf j) (minors-max-≥ (G · M) m idf j))

-- Cross-multiplied equality of ratios u/d = u'/d' from c·d = g·d', c·u = g·u' with c > 0.
ratio-eq : ∀ c g u d u' d' → 0 ℕ.< c → c ℕ.* d ≡ g ℕ.* d' → c ℕ.* u ≡ g ℕ.* u' → u ℕ.* d' ≡ u' ℕ.* d
ratio-eq c zero u d u' d' pos hd hu = trans (cong (ℕ._* d') u0) (sym (trans (cong (u' ℕ.*_) d0) (NP.*-zeroʳ u')))
  where
  d0 : d ≡ 0
  d0 = NP.*-cancelˡ-≡ d 0 c {{ℕ.>-nonZero pos}} (trans hd (sym (NP.*-zeroʳ c)))
  u0 : u ≡ 0
  u0 = NP.*-cancelˡ-≡ u 0 c {{ℕ.>-nonZero pos}} (trans hu (sym (NP.*-zeroʳ c)))
ratio-eq c (suc g) u d u' d' pos hd hu = NP.*-cancelˡ-≡ (u ℕ.* d') (u' ℕ.* d) (suc g) (begin
  suc g ℕ.* (u ℕ.* d')  ≡⟨ solve 3 (λ g u d' → g :* (u :* d') := u :* (g :* d')) refl (suc g) u d' ⟩
  u ℕ.* (suc g ℕ.* d')  ≡⟨ cong (u ℕ.*_) (sym hd) ⟩
  u ℕ.* (c ℕ.* d)       ≡⟨ solve 3 (λ c u d → u :* (c :* d) := (c :* u) :* d) refl c u d ⟩
  (c ℕ.* u) ℕ.* d       ≡⟨ cong (ℕ._* d) hu ⟩
  (suc g ℕ.* u') ℕ.* d  ≡⟨ solve 3 (λ g u' d → (g :* u') :* d := g :* (u' :* d)) refl (suc g) u' d ⟩
  suc g ℕ.* (u' ℕ.* d)  ∎)
  where
  open import Data.Nat.Solver using (module +-*-Solver)
  open +-*-Solver using (solve; _:*_; _:=_)
  open import Relation.Binary.PropositionalEquality using (module ≡-Reasoning)
  open ≡-Reasoning

-- Frame invariance of the primitive minor height.
-- If d·B = G·B' entrywise (G square, d > 0), the m×m minors satisfy
--   d^m·D(B) = |det G|·D(B'),   d^m·U(B) = |det G|·U(B'),
-- hence U(B)/D(B) = U(B')/D(B') in the cross-multiplied form U(B)·D(B') = U(B')·D(B).
frame-gcd : (G : Matrix m m) (B B' : Matrix m n) (d : ℕ) → (∀ a b → + d ℤ.* B a b ≡ (G · B') a b) →
  d ℕ.^ m ℕ.* minors-gcd B m ≡ ∣ det G ∣ ℕ.* minors-gcd B' m
frame-gcd {m} G B B' d h = trans (sym (minors-gcd-scale d B m))
  (trans (minors-gcd-cong _ _ m h) (ND.∣-antisym (gcd-product-right G B') (gcd-product-left G B')))

frame-max : (G : Matrix m m) (B B' : Matrix m n) (d : ℕ) → (∀ a b → + d ℤ.* B a b ≡ (G · B') a b) →
  d ℕ.^ m ℕ.* minors-max B m ≡ ∣ det G ∣ ℕ.* minors-max B' m
frame-max {m} G B B' d h = trans (sym (minors-max-scale d B m))
  (trans (minors-max-cong _ _ m h) (NP.≤-antisym (max-product-≤ G B') (max-product-≥ G B')))

frame-height : (G : Matrix m m) (B B' : Matrix m n) (d : ℕ) → 0 ℕ.< d → (∀ a b → + d ℤ.* B a b ≡ (G · B') a b) →
  minors-max B m ℕ.* minors-gcd B' m ≡ minors-max B' m ℕ.* minors-gcd B m
frame-height {m} G B B' d pos h = ratio-eq (d ℕ.^ m) ∣ det G ∣ (minors-max B m) (minors-gcd B m) (minors-max B' m) (minors-gcd B' m)
  (NP.m^n>0 d {{ℕ.>-nonZero pos}} m) (frame-gcd G B B' d h) (frame-max G B B' d h)
