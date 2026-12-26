{-# OPTIONS --safe --without-K #-}
-- The determinant tensor Δ_a ∈ (ℤ^a)^{⊗a} in the word basis.
--
-- Δ_a = Σ_{σ ∈ S_a} sgn(σ) e_{σ(1)} ⊗ … ⊗ e_{σ(a)}. Its coefficient at the word w ∈ {1..a}^a is
-- ε(w) of `Matrix.Determinant.Sign`: sgn(w) if w is a permutation and 0 if w repeats a letter
-- (so the sum over permutations equals the sum over all words). Conventions:
--   * a tensor x : Word a d → ℤ is the vector of coefficients of Σ_w x(w) e_w; the inner product
--     is ⟨x, y⟩ = Σ_w x(w) y(w) (`Tensor.WordBasis.inner`);
--   * a matrix g : Fin a → Fin a → ℤ acts on e_j by g e_j = Σ_i g(i, j) e_i, so g^{⊗d} acts on
--     coefficients by (g^{⊗d} x)(w) = Σ_v (∏ᵢ g(w_i, v_i)) x(v)   (`act-power`; the matrix of g^{⊗d} is the
--     d-fold Kronecker power of g, ∏ᵢ g(w_i, v_i) = `term (map g w) v`).
-- Results:
--   * `norm-Δ`:      ‖Δ_a‖² = a!. More generally `box-ε²`: Σ_{w ∈ (Fin m)^d} ε(w)² = m(m−1)…(m−d+1),
--     the number of injective words, by induction on d with the first-letter count
--     Σ_x Pr(x, w)² = m − d for injective w (`ε²S`);
--   * `covariance`:  g^{⊗a} Δ_a = det(g) · Δ_a for every a×a integer matrix g,
--     i.e. Σ_v (∏ᵢ g(w_i, v_i)) ε(v) = ε(w) det g. It is the alternation of D under row exchange
--     (`Matrix.Determinant.square-alternating`), the same argument as `Matrix.Determinant.det-mul`.
-- Source: the determinant tensor and its norm in Chen–Yuan, arXiv:2611.28474v2 (theorem numbers
-- not checked here); Leibniz expansion as in S. Lang, Algebra, Ch. XIII §4.
module Tensor.DeterminantTensor where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _!; _∸_; _≤_; z≤n; s≤s)
import Data.Nat.Properties as NP
open import Data.Fin.Base as Fin using (Fin; zero; suc)
open import Data.Fin.Properties using (<-cmp)
open import Data.Vec.Base using (Vec; []; _∷_; map; tabulate; allFin)
open import Data.Vec.Properties using (tabulate-allFin)
open import Data.Integer.Base as ZB using (ℤ; +_; -_; _*_; _+_; _-_)
import Data.Integer.Properties as Z
open import Relation.Binary.Definitions using (Tri; tri<; tri≈; tri>)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Algebra.Bundles using (CommutativeRing)

private module R = CommutativeRing Z.+-*-commutativeRing

open import Matrix.Determinant Z.+-*-commutativeRing
  using (box; box-cong; box-scale; sum-box; term; D; det; D-alternating)
open import Matrix.Determinant.Sign Z.+-*-commutativeRing
  using (sgn; Pr; ε; sgn-<; sgn->; sgn-self; square-alternating)
open import Matrix.Base R.semiring using (Matrix; I; delta-right)
open import Algebra.Alternating Z.+-*-commutativeRing using (alt-map)
open import Algebra.Properties.CommutativeMonoid.Sum R.+-commutativeMonoid using (sum; sum-cong-≋; ∑-distrib-+)
open import Algebra.Properties.Semiring.Sum R.semiring using (*-distribʳ-sum)
open import Ring.IntegerSolver Z.+-*-commutativeRing using (solve; _:=_; _:+_; _:*_; :-_; con)
open import Tensor.WordBasis using (Word; inner; I-diag; I-off)

------------------------------------------------------------------------
-- The tensor and its action

Δ : ∀ a → Word a a → ℤ
Δ a = ε

-- (g^{⊗d} x)(w) = Σ_v (∏ᵢ g(wᵢ, vᵢ)) x(v)
act-power : ∀ {a d} → Matrix a a → (Word a d → ℤ) → Word a d → ℤ
act-power g x w = box (λ v → x v * term (map g w) v)

------------------------------------------------------------------------
-- Covariance

covariance : ∀ {a} (g : Matrix a a) (w : Word a a) → act-power g (Δ a) w ≡ ε w * det g
covariance {a} g w = trans (square-alternating (alt-map g (D-alternating a)) w)
  (cong (λ M → ε w * D M) (sym (tabulate-allFin g)))

------------------------------------------------------------------------
-- Idempotence of squares: Pr and sgn take values in {0, ±1}

Idem : ℤ → Set
Idem z = (z * z) * (z * z) ≡ z * z

idem-* : ∀ {s q} → Idem s → Idem q → Idem (s * q)
idem-* {s} {q} hs hq = trans (solve 2 (λ s q → ((s :* q) :* (s :* q)) :* ((s :* q) :* (s :* q))
                                           := ((s :* s) :* (s :* s)) :* ((q :* q) :* (q :* q))) refl s q)
  (trans (cong₂ _*_ hs hq) (solve 2 (λ s q → (s :* s) :* (q :* q) := (s :* q) :* (s :* q)) refl s q))

sgn-facts : ∀ {m} (x y : Fin m) →
  (sgn x y ≡ + 1 × I x y ≡ + 0) ⊎ (sgn x y ≡ - (+ 1) × I x y ≡ + 0) ⊎ (sgn x y ≡ + 0 × I x y ≡ + 1)
sgn-facts x y = go (<-cmp x y)
  where
  go : Tri (x Fin.< y) (x ≡ y) (y Fin.< x) → _
  go (tri< x<y x≢y _) = inj₁ (sgn-< x<y , I-off x≢y)
  go (tri≈ _ refl _) = inj₂ (inj₂ (sgn-self x , I-diag x))
  go (tri> _ x≢y y<x) = inj₂ (inj₁ (sgn-> y<x , I-off x≢y))

sgn-idem : ∀ {m} (x y : Fin m) → Idem (sgn x y)
sgn-idem x y with sgn-facts x y
... | inj₁ (h , _) = subst Idem (sym h) refl
... | inj₂ (inj₁ (h , _)) = subst Idem (sym h) refl
... | inj₂ (inj₂ (h , _)) = subst Idem (sym h) refl

-- sgn(x, y)² + δ(x, y) = 1
sgn-sq : ∀ {m} (x y : Fin m) → (sgn x y * sgn x y) + I x y ≡ + 1
sgn-sq x y with sgn-facts x y
... | inj₁ (h , i) = trans (cong₂ (λ t u → t * t + u) h i) refl
... | inj₂ (inj₁ (h , i)) = trans (cong₂ (λ t u → t * t + u) h i) refl
... | inj₂ (inj₂ (h , i)) = trans (cong₂ (λ t u → t * t + u) h i) refl

Pr-idem : ∀ {m d} (x : Fin m) (w : Vec (Fin m) d) → Idem (Pr x w)
Pr-idem x [] = refl
Pr-idem x (y ∷ w) = idem-* {sgn x y} {Pr x w} (sgn-idem x y) (Pr-idem x w)

------------------------------------------------------------------------
-- Counting injective words: Σ_w ε(w)² = m(m−1)…(m−d+1)

-- number of letters of Fin m missing from w
S : ∀ {m d} → Vec (Fin m) d → ℤ
S w = sum (λ x → Pr x w * Pr x w)

E : ∀ {m d} → Vec (Fin m) d → ℤ
E w = ε w * ε w

sum-one : ∀ n → sum {n} (λ _ → + 1) ≡ + n
sum-one zero = refl
sum-one (suc n) = cong (λ t → (+ 1) + t) (sum-one n)

-- S(y ∷ w) + Pr(y, w)² = S(w): the letter y is no longer missing
S-cons : ∀ {m d} (y : Fin m) (w : Vec (Fin m) d) → S (y ∷ w) + (Pr y w * Pr y w) ≡ S w
S-cons {m} {d} y w = trans (cong (λ t → S (y ∷ w) + t) (sym (delta-right {m} y (λ x → Pr x w * Pr x w))))
  (trans (sym (∑-distrib-+ {m} (λ x → Pr x (y ∷ w) * Pr x (y ∷ w)) (λ x → (Pr x w * Pr x w) * I x y)))
    (sum-cong-≋ {m} (λ x → pt x)))
  where
  pt : ∀ x → (Pr x (y ∷ w) * Pr x (y ∷ w)) + ((Pr x w * Pr x w) * I x y) ≡ Pr x w * Pr x w
  pt x = trans (solve 3 (λ s q i → (s :* q) :* (s :* q) :+ (q :* q) :* i := (q :* q) :* ((s :* s) :+ i)) refl (sgn x y) (Pr x w) (I x y))
    (trans (cong ((Pr x w * Pr x w) *_) (sgn-sq x y)) (Z.*-identityʳ _))

m-suc : ∀ m d → (+ m) - (+ suc d) ≡ ((+ m) - (+ d)) - (+ 1)
m-suc m d = trans (cong (λ t → (+ m) - t) (Z.pos-+ 1 d))
  (solve 2 (λ M d → M :+ (:- (con (+ 1) :+ d)) := (M :+ (:- d)) :+ (:- con (+ 1))) refl (+ m) (+ d))

step : ∀ p e S′ Sw k → p * p ≡ p → S′ + p ≡ Sw → e * Sw ≡ e * k → (p * e) * S′ ≡ (p * e) * (k - + 1)
step p e S′ Sw k pp hS ih =
  trans (solve 3 (λ p e s → (p :* e) :* s := p :* (e :* (s :+ p)) :+ (:- ((p :* p) :* e))) refl p e S′)
    (trans (cong₂ _+_ (cong (p *_) (cong (e *_) hS)) (cong (λ t → - (t * e)) pp))
      (trans (cong₂ _+_ (cong (p *_) ih) refl)
        (solve 3 (λ p e k → p :* (e :* k) :+ (:- (p :* e)) := (p :* e) :* (k :+ (:- con (+ 1)))) refl p e k)))

-- E(w)·S(w) = E(w)·(m − d)
ε²S : ∀ {m d} (w : Vec (Fin m) d) → E w * S w ≡ E w * ((+ m) - (+ d))
ε²S {m} [] = trans (cong (λ t → (+ 1) * t) (sum-one m))
  (trans (Z.*-identityˡ (+ m)) (trans (sym (Z.+-identityʳ (+ m))) (sym (Z.*-identityˡ ((+ m) - (+ 0))))))
ε²S {m} {suc d} (y ∷ w) = trans (cong (_* S (y ∷ w)) EY)
  (trans (step p (E w) (S (y ∷ w)) (S w) ((+ m) - (+ d)) (Pr-idem y w) (S-cons y w) (ε²S w))
    (trans (cong ((p * E w) *_) (sym (m-suc m d))) (cong (_* ((+ m) - (+ suc d))) (sym EY))))
  where
  p = Pr y w * Pr y w
  EY : E (y ∷ w) ≡ p * E w
  EY = solve 2 (λ z f → (z :* f) :* (z :* f) := (z :* z) :* (f :* f)) refl (Pr y w) (ε w)

-- falling factorial m(m−1)…(m−d+1)
ff : ℕ → ℕ → ℤ
ff m zero = + 1
ff m (suc d) = ((+ m) - (+ d)) * ff m d

box-ε² : ∀ m d → box {m = m} {d = d} E ≡ ff m d
box-ε² m zero = refl
box-ε² m (suc d) = trans (sum-cong-≋ {m} (λ x → box-cong {d = d} (λ v → EY x v)))
  (trans (sum-box {d = d} {n = m} (λ x v → (Pr x v * Pr x v) * E v))
    (trans (box-cong {d = d} (λ v → trans (sym (*-distribʳ-sum {m} (E v) (λ x → Pr x v * Pr x v)))
        (trans (Z.*-comm (S v) (E v)) (trans (ε²S v) (Z.*-comm (E v) ((+ m) - (+ d)))))))
      (trans (box-scale {d = d} ((+ m) - (+ d)) E) (cong (((+ m) - (+ d)) *_) (box-ε² m d)))))
  where
  EY : ∀ x v → E (x ∷ v) ≡ (Pr x v * Pr x v) * E v
  EY x v = solve 2 (λ z f → (z :* f) :* (z :* f) := (z :* z) :* (f :* f)) refl (Pr x v) (ε v)

∸-suc : ∀ {m d} → suc d ≤ m → m ∸ d ≡ suc (m ∸ suc d)
∸-suc {suc m} {zero} _ = refl
∸-suc {suc m} {suc d} (s≤s h) = ∸-suc h

-- ff m d · (m − d)! = m!   for d ≤ m
ff-factorial : ∀ m d → d ≤ m → ff m d * + ((m ∸ d) !) ≡ + (m !)
ff-factorial m zero _ = Z.*-identityˡ (+ (m !))
ff-factorial m (suc d) h =
  trans (cong (λ t → (t * ff m d) * + (r !)) (m-d≡suc-r))
  (trans (solve 3 (λ x f y → (x :* f) :* y := f :* (x :* y)) refl (+ suc r) (ff m d) (+ (r !)))
  (trans (cong (ff m d *_) (sym (Z.pos-* (suc r) (r !))))
  (trans (cong (λ t → ff m d * + (t !)) (sym (∸-suc h))) (ff-factorial m d (NP.<⇒≤ h)))))
  where
  r = m ∸ suc d
  m-d≡suc-r : (+ m) - (+ d) ≡ + suc r
  m-d≡suc-r = trans (Z.m-n≡m⊖n m d) (trans (Z.⊖-≥ (NP.<⇒≤ h)) (cong +_ (∸-suc h)))

-- ‖Δ_a‖² = a!
norm-Δ : ∀ a → inner (Δ a) (Δ a) ≡ + (a !)
norm-Δ a = trans (box-ε² a a) (trans (sym (Z.*-identityʳ (ff a a)))
  (trans (cong (λ t → ff a a * + (t !)) (sym (NP.n∸n≡0 a))) (ff-factorial a a NP.≤-refl)))
