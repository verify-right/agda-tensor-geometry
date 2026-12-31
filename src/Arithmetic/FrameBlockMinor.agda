{-# OPTIONS --safe --without-K #-}
-- Full-block minors of a unimodular frame lift over ℤ (task D14, first part).
--
-- Setting. V is an integer m × m′ matrix. Row frames G : Fin m → Matrix 2 2 and column frames
-- H : Fin m′ → Matrix 2 2 come with integer two-sided inverses G′, H′ (G j · G′ j ≋ I ≋ G′ j · G j, same for H).
-- The frame lift has the 2 × 2 blocks
--     frameLift V G H (row block j, column block i) = V j i · (G j · H i),
-- i.e. the block v_ji · E_j⁻¹ E_i of the handoff when G j = E_j⁻¹ and H i = E_i.
--
-- Selections are block maps i : Fin r → Fin m and j : Fin r → Fin m′. The full-block minor M is the
-- 2r × 2r submatrix of the lift on the rows i ⊠ id and the columns j ⊠ id.
--
-- Results.
--   (F1) `factor`: M = A · Mid · C, where A = bdiag (G ∘ i), Mid = (V ⊗ I₂) restricted to the same index maps,
--        and C = bdiag (H ∘ j). Here bdiag F is the block diagonal matrix with diagonal blocks F a.
--   (F2) `full-minor-det`: det M = (det A · det C) · det(V_{i,j})².
--   (F3) `unit-inverse`: the factors det A and det C are units: u′ · u = 1 with u′ built from G′, H′.
--   (F4) `full-minor-≢0`, `full-minor-divides`: det M ≠ 0 iff det V_{i,j} ≠ 0, and det M and det(V_{i,j})²
--        divide each other. Hence v_p(det M) = 2·v_p(det V_{i,j}) for every prime p.
-- No hypothesis beyond the inverse identities is used. Only ℤ is treated.
-- The argument is a direct computation with `sum-combine`, `delta-left/right` and `by-pairs`; the lemma
-- `Matrix.Kronecker.mixed-product` was not needed.
module Arithmetic.FrameBlockMinor where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin; combine; remQuot)
open import Data.Fin.Properties using (remQuot-combine)
open import Data.Product.Base using (proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Integer.Base using (ℤ; +_; _*_)
import Data.Integer.Properties as ZP
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≡_)
import Relation.Binary.PropositionalEquality as P
open import Algebra.Properties.Semiring.Exp (CommutativeRing.semiring ZP.+-*-commutativeRing) using (_^_)
open import Matrix.Base (CommutativeRing.semiring ZP.+-*-commutativeRing)
  using (Matrix; _·_; _≋_; I; sum; sum-cong-≋; delta-left; delta-right; ∑-comm; *-distribˡ-sum)
open import Matrix.Kronecker (CommutativeRing.commutativeSemiring ZP.+-*-commutativeRing)
  using (_⊗_; entry; sum-combine; by-pairs; I-combine)
open import Matrix.Determinant ZP.+-*-commutativeRing using (det; det-mul; det-cong; det-identity)
open import Matrix.KroneckerMinor ZP.+-*-commutativeRing using (_⊠_; ⊠-combine)
open import Arithmetic.TwoLineKronMinor using (idF; lift-det)

------------------------------------------------------------------------
-- Block coordinates and block diagonal matrices

blk : ∀ {r} → Fin (r ℕ.* 2) → Fin r
blk {r} x = proj₁ (remQuot {r} 2 x)

sub : ∀ {r} → Fin (r ℕ.* 2) → Fin 2
sub {r} x = proj₂ (remQuot {r} 2 x)

blk-combine : ∀ {r} (a : Fin r) (s : Fin 2) → blk {r} (combine a s) ≡ a
blk-combine a s = P.cong proj₁ (remQuot-combine {k = 2} a s)

sub-combine : ∀ {r} (a : Fin r) (s : Fin 2) → sub {r} (combine a s) ≡ s
sub-combine a s = P.cong proj₂ (remQuot-combine {k = 2} a s)

bdiag : ∀ {r} → (Fin r → Matrix 2 2) → Matrix (r ℕ.* 2) (r ℕ.* 2)
bdiag {r} F x y = I (blk {r} x) (blk {r} y) * F (blk {r} x) (sub {r} x) (sub {r} y)

bdiag-combine : ∀ {r} (F : Fin r → Matrix 2 2) (a c : Fin r) (s u : Fin 2) →
  bdiag F (combine a s) (combine c u) ≡ I a c * F a s u
bdiag-combine F a c s u
  rewrite blk-combine a s | blk-combine c u | sub-combine a s | sub-combine c u = P.refl

-- The lift of two frame families, with the block v_ji · (G j · H i).
frameLift : ∀ {m m′} → Matrix m m′ → (Fin m → Matrix 2 2) → (Fin m′ → Matrix 2 2) →
  Matrix (m ℕ.* 2) (m′ ℕ.* 2)
frameLift {m} {m′} V G H x y = V (blk {m} x) (blk {m′} y) * (G (blk {m} x) · H (blk {m′} y)) (sub {m} x) (sub {m′} y)

-- The selected index maps: the rows i ⊠ id and columns j ⊠ id of an r-block selection.
minorW : ∀ {m m′ r} → Matrix m m′ → (Fin m → Matrix 2 2) → (Fin m′ → Matrix 2 2) →
  (Fin r → Fin m) → (Fin r → Fin m′) → Matrix (r ℕ.* 2) (r ℕ.* 2)
minorW V G H i j x y = frameLift V G H ((i ⊠ idF) x) ((j ⊠ idF) y)

-- The restricted Kronecker factor V ⊗ I₂ on the same index maps.
mid : ∀ {m m′ r} → Matrix m m′ → (Fin r → Fin m) → (Fin r → Fin m′) → Matrix (r ℕ.* 2) (r ℕ.* 2)
mid V i j x y = (V ⊗ I) ((i ⊠ idF) x) ((j ⊠ idF) y)

mid-combine : ∀ {m m′ r} (V : Matrix m m′) (i : Fin r → Fin m) (j : Fin r → Fin m′)
  (a b : Fin r) (s t : Fin 2) →
  mid V i j (combine a s) (combine b t) ≡ V (i a) (j b) * I s t
mid-combine V i j a b s t =
  P.trans (P.cong₂ (λ p q → (V ⊗ I) p q) (⊠-combine i idF a s) (⊠-combine j idF b t))
          (entry V I (i a) (j b) s t)

frameLift-combine-direct : ∀ {m m′} (V : Matrix m m′) (G : Fin m → Matrix 2 2) (H : Fin m′ → Matrix 2 2)
  (p : Fin m) (q : Fin m′) (s t : Fin 2) →
  frameLift V G H (combine {m} p s) (combine {m′} q t) ≡ V p q * (G p · H q) s t
frameLift-combine-direct {m} {m′} V G H p q s t =
  P.trans (P.cong₂ (λ a b → V a b * (G a · H b) (sub {m} (combine p s)) (sub {m′} (combine q t)))
                   (blk-combine p s) (blk-combine q t))
          (P.cong₂ (λ c d → V p q * (G p · H q) c d) (sub-combine p s) (sub-combine q t))

frameLift-combine : ∀ {m m′ r} (V : Matrix m m′) (G : Fin m → Matrix 2 2) (H : Fin m′ → Matrix 2 2)
  (i : Fin r → Fin m) (j : Fin r → Fin m′) (a b : Fin r) (s t : Fin 2) →
  minorW V G H i j (combine a s) (combine b t) ≡ V (i a) (j b) * (G (i a) · H (j b)) s t
frameLift-combine V G H i j a b s t =
  P.trans (P.cong₂ (frameLift V G H) (⊠-combine i idF a s) (⊠-combine j idF b t))
          (frameLift-combine-direct V G H (i a) (j b) s t)

------------------------------------------------------------------------
-- Ring helpers

ring-swap : ∀ x y z → x * (y * z) ≡ (y * x) * z
ring-swap = solve-∀

ring-shuffle : ∀ x y z → x * (y * z) ≡ (x * z) * y
ring-shuffle = solve-∀

ring-scale : ∀ x y z → (x * y) * z ≡ x * (y * z)
ring-scale x y z = ZP.*-assoc x y z

------------------------------------------------------------------------
-- Sums over block indices

-- Σ_c δ_ac k f_c = k f_a.
delta-scale : ∀ {r} (a : Fin r) (k : ℤ) (f : Fin r → ℤ) →
  sum (λ c → (I a c * k) * f c) ≡ k * f a
delta-scale a k f =
  P.trans (sum-cong-≋ (λ c → ZP.*-assoc (I a c) k (f c))) (delta-left a (λ c → k * f c))

-- Row action of a block diagonal matrix.
row-sum : ∀ {r} (F : Fin r → Matrix 2 2) (g : Fin (r ℕ.* 2) → ℤ) (a : Fin r) (s : Fin 2) →
  sum (λ y → bdiag F (combine a s) y * g y) ≡ sum (λ u → F a s u * g (combine a u))
row-sum {r} F g a s =
  P.trans (sum-combine r (λ y → bdiag F (combine a s) y * g y))
  (P.trans (sum-cong-≋ (λ c → sum-cong-≋ (λ u →
              P.cong (_* g (combine c u)) (bdiag-combine F a c s u))))
  (P.trans (∑-comm (λ c u → (I a c * F a s u) * g (combine c u)))
           (sum-cong-≋ (λ u → delta-scale a (F a s u) (λ c → g (combine c u))))))

-- Column action of a block diagonal matrix.
col-sum : ∀ {r} (F : Fin r → Matrix 2 2) (g : Fin (r ℕ.* 2) → ℤ) (b : Fin r) (t : Fin 2) →
  sum (λ y → g y * bdiag F y (combine b t)) ≡ sum (λ v → g (combine b v) * F b v t)
col-sum {r} F g b t =
  P.trans (sum-combine r (λ y → g y * bdiag F y (combine b t)))
  (P.trans (sum-cong-≋ (λ c → sum-cong-≋ (λ v →
              P.trans (P.cong (g (combine c v) *_) (bdiag-combine F c b v t))
                      (ring-shuffle (g (combine c v)) (I c b) (F c v t)))))
  (P.trans (∑-comm (λ c v → (g (combine c v) * F c v t) * I c b))
           (sum-cong-≋ (λ v → delta-right b (λ c → g (combine c v) * F c v t)))))

------------------------------------------------------------------------
-- Block diagonal algebra

bdiag-inverse : ∀ {r} (F F′ : Fin r → Matrix 2 2) → (∀ c → (F′ c · F c) ≋ I) →
  (bdiag F′ · bdiag F) ≋ I
bdiag-inverse {r} F F′ hinv = by-pairs {r} {r} {2} {2} λ a b s t →
  P.trans (row-sum F′ (λ y → bdiag F y (combine b t)) a s)
  (P.trans (sum-cong-≋ (λ u → P.trans (P.cong (F′ a s u *_) (bdiag-combine F a b u t))
                                      (ring-shuffle (F′ a s u) (I a b) (F a u t))))
  (P.trans (sum-cong-≋ (λ u → ZP.*-comm (F′ a s u * F a u t) (I a b)))
  (P.trans (P.sym (*-distribˡ-sum (I a b) (λ u → F′ a s u * F a u t)))
  (P.trans (P.cong (I a b *_) (hinv a s t))
           (P.sym (I-combine a b s t))))))

-- Entry of A · mid: Σ_y A(p, y) · mid(y, q) for A = bdiag (G ∘ i).
am-entry : ∀ {m m′ r} (V : Matrix m m′) (G : Fin m → Matrix 2 2) (i : Fin r → Fin m) (j : Fin r → Fin m′)
  (a b : Fin r) (s v : Fin 2) →
  sum (λ y → bdiag (λ c → G (i c)) (combine a s) y * mid V i j y (combine b v))
    ≡ V (i a) (j b) * G (i a) s v
am-entry V G i j a b s v =
  P.trans (row-sum (λ c → G (i c)) (λ y → mid V i j y (combine b v)) a s)
  (P.trans (sum-cong-≋ (λ u → P.trans (P.cong (G (i a) s u *_) (mid-combine V i j a b u v))
                                      (ring-swap (G (i a) s u) (V (i a) (j b)) (I u v))))
           (delta-right v (λ u → V (i a) (j b) * G (i a) s u)))

------------------------------------------------------------------------
-- (F1) Factorization of the full-block minor

factor : ∀ {m m′ r} (V : Matrix m m′) (G : Fin m → Matrix 2 2) (H : Fin m′ → Matrix 2 2)
  (i : Fin r → Fin m) (j : Fin r → Fin m′) →
  minorW V G H i j ≋ ((bdiag (λ c → G (i c)) · mid V i j) · bdiag (λ c → H (j c)))
factor V G H i j = by-pairs λ a b s t →
  P.trans (frameLift-combine V G H i j a b s t)
  (P.trans (*-distribˡ-sum (V (i a) (j b)) (λ v → G (i a) s v * H (j b) v t))
  (P.trans (sum-cong-≋ (λ v → P.sym (ZP.*-assoc (V (i a) (j b)) (G (i a) s v) (H (j b) v t))))
  (P.trans (sum-cong-≋ (λ v → P.sym (P.cong (_* H (j b) v t) (am-entry V G i j a b s v))))
  (P.sym (col-sum (λ c → H (j c)) (λ y → (bdiag (λ c → G (i c)) · mid V i j) (combine a s) y) b t)))))

------------------------------------------------------------------------
-- (F2) Determinant

pow-one : ∀ n → (+ 1) ^ n ≡ + 1
pow-one zero = P.refl
pow-one (suc n) = P.trans (P.cong (+ 1 *_) (pow-one n)) (ZP.*-identityˡ (+ 1))

ring-commute : ∀ x y z → (x * y) * z ≡ (x * z) * y
ring-commute = solve-∀

mid-det : ∀ {m m′ r} (V : Matrix m m′) (i : Fin r → Fin m) (j : Fin r → Fin m′) →
  det (mid V i j) ≡ det (λ a b → V (i a) (j b)) ^ 2
mid-det {r = r} V i j =
  P.trans (lift-det V I i j)
  (P.trans (P.cong (λ z → det (λ a b → V (i a) (j b)) ^ 2 * z)
                   (P.trans (P.cong (_^ r) (det-identity 2)) (pow-one r)))
           (ZP.*-identityʳ _))

full-minor-det : ∀ {m m′ r} (V : Matrix m m′) (G : Fin m → Matrix 2 2) (H : Fin m′ → Matrix 2 2)
  (i : Fin r → Fin m) (j : Fin r → Fin m′) →
  det (minorW V G H i j) ≡ (det (bdiag (λ c → G (i c))) * det (bdiag (λ c → H (j c)))) *
                            (det (λ a b → V (i a) (j b)) ^ 2)
full-minor-det V G H i j =
  P.trans (det-cong (factor V G H i j))
  (P.trans (det-mul (bdiag (λ c → G (i c)) · mid V i j) (bdiag (λ c → H (j c))))
  (P.trans (P.cong (_* det (bdiag (λ c → H (j c))))
                   (P.trans (det-mul (bdiag (λ c → G (i c))) (mid V i j))
                            (P.cong (det (bdiag (λ c → G (i c))) *_) (mid-det V i j))))
           (ring-commute (det (bdiag (λ c → G (i c)))) (det (λ a b → V (i a) (j b)) ^ 2) (det (bdiag (λ c → H (j c)))))))

------------------------------------------------------------------------
-- (F3) Units: the block factors of det M are ±1 over ℤ

bdiag-det-inverse : ∀ {r} (F F′ : Fin r → Matrix 2 2) → (∀ c → (F′ c · F c) ≋ I) →
  det (bdiag F′) * det (bdiag F) ≡ + 1
bdiag-det-inverse {r} F F′ hinv =
  P.trans (P.sym (det-mul (bdiag F′) (bdiag F)))
  (P.trans (det-cong (bdiag-inverse F F′ hinv)) (det-identity (r ℕ.* 2)))

ring-four : ∀ x x′ y y′ → (x′ * y′) * (x * y) ≡ (x′ * x) * (y′ * y)
ring-four = solve-∀

-- Inverse factors: u′ = det(bdiag (G′ ∘ i)) · det(bdiag (H′ ∘ j)) with G′ j · G j ≋ I and H′ j · H j ≋ I.
unit-inverse : ∀ {m m′ r} (G G′ : Fin m → Matrix 2 2) (H H′ : Fin m′ → Matrix 2 2) →
  (∀ c → (G′ c · G c) ≋ I) → (∀ c → (H′ c · H c) ≋ I) →
  (i : Fin r → Fin m) (j : Fin r → Fin m′) →
  (det (bdiag (λ c → G′ (i c))) * det (bdiag (λ c → H′ (j c)))) *
    (det (bdiag (λ c → G (i c))) * det (bdiag (λ c → H (j c)))) ≡ + 1
unit-inverse G G′ H H′ hG hH i j =
  P.trans (ring-four (det (bdiag (λ c → G (i c)))) (det (bdiag (λ c → G′ (i c))))
                     (det (bdiag (λ c → H (j c)))) (det (bdiag (λ c → H′ (j c)))))
  (P.trans (P.cong₂ _*_ (bdiag-det-inverse (λ c → G (i c)) (λ c → G′ (i c)) (λ c → hG (i c)))
                        (bdiag-det-inverse (λ c → H (j c)) (λ c → H′ (j c)) (λ c → hH (j c))))
           P.refl)

-- Generic step: u′ · u = 1 and u · d = M give d = u′ · M.
back-generic : ∀ (u u′ d M : ℤ) → u′ * u ≡ + 1 → u * d ≡ M → d ≡ u′ * M
back-generic u u′ d M h1 h2 =
  P.trans (P.sym (ZP.*-identityˡ d))
  (P.trans (P.cong (_* d) (P.sym h1))
  (P.trans (ZP.*-assoc u′ u d)
           (P.cong (u′ *_) h2)))

-- Left inverse of the factorization: dV² = u′ · det M.
sq-zero : ∀ x → x ^ 2 ≡ + 0 → x ≡ + 0
sq-zero x eq = helper (ZP.i*j≡0⇒i≡0∨j≡0 x eq)
  where
  helper : (x ≡ + 0) ⊎ (x ^ 1 ≡ + 0) → x ≡ + 0
  helper (inj₁ x≡0) = x≡0
  helper (inj₂ x¹≡0) = P.trans (P.sym (ZP.*-identityʳ x)) x¹≡0

------------------------------------------------------------------------
-- (F4) Consequences: det M and det(V_{i,j})² divide each other; det M ≡ 0 iff det V_{i,j} ≡ 0

-- det M = u · dV² (F2) and dV² = u′ · det M, where u′ u = 1 (F3).
det-inverse-back : ∀ {m m′ r} (V : Matrix m m′) (G G′ : Fin m → Matrix 2 2) (H H′ : Fin m′ → Matrix 2 2) →
  (∀ c → (G′ c · G c) ≋ I) → (∀ c → (H′ c · H c) ≋ I) → (i : Fin r → Fin m) (j : Fin r → Fin m′) →
  (det (λ a b → V (i a) (j b)) ^ 2) ≡
    (det (bdiag (λ c → G′ (i c))) * det (bdiag (λ c → H′ (j c)))) * det (minorW V G H i j)
det-inverse-back V G G′ H H′ hG hH i j =
  back-generic (det (bdiag (λ c → G (i c))) * det (bdiag (λ c → H (j c))))
               (det (bdiag (λ c → G′ (i c))) * det (bdiag (λ c → H′ (j c))))
               (det (λ a b → V (i a) (j b)) ^ 2) (det (minorW V G H i j))
               (unit-inverse G G′ H H′ hG hH i j) (P.sym (full-minor-det V G H i j))

sq-of-zero : ∀ x → x ≡ + 0 → x ^ 2 ≡ + 0
sq-of-zero x eq = P.trans (P.cong (λ z → z ^ 2) eq) P.refl

-- The nonvanishing criterion: det M ≡ 0 iff det V_{i,j} ≡ 0.
minor-zero-⇐ : ∀ {m m′ r} (V : Matrix m m′) (G : Fin m → Matrix 2 2) (H : Fin m′ → Matrix 2 2)
  (i : Fin r → Fin m) (j : Fin r → Fin m′) →
  det (λ a b → V (i a) (j b)) ≡ + 0 → det (minorW V G H i j) ≡ + 0
minor-zero-⇐ V G H i j eq =
  P.trans (full-minor-det V G H i j)
  (P.trans (P.cong (λ z → (det (bdiag (λ c → G (i c))) * det (bdiag (λ c → H (j c)))) * z)
                   (sq-of-zero (det (λ a b → V (i a) (j b))) eq))
           (ZP.*-zeroʳ (det (bdiag (λ c → G (i c))) * det (bdiag (λ c → H (j c))))))

-- det M ≡ 0 forces det V_{i,j} ≡ 0, since dV² = u′ · det M.
minor-zero-⇒ : ∀ {m m′ r} (V : Matrix m m′) (G G′ : Fin m → Matrix 2 2) (H H′ : Fin m′ → Matrix 2 2)
  (hG : ∀ c → (G′ c · G c) ≋ I) (hH : ∀ c → (H′ c · H c) ≋ I) (i : Fin r → Fin m) (j : Fin r → Fin m′) →
  det (minorW V G H i j) ≡ + 0 → det (λ a b → V (i a) (j b)) ≡ + 0
minor-zero-⇒ V G G′ H H′ hG hH i j eq =
  sq-zero (det (λ a b → V (i a) (j b)))
    (P.trans (det-inverse-back V G G′ H H′ hG hH i j)
    (P.trans (P.cong (λ z → (det (bdiag (λ c → G′ (i c))) * det (bdiag (λ c → H′ (j c)))) * z) eq)
             (ZP.*-zeroʳ (det (bdiag (λ c → G′ (i c))) * det (bdiag (λ c → H′ (j c)))))))
