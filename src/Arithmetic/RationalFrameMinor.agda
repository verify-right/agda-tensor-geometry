{-# OPTIONS --safe --without-K #-}
-- Full-block minors of a rational frame lift (task D14, rational determinant identity).
--
-- This is the ℚ counterpart of `Arithmetic.FrameBlockMinor` and `Arithmetic.FrameBlockDet`.
-- Setting. V is a rational m × m′ matrix. Row frames G_j and column frames H_i are 2 × 2 rational
-- matrices (no inverse assumed here). The lift has blocks W(row j, column i) = v_ji · G_j H_i.
-- Selections are block maps i : Fin r → Fin m and j : Fin r → Fin m′; the full-block minor
-- `minorW` is the 2r × 2r submatrix on the rows i ⊠ id and the columns j ⊠ id.
--
-- Results.
--   (R1) `factor`: minorW = bdiag(G∘i) · (V ⊗ I₂)|_{i,j} · bdiag(H∘j).
--   (R2) `full-minor-det`: det minorW = (det bdiag(G∘i) · det bdiag(H∘j)) · det(V_{i,j})².
--   (R3) `full-minor-det-Π`: the same with det bdiag(G∘i) = Π_a det G(i a), det bdiag(H∘j) = Π_b det H(j b),
--        where Π is the ordered product `Π` of `Arithmetic.FrameBlockDet`, copied here for ℚ.
-- No hypothesis is used. Only ℚ is treated. The valuation statement is a separate step.
-- Reference for the block determinant: R. Horn and C. Johnson, Matrix Analysis, 2nd ed., §0.8.5.
module Arithmetic.RationalFrameMinor where

open import Algebra.Bundles using (CommutativeRing)
import Data.Nat.Base as ℕ
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base as Fin using (Fin; combine; remQuot)
open import Data.Fin.Properties using (combine-remQuot; remQuot-combine)
open import Data.Product.Base using (proj₁; proj₂)
open import Data.Rational.Base using (ℚ; _*_; 1ℚ)
import Data.Rational.Properties as QP
open import Relation.Binary.PropositionalEquality using (_≡_)
import Relation.Binary.PropositionalEquality as P
open import Algebra.Properties.Semiring.Exp (CommutativeRing.semiring QP.+-*-commutativeRing) using (_^_)
open import Matrix.Base (CommutativeRing.semiring QP.+-*-commutativeRing)
  using (Matrix; _·_; _≋_; I; sum; sum-cong-≋; delta-left; delta-right; ∑-comm; *-distribˡ-sum)
open import Matrix.Kronecker (CommutativeRing.commutativeSemiring QP.+-*-commutativeRing)
  using (_⊗_; entry; sum-combine; by-pairs; I-combine)
open import Matrix.Determinant QP.+-*-commutativeRing using (det; det-mul; det-cong; det-identity)
open import Matrix.KroneckerMinor QP.+-*-commutativeRing using (_⊠_; ⊠-combine; det-minor-⊗)
open import Matrix.BlockDiagonal QP.+-*-commutativeRing using (bd)
open import Matrix.DeterminantBlockDiagonal QP.+-*-commutativeRing using (det-bd; bd-ll; bd-lr; bd-rl; bd-rr)

idF : Fin 2 → Fin 2
idF c = c

------------------------------------------------------------------------
-- Ring identities (commutativity and associativity only)

ring-swap : ∀ x y z → x * (y * z) ≡ (y * x) * z
ring-swap x y z = P.trans (P.sym (QP.*-assoc x y z)) (P.cong (_* z) (QP.*-comm x y))

ring-shuffle : ∀ x y z → x * (y * z) ≡ (x * z) * y
ring-shuffle x y z = P.trans (P.cong (x *_) (QP.*-comm y z)) (P.sym (QP.*-assoc x z y))

ring-commute : ∀ x y z → (x * y) * z ≡ (x * z) * y
ring-commute x y z = P.trans (QP.*-assoc x y z) (ring-shuffle x y z)

------------------------------------------------------------------------
-- Block coordinates and block diagonal matrices (as in `Arithmetic.FrameBlockMinor`)

blk : ∀ {r} → Fin (r ℕ.* 2) → Fin r
blk {r} x = proj₁ (remQuot {r} 2 x)

sub : ∀ {r} → Fin (r ℕ.* 2) → Fin 2
sub {r} x = proj₂ (remQuot {r} 2 x)

blk-combine : ∀ {r} (a : Fin r) (s : Fin 2) → blk {r} (combine a s) ≡ a
blk-combine a s = P.cong proj₁ (remQuot-combine {k = 2} a s)

sub-combine : ∀ {r} (a : Fin r) (s : Fin 2) → sub {r} (combine a s) ≡ s
sub-combine a s = P.cong proj₂ (remQuot-combine {k = 2} a s)

x-split : ∀ {n} (x : Fin (n ℕ.* 2)) → combine (blk {n} x) (sub {n} x) ≡ x
x-split {n} x = combine-remQuot {n} 2 x

bdiag : ∀ {r} → (Fin r → Matrix 2 2) → Matrix (r ℕ.* 2) (r ℕ.* 2)
bdiag {r} F x y = I (blk {r} x) (blk {r} y) * F (blk {r} x) (sub {r} x) (sub {r} y)

bdiag-combine : ∀ {r} (F : Fin r → Matrix 2 2) (a c : Fin r) (s u : Fin 2) →
  bdiag F (combine a s) (combine c u) ≡ I a c * F a s u
bdiag-combine F a c s u
  rewrite blk-combine a s | blk-combine c u | sub-combine a s | sub-combine c u = P.refl

frameLift : ∀ {m m′} → Matrix m m′ → (Fin m → Matrix 2 2) → (Fin m′ → Matrix 2 2) →
  Matrix (m ℕ.* 2) (m′ ℕ.* 2)
frameLift {m} {m′} V G H x y = V (blk {m} x) (blk {m′} y) * (G (blk {m} x) · H (blk {m′} y)) (sub {m} x) (sub {m′} y)

minorW : ∀ {m m′ r} → Matrix m m′ → (Fin m → Matrix 2 2) → (Fin m′ → Matrix 2 2) →
  (Fin r → Fin m) → (Fin r → Fin m′) → Matrix (r ℕ.* 2) (r ℕ.* 2)
minorW V G H i j x y = frameLift V G H ((i ⊠ idF) x) ((j ⊠ idF) y)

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
-- Sums over block indices

delta-scale : ∀ {r} (a : Fin r) (k : ℚ) (f : Fin r → ℚ) →
  sum (λ c → (I a c * k) * f c) ≡ k * f a
delta-scale a k f =
  P.trans (sum-cong-≋ (λ c → QP.*-assoc (I a c) k (f c))) (delta-left a (λ c → k * f c))

row-sum : ∀ {r} (F : Fin r → Matrix 2 2) (g : Fin (r ℕ.* 2) → ℚ) (a : Fin r) (s : Fin 2) →
  sum (λ y → bdiag F (combine a s) y * g y) ≡ sum (λ u → F a s u * g (combine a u))
row-sum {r} F g a s =
  P.trans (sum-combine r (λ y → bdiag F (combine a s) y * g y))
  (P.trans (sum-cong-≋ (λ c → sum-cong-≋ (λ u →
              P.cong (_* g (combine c u)) (bdiag-combine F a c s u))))
  (P.trans (∑-comm (λ c u → (I a c * F a s u) * g (combine c u)))
           (sum-cong-≋ (λ u → delta-scale a (F a s u) (λ c → g (combine c u))))))

col-sum : ∀ {r} (F : Fin r → Matrix 2 2) (g : Fin (r ℕ.* 2) → ℚ) (b : Fin r) (t : Fin 2) →
  sum (λ y → g y * bdiag F y (combine b t)) ≡ sum (λ v → g (combine b v) * F b v t)
col-sum {r} F g b t =
  P.trans (sum-combine r (λ y → g y * bdiag F y (combine b t)))
  (P.trans (sum-cong-≋ (λ c → sum-cong-≋ (λ v →
              P.trans (P.cong (g (combine c v) *_) (bdiag-combine F c b v t))
                      (ring-shuffle (g (combine c v)) (I c b) (F c v t)))))
  (P.trans (∑-comm (λ c v → (g (combine c v) * F c v t) * I c b))
           (sum-cong-≋ (λ v → delta-right b (λ c → g (combine c v) * F c v t)))))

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
-- (R1) Factorization

factor : ∀ {m m′ r} (V : Matrix m m′) (G : Fin m → Matrix 2 2) (H : Fin m′ → Matrix 2 2)
  (i : Fin r → Fin m) (j : Fin r → Fin m′) →
  minorW V G H i j ≋ ((bdiag (λ c → G (i c)) · mid V i j) · bdiag (λ c → H (j c)))
factor V G H i j = by-pairs λ a b s t →
  P.trans (frameLift-combine V G H i j a b s t)
  (P.trans (*-distribˡ-sum (V (i a) (j b)) (λ v → G (i a) s v * H (j b) v t))
  (P.trans (sum-cong-≋ (λ v → P.sym (QP.*-assoc (V (i a) (j b)) (G (i a) s v) (H (j b) v t))))
  (P.trans (sum-cong-≋ (λ v → P.sym (P.cong (_* H (j b) v t) (am-entry V G i j a b s v))))
  (P.sym (col-sum (λ c → H (j c)) (λ y → (bdiag (λ c → G (i c)) · mid V i j) (combine a s) y) b t)))))

------------------------------------------------------------------------
-- Product of block determinants (as `Arithmetic.FrameBlockDet`)

Π : ∀ r → (Fin r → ℚ) → ℚ
Π zero f = 1ℚ
Π (suc r) f = f Fin.zero * Π r (λ a → f (Fin.suc a))

head-combine : ∀ {r} (F : Fin (suc r) → Matrix 2 2) (a b : Fin (suc r)) (s t : Fin 2) →
  bdiag F (combine a s) (combine b t) ≡
  bd (F Fin.zero) (bdiag (λ c → F (Fin.suc c))) (combine a s) (combine b t)
head-combine F Fin.zero Fin.zero s t =
  P.trans (bdiag-combine F Fin.zero Fin.zero s t)
  (P.trans (QP.*-identityˡ (F Fin.zero s t))
           (P.sym (bd-ll (F Fin.zero) (bdiag (λ c → F (Fin.suc c))) s t)))
head-combine F Fin.zero (Fin.suc b) s t =
  P.trans (bdiag-combine F Fin.zero (Fin.suc b) s t)
  (P.trans (QP.*-zeroˡ (F Fin.zero s t))
           (P.sym (bd-lr (F Fin.zero) (bdiag (λ c → F (Fin.suc c))) s (combine b t))))
head-combine F (Fin.suc a) Fin.zero s t =
  P.trans (bdiag-combine F (Fin.suc a) Fin.zero s t)
  (P.trans (QP.*-zeroˡ (F (Fin.suc a) s t))
           (P.sym (bd-rl (F Fin.zero) (bdiag (λ c → F (Fin.suc c))) (combine a s) t)))
head-combine F (Fin.suc a) (Fin.suc b) s t =
  P.trans (bdiag-combine F (Fin.suc a) (Fin.suc b) s t)
  (P.sym (P.trans (bd-rr (F Fin.zero) (bdiag (λ c → F (Fin.suc c))) (combine a s) (combine b t))
                  (bdiag-combine (λ c → F (Fin.suc c)) a b s t)))

bdiag-head : ∀ {r} (F : Fin (suc r) → Matrix 2 2) (x y : Fin (suc r ℕ.* 2)) →
  bdiag F x y ≡ bd (F Fin.zero) (bdiag (λ c → F (Fin.suc c))) x y
bdiag-head {r} F x y =
  P.trans (P.cong₂ (bdiag F) (P.sym (x-split {suc r} x)) (P.sym (x-split {suc r} y)))
  (P.trans (head-combine F (blk {suc r} x) (blk {suc r} y) (sub {suc r} x) (sub {suc r} y))
           (P.cong₂ (bd (F Fin.zero) (bdiag (λ c → F (Fin.suc c)))) (x-split {suc r} x) (x-split {suc r} y)))

bdiag-det : ∀ {r} (F : Fin r → Matrix 2 2) → det (bdiag F) ≡ Π r (λ a → det (F a))
bdiag-det {zero} F = P.trans (det-cong {M = bdiag F} {N = I {zero ℕ.* 2}} (λ ())) (det-identity (zero ℕ.* 2))
bdiag-det {suc r} F =
  P.trans (det-cong (bdiag-head F))
  (P.trans (det-bd (F Fin.zero) (bdiag (λ c → F (Fin.suc c))))
           (P.cong (det (F Fin.zero) *_) (bdiag-det (λ c → F (Fin.suc c)))))

------------------------------------------------------------------------
-- (R2) Determinant of a full-block minor

pow-one : ∀ n → (1ℚ) ^ n ≡ 1ℚ
pow-one zero = P.refl
pow-one (suc n) = P.trans (P.cong (1ℚ *_) (pow-one n)) (QP.*-identityˡ 1ℚ)

mid-det : ∀ {m m′ r} (V : Matrix m m′) (i : Fin r → Fin m) (j : Fin r → Fin m′) →
  det (mid V i j) ≡ det (λ a b → V (i a) (j b)) ^ 2
mid-det {r = r} V i j =
  P.trans (det-minor-⊗ V I i j idF idF)
  (P.trans (P.cong (λ z → det (λ a b → V (i a) (j b)) ^ 2 * z)
                   (P.trans (P.cong (_^ r) (det-identity 2)) (pow-one r)))
           (QP.*-identityʳ _))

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

-- (R3) The block determinants as ordered products of the frame determinants.
full-minor-det-Π : ∀ {m m′ r} (V : Matrix m m′) (G : Fin m → Matrix 2 2) (H : Fin m′ → Matrix 2 2)
  (i : Fin r → Fin m) (j : Fin r → Fin m′) →
  det (minorW V G H i j) ≡ (Π r (λ a → det (G (i a))) * Π r (λ b → det (H (j b)))) *
                            (det (λ a b → V (i a) (j b)) ^ 2)
full-minor-det-Π V G H i j =
  P.trans (full-minor-det V G H i j)
  (P.cong₂ (λ x y → (x * y) * (det (λ a b → V (i a) (j b)) ^ 2))
           (bdiag-det (λ c → G (i c))) (bdiag-det (λ c → H (j c))))
