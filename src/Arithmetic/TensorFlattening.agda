{-# OPTIONS --safe --without-K #-}
-- Flattening of a rational tensor along a subset of its legs.
--
-- A selection `Sel ds` marks each leg of the shape ds as a row leg (true) or a column leg (false).
-- `inS ds bs` and `outS ds bs` are the shapes of the row legs and of the column legs, and
-- `merge` interleaves a row index and a column index into an index of ds (`merge-rows-cols`,
-- `rows-merge`, `cols-merge`).  The flattening of T is the matrix
--
--   flatI bs T r c = T (merge r c)           on index types,
--   Flat bs T      = flatI bs T ∘ (enum, enum)   with rows Fin (size (inS ds bs)),
--
-- the matrix T_{G | rest} of T. T. Eto, *The Integers We Thought We Knew*, v1, Definition 3.2
-- (flattening ranks as preflats), https://hexagonmath.org/pdf/2612.04265v1#page=9 .
-- Strassen, *The asymptotic spectrum of tensors* (1988), §2 (flattening ranks).
-- `enum : Fin (size ds) → Index ds` is a bijection (`enum-idx`) that turns sums over Fin into sums
-- over indices (`sum-enum`): the dictionary between the dependent-tuple tensors of
-- `Tensor.Finite` and the Fin-indexed matrices of `Matrix.Base`.
module Arithmetic.TensorFlattening where

open import Data.Bool.Base using (Bool; true; false)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc) renaming (_*_ to _×ₙ_)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.Fin.Base using (Fin; zero; suc; combine; remQuot)
open import Data.Fin.Properties using (remQuot-combine; combine-remQuot)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (⊤; tt)
open import Data.Rational.Base using (ℚ; 1ℚ; _*_)
import Data.Rational.Properties as Q
open import Algebra.Bundles using (CommutativeRing; CommutativeSemiring)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Tensor.Index using (Shape; Index)
open import Arithmetic.RationalRank using (Rank)
open import Arithmetic.RationalRankCompute using (rank-value; rank-certificate)

QR : CommutativeRing _ _
QR = Q.+-*-commutativeRing

QS : CommutativeSemiring _ _
QS = CommutativeRing.commutativeSemiring QR

open import Tensor.Finite QS using (Tensor; Matrix; Maps; _∷_; []; act; tail-at; sum; sum-cong-≋; ∑-comm; *-distribˡ-sum; *-distribʳ-sum; _·_; _≋_)
open import Matrix.Kronecker QS using (sum-combine)

------------------------------------------------------------------------
-- Sums over indices

sumI : ∀ ds → (Index ds → ℚ) → ℚ
sumI [] f = f tt
sumI (d ∷ ds) f = sum {d} (λ i → sumI ds (λ is → f (i , is)))

-- A sum over a leg commutes with a sum over indices.
sumI-swap : ∀ ds {d} (g : Fin d → Index ds → ℚ) →
  sum {d} (λ i → sumI ds (g i)) ≡ sumI ds (λ x → sum {d} (λ i → g i x))
sumI-swap [] g = refl
sumI-swap (e ∷ ds) {d} g = trans
  (∑-comm {d} {e} (λ i j → sumI ds (λ is → g i (j , is))))
  (sum-cong-≋ {e} (λ j → sumI-swap ds {d} (λ i is → g i (j , is))))

sumI-cong : ∀ ds {f g : Index ds → ℚ} → (∀ x → f x ≡ g x) → sumI ds f ≡ sumI ds g
sumI-cong [] e = e tt
sumI-cong (d ∷ ds) e = sum-cong-≋ {d} (λ i → sumI-cong ds (λ is → e (i , is)))

------------------------------------------------------------------------
-- Selections

Sel : Shape → Set
Sel [] = ⊤
Sel (d ∷ ds) = Bool × Sel ds

inS outS : ∀ ds → Sel ds → Shape
inS [] tt = []
inS (d ∷ ds) (true , bs) = d ∷ inS ds bs
inS (d ∷ ds) (false , bs) = inS ds bs
outS [] tt = []
outS (d ∷ ds) (true , bs) = outS ds bs
outS (d ∷ ds) (false , bs) = d ∷ outS ds bs

merge : ∀ ds (bs : Sel ds) → Index (inS ds bs) → Index (outS ds bs) → Index ds
merge [] tt tt tt = tt
merge (d ∷ ds) (true , bs) (i , r) c = i , merge ds bs r c
merge (d ∷ ds) (false , bs) r (j , c) = j , merge ds bs r c

rowsOf : ∀ ds (bs : Sel ds) → Index ds → Index (inS ds bs)
rowsOf [] tt tt = tt
rowsOf (d ∷ ds) (true , bs) (i , x) = i , rowsOf ds bs x
rowsOf (d ∷ ds) (false , bs) (j , x) = rowsOf ds bs x

colsOf : ∀ ds (bs : Sel ds) → Index ds → Index (outS ds bs)
colsOf [] tt tt = tt
colsOf (d ∷ ds) (true , bs) (i , x) = colsOf ds bs x
colsOf (d ∷ ds) (false , bs) (j , x) = j , colsOf ds bs x

rows-merge : ∀ ds bs r c → rowsOf ds bs (merge ds bs r c) ≡ r
rows-merge [] tt tt tt = refl
rows-merge (d ∷ ds) (true , bs) (i , r) c = cong (i ,_) (rows-merge ds bs r c)
rows-merge (d ∷ ds) (false , bs) r (j , c) = rows-merge ds bs r c

cols-merge : ∀ ds bs r c → colsOf ds bs (merge ds bs r c) ≡ c
cols-merge [] tt tt tt = refl
cols-merge (d ∷ ds) (true , bs) (i , r) c = cols-merge ds bs r c
cols-merge (d ∷ ds) (false , bs) r (j , c) = cong (j ,_) (cols-merge ds bs r c)

merge-split : ∀ ds bs x → merge ds bs (rowsOf ds bs x) (colsOf ds bs x) ≡ x
merge-split [] tt tt = refl
merge-split (d ∷ ds) (true , bs) (i , x) = cong (i ,_) (merge-split ds bs x)
merge-split (d ∷ ds) (false , bs) (j , x) = cong (j ,_) (merge-split ds bs x)

-- A sum over indices is a double sum over the row and column indices.
sumI-merge : ∀ ds bs (f : Index ds → ℚ) →
  sumI ds f ≡ sumI (inS ds bs) (λ r → sumI (outS ds bs) (λ c → f (merge ds bs r c)))
sumI-merge [] tt f = refl
sumI-merge (d ∷ ds) (true , bs) f = sum-cong-≋ {d} (λ i → sumI-merge ds bs (λ x → f (i , x)))
sumI-merge (d ∷ ds) (false , bs) f =
  trans (sum-cong-≋ {d} (λ i → sumI-merge ds bs (λ x → f (i , x))))
    (sumI-swap (inS ds bs) {d} (λ i r → sumI (outS ds bs) (λ c → f (i , merge ds bs r c))))

------------------------------------------------------------------------
-- Indices as numbers

size : Shape → ℕ
size [] = 1
size (d ∷ ds) = d ×ₙ size ds

enum : ∀ ds → Fin (size ds) → Index ds
enum [] k = tt
enum (d ∷ ds) k = proj₁ (remQuot {d} (size ds) k) , enum ds (proj₂ (remQuot {d} (size ds) k))

idx : ∀ ds → Index ds → Fin (size ds)
idx [] tt = zero
idx (d ∷ ds) (i , x) = combine i (idx ds x)

enum-combine : ∀ d ds i k → enum (d ∷ ds) (combine {d} {size ds} i k) ≡ (i , enum ds k)
enum-combine d ds i k = cong (λ p → proj₁ p , enum ds (proj₂ p)) (remQuot-combine {d} {size ds} i k)

enum-idx : ∀ ds x → enum ds (idx ds x) ≡ x
enum-idx [] tt = refl
enum-idx (d ∷ ds) (i , x) = trans (enum-combine d ds i (idx ds x)) (cong (i ,_) (enum-idx ds x))

sum-enum : ∀ ds (f : Index ds → ℚ) → sum {size ds} (λ k → f (enum ds k)) ≡ sumI ds f
sum-enum [] f = Q.+-identityʳ (f tt)
sum-enum (d ∷ ds) f = trans (sum-combine d {size ds} (λ k → f (enum (d ∷ ds) k)))
  (sum-cong-≋ {d} (λ i → trans
    (sum-cong-≋ {size ds} (λ k → cong f (enum-combine d ds i k)))
    (sum-enum ds (λ x → f (i , x)))))

------------------------------------------------------------------------
-- Flattening

flatI : ∀ {ds} (bs : Sel ds) → Tensor ds → Index (inS ds bs) → Index (outS ds bs) → ℚ
flatI {ds} bs T r c = T (merge ds bs r c)

Flat : ∀ {ds} (bs : Sel ds) → Tensor ds → Matrix (size (inS ds bs)) (size (outS ds bs))
Flat {ds} bs T i j = flatI bs T (enum (inS ds bs) i) (enum (outS ds bs) j)

-- The rank of the flattening.  It is abstract so that conversion checking never evaluates the
-- search of `rank-value`; `rk-computes` exposes the definition for executable examples.
abstract
  rk : ∀ {ds} → Sel ds → Tensor ds → ℕ
  rk bs T = rank-value (Flat bs T)

  rk-cert : ∀ {ds} (bs : Sel ds) (T : Tensor ds) → Rank (Flat bs T) (rk bs T)
  rk-cert bs T = rank-certificate (Flat bs T)

  rk-computes : ∀ {ds} (bs : Sel ds) (T : Tensor ds) → rk bs T ≡ rank-value (Flat bs T)
  rk-computes bs T = refl

------------------------------------------------------------------------
-- Flattening commutes with the legwise action
--
--   flat_G (act As T) = L · flat_G T · Rᵀ,   L = ⊗_{k ∈ G} A_k,  R = ⊗_{k ∉ G} A_k.

retarget : ∀ {es ds} → Maps es ds → Sel ds → Sel es
retarget [] tt = tt
retarget (A ∷ As) (b , bs) = b , retarget As bs

-- The Kronecker product of the leg maps on the row legs, resp. the column legs.
Lm : ∀ {es ds} (As : Maps es ds) (bs : Sel ds) →
  Index (inS es (retarget As bs)) → Index (inS ds bs) → ℚ
Lm [] tt tt tt = 1ℚ
Lm (A ∷ As) (true , bs) (j , r) (i , r′) = A j i * Lm As bs r r′
Lm (A ∷ As) (false , bs) r r′ = Lm As bs r r′

Rm : ∀ {es ds} (As : Maps es ds) (bs : Sel ds) →
  Index (outS es (retarget As bs)) → Index (outS ds bs) → ℚ
Rm [] tt tt tt = 1ℚ
Rm (A ∷ As) (true , bs) c c′ = Rm As bs c c′
Rm (A ∷ As) (false , bs) (j , c) (i , c′) = A j i * Rm As bs c c′

sumI-scale : ∀ ds a (f : Index ds → ℚ) → a * sumI ds f ≡ sumI ds (λ x → a * f x)
sumI-scale [] a f = refl
sumI-scale (d ∷ ds) a f = trans (*-distribˡ-sum {d} a (λ i → sumI ds (λ is → f (i , is))))
  (sum-cong-≋ {d} (λ i → sumI-scale ds a (λ is → f (i , is))))

private
  id₁ : ∀ a l t r → a * ((l * t) * r) ≡ ((a * l) * t) * r
  id₁ a l t r = trans (sym (Q.*-assoc a (l * t) r)) (cong (_* r) (sym (Q.*-assoc a l t)))

  id₂ : ∀ a l t r → a * ((l * t) * r) ≡ (l * t) * (a * r)
  id₂ a l t r = trans (Q.*-comm a ((l * t) * r))
    (trans (Q.*-assoc (l * t) r a) (cong ((l * t) *_) (Q.*-comm r a)))

flat-act : ∀ {es ds} (As : Maps es ds) (bs : Sel ds) (T : Tensor ds) r c →
  flatI (retarget As bs) (act As T) r c ≡
  sumI (inS ds bs) (λ r′ → sumI (outS ds bs) (λ c′ → (Lm As bs r r′ * flatI bs T r′ c′) * Rm As bs c c′))
flat-act [] tt T tt tt = sym (trans (cong (_* 1ℚ) (Q.*-identityˡ (T tt))) (Q.*-identityʳ (T tt)))
flat-act {ds = d ∷ ds} (A ∷ As) (true , bs) T (j , r) c =
  sum-cong-≋ {d} (λ i → trans
    (cong (A j i *_) (flat-act As bs (tail-at T i) r c))
    (trans (sumI-scale (inS ds bs) (A j i) _)
      (sumI-cong (inS ds bs) (λ r′ → trans (sumI-scale (outS ds bs) (A j i) _)
        (sumI-cong (outS ds bs) (λ c′ → id₁ (A j i) (Lm As bs r r′) (T (i , merge ds bs r′ c′)) (Rm As bs c c′)))))))
flat-act {ds = d ∷ ds} (A ∷ As) (false , bs) T r (j , c) =
  trans (sum-cong-≋ {d} (λ i → trans
    (cong (A j i *_) (flat-act As bs (tail-at T i) r c))
    (trans (sumI-scale (inS ds bs) (A j i) _)
      (sumI-cong (inS ds bs) (λ r′ → trans (sumI-scale (outS ds bs) (A j i) _)
        (sumI-cong (outS ds bs) (λ c′ → id₂ (A j i) (Lm As bs r r′) (T (i , merge ds bs r′ c′)) (Rm As bs c c′))))))))
    (sumI-swap (inS ds bs) {d} (λ i r′ → sumI (outS ds bs)
      (λ c′ → (Lm As bs r r′ * T (i , merge ds bs r′ c′)) * (A j i * Rm As bs c c′))) )

-- The leg maps as matrices: L on the row legs, Rᵀ on the column legs.
Lhat : ∀ {es ds} (As : Maps es ds) (bs : Sel ds) →
  Matrix (size (inS es (retarget As bs))) (size (inS ds bs))
Lhat {es} {ds} As bs i i′ = Lm As bs (enum (inS es (retarget As bs)) i) (enum (inS ds bs) i′)

Rhat : ∀ {es ds} (As : Maps es ds) (bs : Sel ds) →
  Matrix (size (outS ds bs)) (size (outS es (retarget As bs)))
Rhat {es} {ds} As bs c′ c = Rm As bs (enum (outS es (retarget As bs)) c) (enum (outS ds bs) c′)

-- (L · A) · R at index types.
triple : ∀ {m n p q : Shape} (X : Index m → Index n → ℚ) (Y : Index n → Index p → ℚ)
  (Z : Index p → Index q → ℚ) (i : Fin (size m)) (j : Fin (size q)) →
  (((λ a b → X (enum m a) (enum n b)) · (λ a b → Y (enum n a) (enum p b))) ·
    (λ a b → Z (enum p a) (enum q b))) i j ≡
  sumI n (λ l → sumI p (λ k → (X (enum m i) l * Y l k) * Z k (enum q j)))
triple {m} {n} {p} {q} X Y Z i j =
  trans (sum-cong-≋ {size p} (λ k → *-distribʳ-sum {size n} (Z (enum p k) (enum q j))
      (λ l → X (enum m i) (enum n l) * Y (enum n l) (enum p k))))
    (trans (∑-comm {size p} {size n}
      (λ k l → (X (enum m i) (enum n l) * Y (enum n l) (enum p k)) * Z (enum p k) (enum q j)))
    (trans (sum-enum n (λ l → sum {size p} (λ k →
        (X (enum m i) l * Y l (enum p k)) * Z (enum p k) (enum q j))))
      (sumI-cong n (λ l → sum-enum p (λ k → (X (enum m i) l * Y l k) * Z k (enum q j))))))
