{-# OPTIONS --safe --without-K #-}
-- Flattening rank of the unit (wire) tensor ⟨m⟩ = Σ_{i<m} eᵢ ⊗ ⋯ ⊗ eᵢ at an arbitrary cut of its legs.
--
-- Let `unit m ds` be ⟨m⟩ on the legs `ds` (all of dimension m) and b a cut of them.
--
--   rank-unit-cut         rk b ⟨m⟩ ≡ m   if b has a row leg and a column leg (`hasT b ≡ true`, `hasF b ≡ true`)
--   rank-unit-all-rows    rk b ⟨m⟩ ≤ 1   if every leg is a row (`hasF b ≡ false`)
--   rank-unit-all-cols    rk b ⟨m⟩ ≤ 1   if every leg is a column (`hasT b ≡ false`)
--   rank-unit-positive    1 ≤ rk b ⟨m⟩   if m ≥ 1 and there is a leg
--   rank-unit-≤           rk b ⟨m⟩ ≤ m   at every cut
--
-- Upper bounds: `Arithmetic.TensorFlatteningPure.rank-eval`, `Arithmetic.RationalRankEntry.rank-rows/cols`.
-- Lower bound for a separating cut: the m × m identity block at rows (x, …, x), columns (y, …, y), because
-- ⟨m⟩ at this index is Σ_k δ(k,x)·δ(k,y) = δ(x,y) (δ² = δ).  This is the diagonal normalisation of
-- the flattening rank, Strassen, *The asymptotic spectrum of tensors* (1988), §2.
module Arithmetic.UnitCutRank where

open import Data.Nat.Base using (ℕ; zero; suc; _≤_)
open import Data.Nat.Properties using (≤-antisym; ≤-trans; ≤-reflexive)
open import Data.Bool.Base using (Bool; true; false)
open import Data.List.Base using (List; []; _∷_; map)
open import Data.Fin.Base using (Fin) renaming (zero to fz)
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _*_)
import Data.Rational.Properties as Q
open import Algebra.Bundles using (CommutativeRing)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Tensor.Index using (Shape; Index)
open import Arithmetic.TensorFlattening using (QS; QR; Sel; inS; outS; merge; size; rk; rk-cert)
open import Arithmetic.TensorFlatteningPure using (rank-eval; rk-positive)
open import Arithmetic.RationalRankEntry using (rank-rows; rank-cols)
open import Arithmetic.CopyRestriction QS using (unit; labels; diagonal; unit-entry)
open import Arithmetic.RankPriceWire using (rk-identity-block; I-sym)
open import Arithmetic.RankPriceDiagonal using (I-self; I-idem)
open import Tensor.Decomposition QS using (value)
open import Tensor.Finite QS using (Tensor)
open import Matrix.Base (CommutativeRing.semiring QR) using (I; sum; sum-cong-≋; delta-right)

module _ {m : ℕ} where

  ----------------------------------------------------------------------
  -- Constant indices: x on every row leg, y on every column leg

  rows : ∀ ds (b : Sel (labels m ds)) → Fin m → Index (inS (labels m ds) b)
  rows []       tt          x = tt
  rows (d ∷ ds) (true  , b) x = x , rows ds b x
  rows (d ∷ ds) (false , b) x = rows ds b x

  cols : ∀ ds (b : Sel (labels m ds)) → Fin m → Index (outS (labels m ds) b)
  cols []       tt          y = tt
  cols (d ∷ ds) (true  , b) y = cols ds b y
  cols (d ∷ ds) (false , b) y = y , cols ds b y

  -- The factor of ⟨m⟩'s term k: one δ(k, x) per row leg, one δ(k, y) per column leg.
  W : ∀ ds → Sel (labels m ds) → Fin m → Fin m → Fin m → ℚ
  W []       tt          k x y = 1ℚ
  W (d ∷ ds) (true  , b) k x y = I k x * W ds b k x y
  W (d ∷ ds) (false , b) k x y = I k y * W ds b k x y

  term : ∀ ds (b : Sel (labels m ds)) k x y →
    value (diagonal {m} ds k) (merge (labels m ds) b (rows ds b x) (cols ds b y)) ≡ W ds b k x y
  term []       tt          k x y = refl
  term (d ∷ ds) (true  , b) k x y = cong (I k x *_) (term ds b k x y)
  term (d ∷ ds) (false , b) k x y = cong (I k y *_) (term ds b k x y)

  -- ⟨m⟩ at the merged index of (rows x, cols y).
  entry : ∀ ds (b : Sel (labels m ds)) x y →
    unit m ds (merge (labels m ds) b (rows ds b x) (cols ds b y)) ≡ sum {m} (λ k → W ds b k x y)
  entry ds b x y = sum-cong-≋ {m} (λ k → term ds b k x y)

  ----------------------------------------------------------------------
  -- W for a cut with a row leg and a column leg is δ(k,x)·δ(k,y)

  hasT hasF : ∀ {ds} → Sel ds → Bool
  hasT {[]}    tt          = false
  hasT {_ ∷ _} (true  , b) = true
  hasT {_ ∷ _} (false , b) = hasT b
  hasF {[]}    tt          = false
  hasF {_ ∷ _} (true  , b) = hasF b
  hasF {_ ∷ _} (false , b) = true

  -- the factor contributed by a nonempty / empty set of legs
  TF : Bool → ℚ → ℚ
  TF true  a = a
  TF false a = 1ℚ

  idem-absorb : ∀ (a r : ℚ) → a * a ≡ a → a * (a * r) ≡ a * r
  idem-absorb a r e = trans (sym (Q.*-assoc a a r)) (cong (_* r) e)

  s₁ : ∀ t (a r : ℚ) → a * a ≡ a → a * (TF t a * r) ≡ a * r
  s₁ true  a r e = idem-absorb a r e
  s₁ false a r e = cong (a *_) (Q.*-identityˡ r)

  s₂ : ∀ f (c A : ℚ) → c * c ≡ c → c * (A * TF f c) ≡ A * c
  s₂ true  c A e = trans (cong (c *_) (Q.*-comm A c)) (trans (idem-absorb c A e) (Q.*-comm c A))
  s₂ false c A e = trans (cong (c *_) (Q.*-identityʳ A)) (Q.*-comm c A)

  W-collapse : ∀ ds (b : Sel (labels m ds)) k x y →
    W ds b k x y ≡ TF (hasT b) (I k x) * TF (hasF b) (I k y)
  W-collapse []       tt          k x y = sym (Q.*-identityˡ 1ℚ)
  W-collapse (d ∷ ds) (true  , b) k x y =
    trans (cong (I k x *_) (W-collapse ds b k x y)) (s₁ (hasT b) (I k x) (TF (hasF b) (I k y)) (I-idem k x))
  W-collapse (d ∷ ds) (false , b) k x y =
    trans (cong (I k y *_) (W-collapse ds b k x y)) (s₂ (hasF b) (I k y) (TF (hasT b) (I k x)) (I-idem k y))

  ----------------------------------------------------------------------
  -- Separating cuts

  mixed : ∀ ds (b : Sel (labels m ds)) → hasT b ≡ true → hasF b ≡ true → ∀ x y →
    unit m ds (merge (labels m ds) b (rows ds b x) (cols ds b y)) ≡ I x y
  mixed ds b ht hf x y = trans (entry ds b x y)
    (trans (sum-cong-≋ {m} (λ k → trans (W-collapse ds b k x y)
             (cong₂ (λ s t → TF s (I k x) * TF t (I k y)) ht hf)))
    (trans (delta-right y (λ k → I k x)) (I-sym y x)))

  -- Every cut has rank at most m.
  rank-unit-≤ : ∀ ds (b : Sel (labels m ds)) → rk b (unit m ds) ≤ m
  rank-unit-≤ ds b = rank-eval b (diagonal ds)

  rank-unit-cut : ∀ ds (b : Sel (labels m ds)) → hasT b ≡ true → hasF b ≡ true →
    rk b (unit m ds) ≡ m
  rank-unit-cut ds b ht hf = ≤-antisym (rank-unit-≤ ds b)
    (rk-identity-block b (unit m ds) m (rows ds b) (cols ds b) (mixed ds b ht hf))

  ----------------------------------------------------------------------
  -- One-sided cuts: the flattening is a row or a column vector

  size-outS : ∀ ds (b : Sel (labels m ds)) → hasF b ≡ false → size (outS (labels m ds) b) ≡ 1
  size-outS []       tt          _ = refl
  size-outS (d ∷ ds) (true  , b) h = size-outS ds b h
  size-outS (d ∷ ds) (false , b) ()

  size-inS : ∀ ds (b : Sel (labels m ds)) → hasT b ≡ false → size (inS (labels m ds) b) ≡ 1
  size-inS []       tt          _ = refl
  size-inS (d ∷ ds) (true  , b) ()
  size-inS (d ∷ ds) (false , b) h = size-inS ds b h

  rank-unit-all-rows : ∀ ds (b : Sel (labels m ds)) → hasF b ≡ false → rk b (unit m ds) ≤ 1
  rank-unit-all-rows ds b h = ≤-trans (rank-cols (rk-cert b (unit m ds)))
    (≤-reflexive (size-outS ds b h))

  rank-unit-all-cols : ∀ ds (b : Sel (labels m ds)) → hasT b ≡ false → rk b (unit m ds) ≤ 1
  rank-unit-all-cols ds b h = ≤-trans (rank-rows (rk-cert b (unit m ds)))
    (≤-reflexive (size-inS ds b h))

  -- ⟨m⟩ has the entry 1 on the diagonal, so every cut has rank ≥ 1 when m ≥ 1 and there is a leg.
  diag-index : ∀ ds → Fin m → Index (labels m ds)
  diag-index []       x = tt
  diag-index (d ∷ ds) x = x , diag-index ds x

  diag-value : ∀ ds (x : Fin m) → value (diagonal {m} ds x) (diag-index ds x) ≡ 1ℚ
  diag-value []       x = refl
  diag-value (d ∷ ds) x = trans (cong₂ _*_ (I-self x) (diag-value ds x)) (Q.*-identityˡ 1ℚ)

  rank-unit-positive : ∀ d ds (b : Sel (labels m (d ∷ ds))) → Fin m → 1 ≤ rk b (unit m (d ∷ ds))
  rank-unit-positive d ds b x = rk-positive b (unit m (d ∷ ds)) λ z →
    absurd (trans (sym (trans (unit-entry {m} {d} {ds} x (diag-index ds x)) (diag-value ds x)))
                  (z (x , diag-index ds x)))
    where
    absurd : 1ℚ ≡ 0ℚ → _
    absurd ()
