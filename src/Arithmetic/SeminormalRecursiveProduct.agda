{-# OPTIONS --safe --without-K #-}
-- The product of the seminormal norms by recursion on a growth path.
--
-- For a growth path t : SYT n ν (`Arithmetic.YoungDiagram`) over ℚ put
--     product-rec (nil)        = 1
--     product-rec (grow c t)   = product-rec t · step R k e,     R = the shape without the corner, k = its row, e = its column,
--     step R k e               = ∏_{r < k} Δ/(Δ − 1),   Δ = (R_r − e) + (k − r).
-- R_r is the length of row r of the shape just before the box (e, k) is added.
--
-- Results.
--   * `arm-row-length`:  for a path of the a × k rectangle, the number of entries of row r' smaller than the entry m of a box q
--     (the number L of `Arithmetic.SeminormalTelescope`) is the length of row r' of the shape ν^m of the first m boxes
--     (`Arithmetic.GrowthPathRowLength`).  The case m = n, the last box, is `shape-before`.
--   * `box-product-rec`:  for every partition ν with rows of length ≤ K, product-rec t is the product over the boxes (e, k) of ν of
--     step (ν^m) k e, m the entry of the box.
--   * `ratios-product-rec`:  for a path t of the rectangle, `ratios (toTableau t) ≡ product-rec t`.
--   * `product-rec-product`, `norm-product-rec`:  `Arithmetic.SeminormalPathNorm.Rectangle.product` and `.norm` equal `product-rec`.
-- Proof.  Adding the last box changes the product over the boxes by one factor, the factor of the new box (`box-product-grow`); every other
-- box has the same entry and the same shape ν^m before and after.  The product over boxes is reduced to the one box by
-- `qprod-point`.
-- Numerical test: `examples/python/seminormal_rowlen.py`.
-- References: A. Okounkov, A. Vershik, Selecta Math. 2 (1996) 581–605, revised version https://arxiv.org/abs/math/0503040,
-- Prop. 6.1.  The ratio 1 − 1/D² of the squared norms follows from it and from orthogonality; the product is not stated there.
-- Setting: Chen–Yuan, arXiv:2611.28474v2
-- (theorem numbers not checked here).
module Arithmetic.SeminormalRecursiveProduct where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _∸_; _≤_; _<_)
import Data.Nat.Properties as NP
open import Data.Fin.Base as Fin using (Fin; zero; suc; toℕ; fromℕ<)

open import Data.Fin.Properties using (_<?_; _≟_; toℕ-injective; toℕ<n; toℕ-fromℕ<; suc-injective)
open import Data.Vec.Base using (Vec; lookup)
open import Data.Vec.Properties using (lookup-replicate)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥-elim)
open import Data.Rational.Base using (ℚ; 1ℚ; _*_)
import Data.Rational.Properties as Q
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst; subst₂)
open import Algebra.RationalAMGM using (qprod)
open import Tensor.SpechtColumns using (size)
open import Arithmetic.SpechtVector using (box) renaming (rect to columns)
open import Arithmetic.YoungDiagram hiding (size)
open import Arithmetic.GrowthPathFilling
open import Arithmetic.GrowthPathRowLength
open import Arithmetic.RectangularSYT using (rect)
open import Arithmetic.RectangularGrowthPath using (toTableau; toTableau-entry)
open import Arithmetic.SeminormalProduct using (value; value-yes; value-no; value-cong; qprod-cong; qprod-*; qprod-ones; col; row; col-box; row-box)
open import Arithmetic.SeminormalTelescope using (ratio; ratios; factor; Δ; arm; before?; count; count-cong; count-initial; qprod-box)
import Arithmetic.SeminormalPathNorm as PathNorm

private variable
  a n : ℕ

------------------------------------------------------------------------
-- The recursion

-- ∏_{r < k} Δ/(Δ − 1) for the new box (e, k) added to the shape with the rows R.
step : Vec ℕ a → Fin a → ℕ → ℚ
step R k e = qprod (λ r → value (r <? k) (ratio ((lookup R r ∸ e) ℕ.+ (toℕ k ∸ toℕ r))))

product-rec : ∀ {ν : Partition a} → SYT n ν → ℚ
product-rec (nil _) = 1ℚ
product-rec {ν = ν} (grow {k = k} c t) = product-rec t * step (dec (rows ν) k) k (end (rows ν) k)

------------------------------------------------------------------------
-- A product with one non-trivial factor

qprod-point : ∀ {n} (i : Fin n) (f : Fin n → ℚ) → (∀ j → ¬ j ≡ i → f j ≡ 1ℚ) → qprod f ≡ f i
qprod-point {suc n} zero f h = trans (cong (f zero *_) (qprod-ones (λ j → h (suc j) (λ ())))) (Q.*-identityʳ _)
qprod-point {suc n} (suc i) f h = trans (cong₂ _*_ (h zero (λ ()))
  (qprod-point i (λ j → f (suc j)) (λ j ne → h (suc j) (λ e → ne (suc-injective e))))) (Q.*-identityˡ _)

------------------------------------------------------------------------
-- The product over the boxes

-- The factor of the box in row r and column j: the step that adds it.
box-factor : ∀ {ν : Partition a} → SYT n ν → ℕ → Fin a → ℚ
box-factor t j r = step (shape-at t (entry t r j)) r j

-- The product of the factors of the boxes of ν in the columns j < K.
box-product : ∀ K {ν : Partition a} → SYT n ν → ℚ
box-product K {ν} t = qprod (λ (c : Fin K) → qprod (λ r → value (toℕ c NP.<? lookup (rows ν) r) (box-factor t (toℕ c) r)))

module _ {ν : Partition a} {k : Fin a} (c₀ : Corner (rows ν) k) (t₀ : SYT n (remove ν c₀)) where
  private
    e = end (rows ν) k
    t = grow {ν = ν} c₀ t₀
    S = step (dec (rows ν) k) k e

  -- The new box has the entry n and the shape of the tail before it.
  box-factor-end : box-factor t e k ≡ S
  box-factor-end = trans (cong (λ m → step (shape-at t m) k e) (entry-end {ν = ν} c₀ t₀ (refl , refl)))
    (cong (λ R → step R k e) (trans (shape-grow c₀ t₀ _ NP.≤-refl) (shape-before c₀ t₀)))

  -- Every other box keeps its factor.
  box-factor-below : ∀ {j r} → j < lookup (dec (rows ν) k) r → box-factor t j r ≡ box-factor t₀ j r
  box-factor-below {j} {r} l = trans (cong (λ m → step (shape-at t m) r j) eq)
    (cong (λ R → step R r j) (shape-grow c₀ t₀ _ (NP.<⇒≤ (IsFilling.bound (filling t₀) l))))
    where eq = entry-below {ν = ν} c₀ t₀ l

  -- The box-product grows by the step of the new box.
  box-product-grow : ∀ K → (∀ r → lookup (rows ν) r ≤ K) → box-product K t ≡ box-product K t₀ * S
  box-product-grow K bnd = trans (qprod-cong (λ c → qprod-cong (term c)))
    (trans (qprod-cong (λ c → sym (qprod-* (f c) (δ c)))) (trans (sym (qprod-* (λ c → qprod (f c)) (λ c → qprod (δ c))))
      (cong (box-product K t₀ *_) δ-total)))
    where
    g : Fin K → Fin _ → ℚ
    g c r = value (toℕ c NP.<? lookup (rows ν) r) (box-factor t (toℕ c) r)
    f : Fin K → Fin _ → ℚ
    f c r = value (toℕ c NP.<? lookup (dec (rows ν) k) r) (box-factor t₀ (toℕ c) r)
    δ : Fin K → Fin _ → ℚ
    δ c r = value (r ≟ k) (value (toℕ c NP.≟ e) S)

    off : ∀ c r → ¬ (r ≡ k × toℕ c ≡ e) → g c r ≡ f c r
    off c r ne = go (toℕ c NP.<? lookup (dec (rows ν) k) r)
      where
      go : ∀ d → g c r ≡ value d (box-factor t₀ (toℕ c) r)
      go (yes l) = trans (value-yes (toℕ c NP.<? lookup (rows ν) r) _ (widen c₀ l)) (box-factor-below l)
      go (no ¬l) = value-no (toℕ c NP.<? lookup (rows ν) r) _ (λ lt → split (place c₀ lt))
        where
        split : (r ≡ k × toℕ c ≡ e) ⊎ (toℕ c < lookup (dec (rows ν) k) r) → _
        split (inj₁ h) = ne h
        split (inj₂ l) = ¬l l

    δ-one : ∀ c r → ¬ (r ≡ k × toℕ c ≡ e) → δ c r ≡ 1ℚ
    δ-one c r ne = go (r ≟ k) (toℕ c NP.≟ e)
      where
      go : ∀ (d₁ : Dec (r ≡ k)) (d₂ : Dec (toℕ c ≡ e)) → value d₁ (value d₂ S) ≡ 1ℚ
      go (no _) _ = refl
      go (yes _) (no _) = refl
      go (yes h) (yes h′) = ⊥-elim (ne (h , h′))

    at-corner : ∀ c → toℕ c ≡ e → g c k ≡ f c k * δ c k
    at-corner c ce = trans (trans (value-yes (toℕ c NP.<? lookup (rows ν) k) _ (subst (_< lookup (rows ν) k) (sym ce) (end-in c₀)))
        (subst (λ j → box-factor t j k ≡ S) (sym ce) box-factor-end))
      (sym (trans (cong₂ _*_ (value-no (toℕ c NP.<? lookup (dec (rows ν) k) k) _ (λ l → NP.<-irrefl ce l))
          (trans (value-yes (k ≟ k) _ refl) (value-yes (toℕ c NP.≟ e) S ce))) (Q.*-identityˡ S)))

    term : ∀ c r → g c r ≡ f c r * δ c r
    term c r = go (r ≟ k) (toℕ c NP.≟ e)
      where
      go : Dec (r ≡ k) → Dec (toℕ c ≡ e) → g c r ≡ f c r * δ c r
      go (yes rk) (yes ce) = subst (λ x → g c x ≡ f c x * δ c x) (sym rk) (at-corner c ce)
      go (yes rk) (no n) = trans (off c r (λ (_ , h) → n h)) (sym (trans (cong (f c r *_) (δ-one c r (λ (_ , h) → n h))) (Q.*-identityʳ _)))
      go (no n) _ = trans (off c r (λ (h , _) → n h)) (sym (trans (cong (f c r *_) (δ-one c r (λ (h , _) → n h))) (Q.*-identityʳ _)))

    e<K : e < K
    e<K = NP.<-≤-trans (end-in c₀) (bnd k)

    δ-row : ∀ c → qprod (δ c) ≡ value (toℕ c NP.≟ e) S
    δ-row c = trans (qprod-point k (δ c) (λ r ne → value-no (r ≟ k) _ ne)) (value-yes (k ≟ k) _ refl)

    δ-total : qprod (λ c → qprod (δ c)) ≡ S
    δ-total = trans (qprod-cong δ-row) (trans (qprod-point (fromℕ< e<K) (λ c → value (toℕ c NP.≟ e) S)
        (λ j ne → value-no (toℕ j NP.≟ e) S (λ h → ne (toℕ-injective (trans h (sym (toℕ-fromℕ< e<K)))))))
      (value-yes (toℕ (fromℕ< e<K) NP.≟ e) S (toℕ-fromℕ< e<K)))

-- The product over the boxes is the recursive product.
box-product-rec : ∀ K {ν : Partition a} (t : SYT n ν) → (∀ r → lookup (rows ν) r ≤ K) → box-product K t ≡ product-rec t
box-product-rec K {ν = ν} (nil z) bnd = qprod-ones (λ c → qprod-ones (empty c))
  where
  empty : ∀ (c : Fin K) (r : Fin _) → value (toℕ c NP.<? lookup (rows ν) r) (box-factor {ν = ν} (nil z) (toℕ c) r) ≡ 1ℚ
  empty c r = value-no (toℕ c NP.<? lookup (rows ν) r) _ (λ l → NP.n≮0 (subst (toℕ c <_) (all-zero-lookup z r) l))
box-product-rec K {ν = ν} (grow {k = k} c t₀) bnd = trans (box-product-grow c t₀ K bnd)
  (cong (_* step (dec (rows ν) k) k (end (rows ν) k)) (box-product-rec K t₀ (λ r → NP.≤-trans (dec-≤ (rows ν) k r) (bnd r))))

------------------------------------------------------------------------
-- Rectangles

module _ {a k : ℕ} where
  private
    d = size (columns a k)

  -- L of `Arithmetic.SeminormalTelescope`: the entries of row r′ below the entry of q = (c, r) are the first (ν^m)_{r′} boxes,
  -- the row length of the shape before q.
  arm-row-length : (t : SYT d (rect a k)) (r′ r : Fin a) (c : Fin k) →
    arm (toTableau t) r′ (box {a} {k} c r) ≡ lookup (shape-at t (entry t r (toℕ c))) r′
  arm-row-length t r′ r c = trans (count-cong (before? (toTableau t) r′ (box {a} {k} c r)) Q? forth back)
    (count-initial Q? L L≤k to from)
    where
    m = entry t r (toℕ c)
    L = lookup (shape-at t m) r′
    Q? : ∀ c′ → Dec (entry t r′ (toℕ c′) ℕ.< m)
    Q? c′ = entry t r′ (toℕ c′) NP.<? m
    forth : ∀ c′ → _ → entry t r′ (toℕ c′) ℕ.< m
    forth c′ h = subst₂ ℕ._<_ (toTableau-entry t c′ r′) (toTableau-entry t c r) h
    back : ∀ c′ → entry t r′ (toℕ c′) ℕ.< m → _
    back c′ h = subst₂ ℕ._<_ (sym (toTableau-entry t c′ r′)) (sym (toTableau-entry t c r)) h
    inside : ∀ (c′ : Fin k) → toℕ c′ < lookup (rows (rect a k)) r′
    inside c′ = subst (toℕ c′ <_) (sym (lookup-replicate r′ k)) (toℕ<n c′)
    L≤k : L ≤ k
    L≤k = subst (L ≤_) (lookup-replicate r′ k) (shape-⊆ t m r′)
    to : ∀ c′ → entry t r′ (toℕ c′) ℕ.< m → toℕ c′ < L
    to c′ h = proj₁ (below-iff t m (inside c′)) h
    from : ∀ c′ → toℕ c′ < L → entry t r′ (toℕ c′) ℕ.< m
    from c′ h = proj₂ (below-iff t m (inside c′)) h

  factor-box : (t : SYT d (rect a k)) (r′ r : Fin a) (c : Fin k) →
    factor (toTableau t) r′ (box {a} {k} c r) ≡ value (r′ <? r) (ratio ((lookup (shape-at t (entry t r (toℕ c))) r′ ∸ toℕ c) ℕ.+ (toℕ r ∸ toℕ r′)))
  factor-box t r′ r c = trans (value-cong (r′ <? row {a} {k} q) (r′ <? r) _ (subst (r′ Fin.<_) (row-box {a} {k} c r)) (subst (r′ Fin.<_) (sym (row-box {a} {k} c r))))
    (cong (λ x → value (r′ <? r) (ratio x)) (cong₂ ℕ._+_ (cong₂ _∸_ (arm-row-length t r′ r c) (cong toℕ (col-box {a} {k} c r)))
      (cong (λ x → toℕ x ∸ toℕ r′) (row-box {a} {k} c r))))
    where q = box {a} {k} c r

  -- The product of `Arithmetic.SeminormalTelescope` over the tableau of a path is the recursive product.
  ratios-product-rec : (t : SYT d (rect a k)) → ratios (toTableau t) ≡ product-rec t
  ratios-product-rec t = trans (qprod-box a k (λ q → qprod (λ r′ → factor (toTableau t) r′ q)))
    (trans (qprod-cong (λ c → qprod-cong (λ r → trans (qprod-cong (λ r′ → factor-box t r′ r c))
        (sym (value-yes (toℕ c NP.<? lookup (rows (rect a k)) r) _ (subst (toℕ c <_) (sym (lookup-replicate r k)) (toℕ<n c)))))))
      (box-product-rec k t (λ r → NP.≤-reflexive (lookup-replicate r k))))

product-rec-product : ∀ a k (t : SYT (size (columns a k)) (rect a k)) → PathNorm.Rectangle.product a k t ≡ product-rec t
product-rec-product a k = ratios-product-rec

norm-product-rec : ∀ a k (t : SYT (size (columns a k)) (rect a k)) → PathNorm.Rectangle.norm a k t ≡ product-rec t
norm-product-rec a k t = trans (PathNorm.Rectangle.path-norm a k t) (ratios-product-rec t)
