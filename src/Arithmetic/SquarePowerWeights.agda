{-# OPTIONS --safe --without-K #-}
-- Powers of an entrywise weight under Kronecker product.
--
-- Arithmetic.SquareWeights.kronWeight already gives the binary product and
-- its entrywise inverse. Iterating it produces a weight on Fin (q^n).
-- Two squares, each on Fin (q · q), have a Kronecker product on
-- Fin ((q · q) · (q · q)). The coordinate bijection
--   (a,b,c,d) ↦ combine (combine a b) (combine c d)
--   (a,b,c,d) ↦ the right-nested combine into Fin (q^4)
-- identifies that product with the fourth power. Both the entry and the
-- supplied inverse multiply, so the inverse equation is the binary one.
--
-- Eto, Theorem 7.8, the passage from one weighted square to its powers.
-- https://hexagonmath.org/pdf/2612.04265v1#page=33
open import Algebra.Bundles using (CommutativeRing)
module Arithmetic.SquarePowerWeights {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R renaming (trans to ≈-trans; sym to ≈-sym; refl to ≈-refl)
  using (Carrier; _≈_; _*_; 1#; *-cong; *-assoc; *-identityʳ; *-identityˡ; reflexive)
open import Data.Nat.Base as N using (ℕ) renaming (_*_ to _ℕ*_)
import Relation.Binary.PropositionalEquality as PE
open PE using (_≡_; refl)
open import Data.Fin.Base using (Fin; zero; suc; combine; remQuot)
open import Data.Fin.Properties using (remQuot-combine; combine-remQuot)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Arithmetic.SquareWeights R
  using (Weight; entry; inverse; kronWeight; kronWeight-combine; kronWeight-inverse-combine)

pow : ℕ → ℕ → ℕ
pow q N.zero    = 1
pow q (N.suc n) = q ℕ* pow q n

oneWeight : Weight (Fin 1)
oneWeight = record
  { entry = λ _ → 1#
  ; inverse = λ _ → 1#
  ; *-inverse = λ _ → *-identityˡ 1#
  }

-- The n-fold Kronecker power of a weight on Fin q.
powerWeight : ∀ {q} → Weight (Fin q) → ∀ n → Weight (Fin (pow q n))
powerWeight w N.zero    = oneWeight
powerWeight w (N.suc n) = kronWeight w (powerWeight w n)

-- One square, and the Kronecker product of two squares.
square : ∀ {q} → Weight (Fin q) → Weight (Fin (q ℕ* q))
square w = kronWeight w w

twoSquares : ∀ {q} → Weight (Fin q) → Weight (Fin ((q ℕ* q) ℕ* (q ℕ* q)))
twoSquares w = kronWeight (square w) (square w)

-- Entries and inverses at the paired coordinates are the four-factor products.
four-entry : ∀ {q} (w : Weight (Fin q)) (a b c d : Fin q) →
  entry (twoSquares w) (combine (combine a b) (combine c d))
    ≈ (entry w a * entry w b) * (entry w c * entry w d)
four-entry w a b c d =
  ≈-trans (kronWeight-combine (square w) (square w) (combine a b) (combine c d))
        (*-cong (kronWeight-combine w w a b) (kronWeight-combine w w c d))

four-inverse : ∀ {q} (w : Weight (Fin q)) (a b c d : Fin q) →
  inverse (twoSquares w) (combine (combine a b) (combine c d))
    ≈ (inverse w a * inverse w b) * (inverse w c * inverse w d)
four-inverse w a b c d =
  ≈-trans (kronWeight-inverse-combine (square w) (square w) (combine a b) (combine c d))
        (*-cong (kronWeight-inverse-combine w w a b) (kronWeight-inverse-combine w w c d))

-- Right-nested coordinates in Fin (q^4) = Fin (q · (q · (q · (q · 1)))).
join4 : ∀ {q} (a b c d : Fin q) → Fin (pow q 4)
join4 {q} a b c d = combine a (combine b (combine c (combine d (zero {0}))))

paired : ∀ {q} (a b c d : Fin q) → Fin ((q ℕ* q) ℕ* (q ℕ* q))
paired a b c d = combine (combine a b) (combine c d)

private
  regroup-prod : ∀ x y z w → x * (y * (z * (w * 1#))) ≈ (x * y) * (z * w)
  regroup-prod x y z w =
    ≈-trans (*-cong ≈-refl (*-cong ≈-refl (*-cong ≈-refl (*-identityʳ w))))
    (≈-trans (*-cong ≈-refl (≈-sym (*-assoc y z w)))
    (≈-trans (≈-sym (*-assoc x (y * z) w))
    (≈-trans (*-cong (≈-sym (*-assoc x y z)) ≈-refl)
           (*-assoc (x * y) z w))))

  nested-step : ∀ {q} (w : Weight (Fin q)) (a b c d : Fin q) →
    entry (powerWeight w 4) (join4 a b c d)
      ≈ entry w a * (entry w b * (entry w c * (entry w d * 1#)))
  nested-step w a b c d =
    ≈-trans (kronWeight-combine w (powerWeight w 3) a (combine b (combine c (combine d zero))))
    (*-cong ≈-refl
    (≈-trans (kronWeight-combine w (powerWeight w 2) b (combine c (combine d zero)))
    (*-cong ≈-refl
    (≈-trans (kronWeight-combine w (powerWeight w 1) c (combine d zero))
    (*-cong ≈-refl
      (kronWeight-combine w oneWeight d zero))))))

  nested-step⁻¹ : ∀ {q} (w : Weight (Fin q)) (a b c d : Fin q) →
    inverse (powerWeight w 4) (join4 a b c d)
      ≈ inverse w a * (inverse w b * (inverse w c * (inverse w d * 1#)))
  nested-step⁻¹ w a b c d =
    ≈-trans (kronWeight-inverse-combine w (powerWeight w 3) a (combine b (combine c (combine d zero))))
    (*-cong ≈-refl
    (≈-trans (kronWeight-inverse-combine w (powerWeight w 2) b (combine c (combine d zero)))
    (*-cong ≈-refl
    (≈-trans (kronWeight-inverse-combine w (powerWeight w 1) c (combine d zero))
    (*-cong ≈-refl
      (kronWeight-inverse-combine w oneWeight d zero))))))

-- Coordinates of a paired index.
aOf : ∀ {q} → Fin ((q ℕ* q) ℕ* (q ℕ* q)) → Fin q
aOf {q} i = proj₁ (remQuot {q} q (proj₁ (remQuot {q ℕ* q} (q ℕ* q) i)))

bOf : ∀ {q} → Fin ((q ℕ* q) ℕ* (q ℕ* q)) → Fin q
bOf {q} i = proj₂ (remQuot {q} q (proj₁ (remQuot {q ℕ* q} (q ℕ* q) i)))

cOf : ∀ {q} → Fin ((q ℕ* q) ℕ* (q ℕ* q)) → Fin q
cOf {q} i = proj₁ (remQuot {q} q (proj₂ (remQuot {q ℕ* q} (q ℕ* q) i)))

dOf : ∀ {q} → Fin ((q ℕ* q) ℕ* (q ℕ* q)) → Fin q
dOf {q} i = proj₂ (remQuot {q} q (proj₂ (remQuot {q ℕ* q} (q ℕ* q) i)))

-- The paired alphabet, sent to the fourth power by regrouping coordinates.
forward : ∀ {q} → Fin ((q ℕ* q) ℕ* (q ℕ* q)) → Fin (pow q 4)
forward {q} i = join4 {q} (aOf {q} i) (bOf {q} i) (cOf {q} i) (dOf {q} i)

backward : ∀ {q} → Fin ((q ℕ* q) ℕ* (q ℕ* q)) → Fin ((q ℕ* q) ℕ* (q ℕ* q))
backward {q} i = paired {q} (aOf {q} i) (bOf {q} i) (cOf {q} i) (dOf {q} i)

private
  coords : ∀ {q} (a b c d : Fin q) →
    aOf (paired a b c d) ≡ a × bOf (paired a b c d) ≡ b
    × cOf (paired a b c d) ≡ c × dOf (paired a b c d) ≡ d
  coords {q} a b c d =
    a≡ , b≡ , c≡ , d≡
    where
    outer = remQuot-combine {q ℕ* q} {q ℕ* q} (combine a b) (combine c d)
    ab≡ : proj₁ (remQuot {q ℕ* q} (q ℕ* q) (paired a b c d)) ≡ combine a b
    ab≡ = PE.cong proj₁ outer
    cd≡ : proj₂ (remQuot {q ℕ* q} (q ℕ* q) (paired a b c d)) ≡ combine c d
    cd≡ = PE.cong proj₂ outer
    a≡ : aOf (paired a b c d) ≡ a
    a≡ = PE.trans (PE.cong proj₁ (PE.cong (remQuot {q} q) ab≡))
                  (PE.cong proj₁ (remQuot-combine {q} {q} a b))
    b≡ : bOf (paired a b c d) ≡ b
    b≡ = PE.trans (PE.cong proj₂ (PE.cong (remQuot {q} q) ab≡))
                  (PE.cong proj₂ (remQuot-combine {q} {q} a b))
    c≡ : cOf (paired a b c d) ≡ c
    c≡ = PE.trans (PE.cong proj₁ (PE.cong (remQuot {q} q) cd≡))
                  (PE.cong proj₁ (remQuot-combine {q} {q} c d))
    d≡ : dOf (paired a b c d) ≡ d
    d≡ = PE.trans (PE.cong proj₂ (PE.cong (remQuot {q} q) cd≡))
                  (PE.cong proj₂ (remQuot-combine {q} {q} c d))

private
  join-cong : ∀ {q} {a a′ b b′ c c′ d d′ : Fin q} →
    a ≡ a′ → b ≡ b′ → c ≡ c′ → d ≡ d′ →
    join4 {q} a b c d ≡ join4 {q} a′ b′ c′ d′
  join-cong refl refl refl refl = refl

forward-paired : ∀ {q} (a b c d : Fin q) →
  forward {q} (paired {q} a b c d) ≡ join4 {q} a b c d
forward-paired {q} a b c d = body (coords {q} a b c d)
  where
  body : aOf {q} (paired {q} a b c d) ≡ a
       × bOf {q} (paired {q} a b c d) ≡ b
       × cOf {q} (paired {q} a b c d) ≡ c
       × dOf {q} (paired {q} a b c d) ≡ d
       → forward {q} (paired {q} a b c d) ≡ join4 {q} a b c d
  body (a≡ , b≡ , c≡ , d≡) = join-cong {q} a≡ b≡ c≡ d≡

-- Every paired index is the pairing of its own coordinates.
backward-id : ∀ {q} (i : Fin ((q ℕ* q) ℕ* (q ℕ* q))) → backward {q} i ≡ i
backward-id {q} i =
  PE.trans (PE.cong₂ (combine {q ℕ* q} {q ℕ* q}) partˡ partʳ)
           (combine-remQuot {q ℕ* q} (q ℕ* q) i)
  where
  left  = proj₁ (remQuot {q ℕ* q} (q ℕ* q) i)
  right = proj₂ (remQuot {q ℕ* q} (q ℕ* q) i)
  partˡ : combine {q} {q} (aOf {q} i) (bOf {q} i) ≡ left
  partˡ = combine-remQuot {q} q left
  partʳ : combine {q} {q} (cOf {q} i) (dOf {q} i) ≡ right
  partʳ = combine-remQuot {q} q right

-- The fourth power and the product of two squares agree along the bijection.
power-entry : ∀ {q} (w : Weight (Fin q)) (a b c d : Fin q) →
  entry (powerWeight w 4) (forward {q} (paired {q} a b c d))
    ≈ entry (twoSquares w) (paired {q} a b c d)
power-entry {q} w a b c d =
  ≈-trans (reflexive (PE.cong (entry (powerWeight w 4)) (forward-paired {q} a b c d)))
  (≈-trans (nested-step w a b c d)
  (≈-trans (regroup-prod (entry w a) (entry w b) (entry w c) (entry w d))
         (≈-sym (four-entry w a b c d))))

power-inverse : ∀ {q} (w : Weight (Fin q)) (a b c d : Fin q) →
  inverse (powerWeight w 4) (forward {q} (paired {q} a b c d))
    ≈ inverse (twoSquares w) (paired {q} a b c d)
power-inverse {q} w a b c d =
  ≈-trans (reflexive (PE.cong (inverse (powerWeight w 4)) (forward-paired {q} a b c d)))
  (≈-trans (nested-step⁻¹ w a b c d)
  (≈-trans (regroup-prod (inverse w a) (inverse w b) (inverse w c) (inverse w d))
         (≈-sym (four-inverse w a b c d))))
