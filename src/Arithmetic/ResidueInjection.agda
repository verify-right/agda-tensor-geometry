{-# OPTIONS --safe --without-K #-}
module Arithmetic.ResidueInjection where

-- The m-section of fermionic states: m states S₀,…,S_{m-1} on n modes each
-- are interleaved into one state T on n·m modes, with mode i of Sⱼ placed at
-- mode m·i + j of T (the union of the sets m·Sⱼ + j).
--
--   * `section-injective`: the tuple is recovered from T (residue classes).
--   * `degree-section`: |T| = Σⱼ |Sⱼ|.
--   * `energy-section` (cleared form of the doubled-energy identity):
--         w(T) + m·Σⱼ|Sⱼ| = m·Σⱼ w(Sⱼ) + Σⱼ (2j+1)·|Sⱼ| ,
--     i.e. w(T) = m·Σ w(Sⱼ) + Σ (2j+1−m)|Sⱼ|, since 2(mi+j)+1 = m(2i+1)+(2j+1−m).
--   * `energy-section-equal`: if all |Sⱼ| = k then w(T) = m·Σⱼ w(Sⱼ) exactly,
--     because Σⱼ (2j+1) = m².
--
-- Here w = `Arithmetic.FermionEnergy.energy` (doubled energy Σ(2i+1)).

open import Arithmetic.FermionBasis using (State; degree)
open import Arithmetic.FermionEnergy using (weightFrom; energy)
open import Arithmetic.OccupationAppend using (degree-++; weightFrom-++)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_)
open import Data.Nat.Properties using (+-cancelʳ-≡; +-comm; +-identityʳ)
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.Bool.Base using (Bool; true; false)
open import Data.Vec.Base using (Vec; []; _∷_; _++_; map; replicate; head; tail; zipWith)
open import Data.Vec.Properties using (++-injectiveˡ; ++-injectiveʳ)
open import Data.Vec.Relation.Unary.All using (All; []; _∷_)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; trans; sym; subst)

private variable
  m n : ℕ

------------------------------------------------------------------------
-- Weighted sums of a vector of natural numbers

sum : Vec ℕ m → ℕ
sum []       = 0
sum (d ∷ ds) = d + sum ds

-- Σⱼ (2j+1)·dⱼ
oddW : Vec ℕ m → ℕ
oddW []       = 0
oddW (d ∷ ds) = d + (oddW ds + 2 * sum ds)

sum-replicate : ∀ m k → sum (replicate m k) ≡ m * k
sum-replicate zero    k = refl
sum-replicate (suc m) k = cong (k +_) (sum-replicate m k)

oddW-replicate : ∀ m k → oddW (replicate m k) ≡ m * m * k
oddW-replicate zero    k = refl
oddW-replicate (suc m) k =
  trans (cong₂ (λ a b → k + (a + 2 * b)) (oddW-replicate m k) (sum-replicate m k))
        (arith m k)
  where
  arith : ∀ m k → k + (m * m * k + 2 * (m * k)) ≡ suc m * suc m * k
  arith = solve-∀

------------------------------------------------------------------------
-- Energy shifts linearly with the base mode

b2n : Bool → ℕ
b2n true  = 1
b2n false = 0

private
  shift-nil : ∀ p → 0 ≡ 2 * p * 0 + 0
  shift-nil = solve-∀
  shift-false : ∀ p d e → 2 * suc p * d + e ≡ 2 * p * d + (2 * 1 * d + e)
  shift-false = solve-∀
  shift-true : ∀ p d e → 2 * p + 1 + (2 * suc p * d + e) ≡ 2 * p * suc d + (1 + (2 * 1 * d + e))
  shift-true = solve-∀

weightFrom-shift : ∀ p (x : State n) → weightFrom p x ≡ 2 * p * degree x + energy x
weightFrom-shift p []           = shift-nil p
weightFrom-shift p (false ∷ x) =
  trans (weightFrom-shift (suc p) x)
    (trans (shift-false p (degree x) (energy x))
           (cong (2 * p * degree x +_) (sym (weightFrom-shift 1 x))))
weightFrom-shift p (true ∷ x) =
  trans (cong (2 * p + 1 +_) (weightFrom-shift (suc p) x))
    (trans (shift-true p (degree x) (energy x))
           (cong (2 * p * suc (degree x) +_) (cong (1 +_) (sym (weightFrom-shift 1 x))))) 

------------------------------------------------------------------------
-- Occupation vectors and one-mode peeling

private
  deg-cons : ∀ b (x : State n) → degree (b ∷ x) ≡ b2n b + degree x
  deg-cons true  x = refl
  deg-cons false x = refl

  energy-cons : ∀ b (x : State n) → energy (b ∷ x) ≡ b2n b + (2 * degree x + energy x)
  energy-cons true  x = cong (1 +_) (trans (weightFrom-shift 1 x) refl)
  energy-cons false x = weightFrom-shift 1 x

degree-bits : (hs : Vec Bool m) → degree hs ≡ sum (map b2n hs)
degree-bits []        = refl
degree-bits (b ∷ hs) = trans (deg-cons b hs) (cong (b2n b +_) (degree-bits hs))

energy-bits : (hs : Vec Bool m) → energy hs ≡ oddW (map b2n hs)
energy-bits []        = refl
energy-bits (b ∷ hs) =
  trans (energy-cons b hs)
    (cong (b2n b +_)
      (trans (+-comm (2 * degree hs) (energy hs))
             (cong₂ _+_ (energy-bits hs) (cong (2 *_) (degree-bits hs)))))

------------------------------------------------------------------------
-- The section

heads : Vec (State (suc n)) m → Vec Bool m
heads = map head

tails : Vec (State (suc n)) m → Vec (State n) m
tails = map tail

-- Mode i of Sⱼ goes to mode m·i + j: the blocks of m consecutive modes of T
-- are the i-th modes of S₀,…,S_{m-1}.
section : Vec (State n) m → State (n * m)
section {n = zero}  Ss = []
section {n = suc n} Ss = heads Ss ++ section (tails Ss)

private
  rebuild : (Ss : Vec (State (suc n)) m) → zipWith _∷_ (heads Ss) (tails Ss) ≡ Ss
  rebuild []              = refl
  rebuild ((b ∷ x) ∷ Ss) = cong ((b ∷ x) ∷_) (rebuild Ss)

section-injective : ∀ {Ss Ts : Vec (State n) m} → section Ss ≡ section Ts → Ss ≡ Ts
section-injective {n = zero} {Ss = Ss} {Ts} _ = zero-eq Ss Ts
  where
  zero-eq : ∀ {m} (Ss Ts : Vec (State 0) m) → Ss ≡ Ts
  zero-eq []        []        = refl
  zero-eq ([] ∷ Ss) ([] ∷ Ts) = cong ([] ∷_) (zero-eq Ss Ts)
section-injective {n = suc n} {m = m} {Ss} {Ts} eq =
  trans (sym (rebuild Ss))
    (trans (cong₂ (zipWith _∷_) hd tl) (rebuild Ts))
  where
  hd : heads Ss ≡ heads Ts
  hd = ++-injectiveˡ (heads Ss) (heads Ts) eq
  tl : tails Ss ≡ tails Ts
  tl = section-injective (++-injectiveʳ (heads Ss) (heads Ts) eq)

------------------------------------------------------------------------
-- Splitting off the first mode of every state

private
  split-sum : (Ss : Vec (State (suc n)) m)
    → sum (map degree Ss) ≡ sum (map b2n (heads Ss)) + sum (map degree (tails Ss))
  split-sum []              = refl
  split-sum ((b ∷ x) ∷ Ss) =
    trans (cong₂ _+_ (deg-cons b x) (split-sum Ss))
          (arith (b2n b) (degree x) (sum (map b2n (heads Ss))) (sum (map degree (tails Ss))))
    where
    arith : ∀ b d h t → (b + d) + (h + t) ≡ (b + h) + (d + t)
    arith = solve-∀

  split-oddW : (Ss : Vec (State (suc n)) m)
    → oddW (map degree Ss) ≡ oddW (map b2n (heads Ss)) + oddW (map degree (tails Ss))
  split-oddW []              = refl
  split-oddW ((b ∷ x) ∷ Ss) =
    trans (cong₂ (λ d r → d + r) (deg-cons b x)
             (cong₂ (λ o s → o + 2 * s) (split-oddW Ss) (split-sum Ss)))
          (arith (b2n b) (degree x) (oddW (map b2n (heads Ss))) (oddW (map degree (tails Ss)))
                (sum (map b2n (heads Ss))) (sum (map degree (tails Ss))))
    where
    arith : ∀ b d oh ot sh st
      → (b + d) + ((oh + ot) + 2 * (sh + st)) ≡ (b + (oh + 2 * sh)) + (d + (ot + 2 * st))
    arith = solve-∀

  split-energy : (Ss : Vec (State (suc n)) m)
    → sum (map energy Ss)
    ≡ sum (map b2n (heads Ss)) + (2 * sum (map degree (tails Ss)) + sum (map energy (tails Ss)))
  split-energy []              = refl
  split-energy ((b ∷ x) ∷ Ss) =
    trans (cong₂ _+_ (energy-cons b x) (split-energy Ss))
          (arith (b2n b) (degree x) (energy x) (sum (map b2n (heads Ss)))
                (sum (map degree (tails Ss))) (sum (map energy (tails Ss))))
    where
    arith : ∀ b d e h t f
      → (b + (2 * d + e)) + (h + (2 * t + f)) ≡ (b + h) + (2 * (d + t) + (e + f))
    arith = solve-∀

private
  zero-degree : (Ss : Vec (State 0) m) → sum (map degree Ss) ≡ 0
  zero-degree []        = refl
  zero-degree ([] ∷ Ss) = zero-degree Ss

  zero-energy : (Ss : Vec (State 0) m) → sum (map energy Ss) ≡ 0
  zero-energy []        = refl
  zero-energy ([] ∷ Ss) = zero-energy Ss

  zero-oddW : (Ss : Vec (State 0) m) → oddW (map degree Ss) ≡ 0
  zero-oddW []        = refl
  zero-oddW ([] ∷ Ss) = cong₂ (λ o s → o + 2 * s) (zero-oddW Ss) (zero-degree Ss)

degree-section : (Ss : Vec (State n) m) → degree (section Ss) ≡ sum (map degree Ss)
degree-section {n = zero} Ss = sym (zero-degree Ss)
degree-section {n = suc n} Ss =
  trans (degree-++ (heads Ss) (section (tails Ss)))
    (trans (cong₂ _+_ (degree-bits (heads Ss)) (degree-section (tails Ss)))
           (sym (split-sum Ss)))

private
  energy-step : ∀ (Ss : Vec (State (suc n)) m) →
    energy (section Ss)
    ≡ oddW (map b2n (heads Ss))
      + (2 * m * sum (map degree (tails Ss)) + energy (section (tails Ss)))
  energy-step {m = m} Ss =
    trans (weightFrom-++ 0 (heads Ss) (section (tails Ss)))
      (cong₂ _+_ (energy-bits (heads Ss))
        (trans (weightFrom-shift m (section (tails Ss)))
               (cong (λ d → 2 * m * d + energy (section (tails Ss)))
                     (degree-section (tails Ss)))))

  arithA : ∀ m oh d e h → (oh + (2 * m * d + e)) + m * (h + d) ≡ (oh + m * h + 2 * m * d) + (e + m * d)
  arithA = solve-∀

  arithB : ∀ m oh d h f o → (oh + m * h + 2 * m * d) + (m * f + o) ≡ m * (h + (2 * d + f)) + (oh + o)
  arithB = solve-∀

-- Cleared doubled-energy identity of the m-section.
energy-section : (Ss : Vec (State n) m)
  → energy (section Ss) + m * sum (map degree Ss)
  ≡ m * sum (map energy Ss) + oddW (map degree Ss)
energy-section {n = zero} {m = m} Ss =
  trans (cong (m *_) (zero-degree Ss))
    (sym (trans (cong₂ (λ a b → m * a + b) (zero-energy Ss) (zero-oddW Ss)) (+-identityʳ _)))
energy-section {n = suc n} {m = m} Ss =
  trans (cong₂ _+_ (energy-step Ss) (cong (m *_) (split-sum Ss)))
    (trans (arithA m oh d e h)
      (trans (cong ((oh + m * h + 2 * m * d) +_) (energy-section (tails Ss)))
        (trans (arithB m oh d h f o)
          (sym (cong₂ (λ a b → m * a + b) (split-energy Ss) (split-oddW Ss))))))
  where
  oh = oddW (map b2n (heads Ss))
  h  = sum (map b2n (heads Ss))
  d  = sum (map degree (tails Ss))
  f  = sum (map energy (tails Ss))
  o  = oddW (map degree (tails Ss))
  e  = energy (section (tails Ss))

------------------------------------------------------------------------
-- Equal cardinalities: the energy is exactly homogeneous

degrees-equal : ∀ {k} {Ss : Vec (State n) m} → All (λ S → degree S ≡ k) Ss → map degree Ss ≡ replicate m k
degrees-equal []         = refl
degrees-equal (p ∷ ps) = cong₂ _∷_ p (degrees-equal ps)

degree-section-equal : ∀ {k} {Ss : Vec (State n) m} → All (λ S → degree S ≡ k) Ss → degree (section Ss) ≡ m * k
degree-section-equal {m = m} {k} {Ss} ps =
  trans (degree-section Ss)
    (trans (cong sum (degrees-equal ps)) (sum-replicate m k))

private
  cancel-arith : ∀ m k → m * (m * k) ≡ m * m * k
  cancel-arith = solve-∀

-- If every Sⱼ has the same cardinality then w(T) = m · Σⱼ w(Sⱼ).
energy-section-equal : ∀ {k} {Ss : Vec (State n) m} → All (λ S → degree S ≡ k) Ss
  → energy (section Ss) ≡ m * sum (map energy Ss)
energy-section-equal {m = m} {k} {Ss} ps =
  +-cancelʳ-≡ (m * m * k) (energy (section Ss)) (m * sum (map energy Ss))
    (trans (sym (cong (energy (section Ss) +_) (trans (cong (m *_) sumD) (cancel-arith m k))))
      (trans (energy-section Ss) (cong (m * sum (map energy Ss) +_) oddD)))
  where
  sumD : sum (map degree Ss) ≡ m * k
  sumD = trans (cong sum (degrees-equal ps)) (sum-replicate m k)
  oddD : oddW (map degree Ss) ≡ m * m * k
  oddD = trans (cong oddW (degrees-equal ps)) (oddW-replicate m k)
