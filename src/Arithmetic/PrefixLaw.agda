{-# OPTIONS --safe --without-K #-}

-- The complement law for shapes inside a rectangle.
--
-- For a partition ν with at most a rows and ν₁ ≤ k, the complement of ν in the a × k rectangle is
--   ν^c = (k − ν_a, …, k − ν_1)
-- (rotation of the rectangle by a half turn).  This module proves, from the cleared
-- Aitken formula `Arithmetic.AitkenFormula.aitken` and without hook lengths:
--
--   * ν^c is a partition inside the rectangle, (ν^c)^c = ν and |ν| + |ν^c| = a·k;
--   * the shifted parts b_i = ν_i + (a − i) of ν and of ν^c are reflections of each other in
--     {0,…,k+a−1}, hence have the same Vandermonde product V(b)   (`V-complement`);
--   * the complement law
--       |ν^c|! · (#SYT(ν) · Π b_i!)  =  |ν|! · (#SYT(ν^c) · Π b_i'!),
--     both sides being |ν|! · |ν^c|! · V(b)               (`complement-law`).
--
-- For ν = ∅ this is the rectangular count of `Arithmetic.RectangularSYT.rect-syt`.
-- Standard tableaux of the skew shape k^a / ν are not defined in this development.  The identity
-- #SYT(k^a / ν) = #SYT(ν^c) (half-turn rotation of skew tableaux), and the resulting prefix identity
-- #SYT(k^a) = Σ_{|ν| = m} #SYT(ν) · #SYT(k^a / ν), are therefore not stated here.
--
-- References:  A. C. Aitken, Proc. Roy. Soc. Edinburgh 61 (1943);
-- R. P. Stanley, Enumerative Combinatorics, vol. 2, Cambridge Univ. Press 1999, §7.10 and Cor. 7.21.6;
-- B. Sagan, The Symmetric Group, 2nd ed., GTM 203, §3.10.

module Arithmetic.PrefixLaw where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _*_; _!; _∸_; _≤_; z≤n; s≤s)
import Data.Nat.Properties as ℕₚ
open import Data.Nat.Solver using (module +-*-Solver)
open +-*-Solver using () renaming (solve to solveℕ; _:*_ to _:*ℕ_; _:+_ to _:+ℕ_; _:=_ to _:=ℕ_)
open import Data.Vec.Base using (Vec; []; _∷_; _∷ʳ_; map; reverse; sum)
import Data.Vec.Properties as Vecₚ
open import Data.Vec.Relation.Unary.All as All using (All; [])
open import Data.Vec.Relation.Unary.All using (_∷_)
open import Data.Vec.Relation.Unary.AllPairs as AP using (AllPairs)
open import Data.Vec.Relation.Unary.Linked using (Linked; [-]; _∷_)
open import Function.Base using (_∘_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; sym; trans; subst)
open import Arithmetic.YoungDiagram
open import Arithmetic.AitkenRecursion using (bn; Fb)
open import Arithmetic.AitkenFormula using (aitken; Vℕ; ΠN; ΠN-snoc; decr⇒all; decr-tail; bn-bound; bn-pairs)
open import Arithmetic.RectangularSYT using (Vℕ-shift)

private variable
  a m n : ℕ

------------------------------------------------------------------------
-- Natural-number facts

private
  sandwich : ∀ {x y c} → y ≤ x → x ≤ c → (c ∸ y) ∸ (c ∸ x) ≡ x ∸ y
  sandwich {x} {y} {c} y≤x x≤c =
    subst (λ z → (z ∸ y) ∸ (z ∸ x) ≡ x ∸ y) (ℕₚ.m+[n∸m]≡n x≤c)
      (trans (cong₂ _∸_ (ℕₚ.+-∸-comm (c ∸ x) y≤x) (ℕₚ.m+n∸m≡n x (c ∸ x)))
             (ℕₚ.m+n∸n≡m (x ∸ y) (c ∸ x)))

  -- k − (k − x) = x
  double : ∀ {x k} → x ≤ k → k ∸ (k ∸ x) ≡ x
  double {x} {k} x≤k =
    subst (λ z → z ∸ (k ∸ x) ≡ x) (ℕₚ.m+[n∸m]≡n x≤k) (ℕₚ.m+n∸n≡m x (k ∸ x))

  suc∸ : ∀ {y n} → y ≤ n → suc n ∸ y ≡ suc (n ∸ y)
  suc∸ y≤n = ℕₚ.+-∸-assoc 1 y≤n

  cancelʳ : ∀ p x m → (p + m) ∸ (x + m) ≡ p ∸ x
  cancelʳ p x zero    = cong₂ _∸_ (ℕₚ.+-identityʳ p) (ℕₚ.+-identityʳ x)
  cancelʳ p x (suc m) = trans (cong₂ _∸_ (ℕₚ.+-suc p m) (ℕₚ.+-suc x m)) (cancelʳ p x m)

  -- k + (m+1) − (x + m) = (k − x) + 1
  shift-diff : ∀ {x k} m → x ≤ k → (k + suc m) ∸ (x + m) ≡ suc (k ∸ x)
  shift-diff {x} {k} m x≤k =
    trans (cong (_∸ (x + m)) (ℕₚ.+-suc k m))
      (trans (cancelʳ (suc k) x m) (suc∸ x≤k))

  map-all : ∀ {A : Set} {f g : ℕ → A} {u : Vec ℕ n} → All (λ y → f y ≡ g y) u → map f u ≡ map g u
  map-all []         = refl
  map-all (e ∷ es) = cong₂ _∷_ e (map-all es)

------------------------------------------------------------------------
-- The complement of a shape in the rectangle k^a

compl : ℕ → Vec ℕ a → Vec ℕ a
compl k ν = reverse (map (k ∸_) ν)

compl-∷ : ∀ k x (u : Vec ℕ m) → compl k (x ∷ u) ≡ compl k u ∷ʳ (k ∸ x)
compl-∷ k x u = Vecₚ.reverse-∷ (k ∸ x) (map (k ∸_) u)

∷ʳ-all : ∀ {P : ℕ → Set} {w : Vec ℕ n} {y} → All P w → P y → All P (w ∷ʳ y)
∷ʳ-all []       py = py ∷ []
∷ʳ-all (p ∷ ps) py = p ∷ ∷ʳ-all ps py

-- Every part of ν^c is at least k − x when all parts of ν are at most x.
all-compl : ∀ {x} k {u : Vec ℕ n} → All (_≤ x) u → All (k ∸ x ≤_) (compl k u)
all-compl k {u = []}    []       = []
all-compl k {u = y ∷ u} (p ∷ ps) =
  subst (All _) (sym (compl-∷ k y u))
    (∷ʳ-all (all-compl k ps) (ℕₚ.∸-monoʳ-≤ k p))

decr-snoc : ∀ {w : Vec ℕ n} {y} → Decreasing w → All (y ≤_) w → Decreasing (w ∷ʳ y)
decr-snoc {w = []}        _        _        = [-]
decr-snoc {w = z ∷ []}    _        (p ∷ _)  = p ∷ [-]
decr-snoc {w = z ∷ z' ∷ w} (h ∷ d) (_ ∷ ps) = h ∷ decr-snoc d ps

decr-compl : ∀ k {ν : Vec ℕ a} → Decreasing ν → Decreasing (compl k ν)
decr-compl k {ν = []}    _ = Linked.[]
  where open import Data.Vec.Relation.Unary.Linked as Linked using ([])
decr-compl k {ν = x ∷ u} d =
  subst Decreasing (sym (compl-∷ k x u))
    (decr-snoc (decr-compl k (decr-tail d)) (all-compl k (decr⇒all d)))

-- ν^c as a partition.
complement : ℕ → Partition a → Partition a
complement k ν = compl k (rows ν) , decr-compl k (decr ν)

-- ν ⊆ k^a.
Inside : ℕ → Vec ℕ a → Set
Inside k ν = All (_≤ k) ν

compl-inside : ∀ k (ν : Vec ℕ a) → Inside k (compl k ν)
compl-inside k []      = []
compl-inside k (x ∷ u) =
  subst (All _) (sym (compl-∷ k x u)) (∷ʳ-all (compl-inside k u) (ℕₚ.m∸n≤m k x))

compl-compl : ∀ k {ν : Vec ℕ a} → Inside k ν → compl k (compl k ν) ≡ ν
compl-compl k {ν = ν} ins =
  trans (cong reverse (Vecₚ.map-reverse (k ∸_) (map (k ∸_) ν)))
   (trans (Vecₚ.reverse-involutive _)
    (trans (sym (Vecₚ.map-∘ (k ∸_) (k ∸_) ν))
     (trans (map-all (All.map double ins)) (Vecₚ.map-id ν))))

sum-∷ʳ : ∀ (w : Vec ℕ n) y → sum (w ∷ʳ y) ≡ sum w + y
sum-∷ʳ []      y = ℕₚ.+-identityʳ y
sum-∷ʳ (z ∷ w) y = trans (cong (z +_) (sum-∷ʳ w y)) (sym (ℕₚ.+-assoc z (sum w) y))

-- |ν| + |ν^c| = a·k.
size-compl : ∀ k {ν : Vec ℕ a} → Inside k ν → size ν + size (compl k ν) ≡ a * k
size-compl k {ν = []}    []       = refl
size-compl k {ν = x ∷ u} (p ∷ ps) =
  trans (cong (λ z → (x + size u) + z) (trans (cong sum (compl-∷ k x u)) (sum-∷ʳ (compl k u) (k ∸ x))))
   (trans (solveℕ 4 (λ X U W D → (X :+ℕ U) :+ℕ (W :+ℕ D) :=ℕ (X :+ℕ D) :+ℕ (U :+ℕ W)) refl x (size u) (size (compl k u)) (k ∸ x))
    (cong₂ _+_ (ℕₚ.m+[n∸m]≡n p) (size-compl k ps)))

------------------------------------------------------------------------
-- Reflection of the shifted parts

-- The shifted parts of ν^c are the reflections of those of ν:
--   1 + b'_i = (k + a) − b_{a+1−i}.
bn-snoc : ∀ (w : Vec ℕ n) y → bn (w ∷ʳ y) ≡ map suc (bn w) ∷ʳ y
bn-snoc []      y = cong (_∷ []) (ℕₚ.+-identityʳ y)
bn-snoc {suc m} (x ∷ u) y = cong₂ _∷_ (ℕₚ.+-suc x m) (bn-snoc u y)

bn-compl : ∀ k {ν : Vec ℕ a} → Inside k ν →
  map suc (bn (compl k ν)) ≡ reverse (map ((k + a) ∸_) (bn ν))
bn-compl k {ν = []}    []       = refl
bn-compl k {ν = _∷_ {n = m} x u} (p ∷ ps) =
  trans (cong (map suc ∘ bn) (compl-∷ k x u))
   (trans (cong (map suc) (bn-snoc (compl k u) (k ∸ x)))
    (trans (Vecₚ.map-∷ʳ suc (k ∸ x) (map suc (bn (compl k u))))
     (trans (cong₂ _∷ʳ_ (cong (map suc) (bn-compl k ps)) refl)
      (sym (trans (Vecₚ.reverse-∷ ((k + suc m) ∸ (x + m)) (map ((k + suc m) ∸_) (bn u)))
        (cong₂ _∷ʳ_ (rev-step (bn-bound u ps)) (shift-diff m p)))))))
  where
    rev-step : ∀ {n} {w : Vec ℕ n} → All (_≤ k + m) w →
      reverse (map ((k + suc m) ∸_) w) ≡ map suc (reverse (map ((k + m) ∸_) w))
    rev-step {w = w} q =
      trans (cong reverse (trans (map-all (All.map (λ {y} y≤ → trans (cong (_∸ y) (ℕₚ.+-suc k m)) (suc∸ y≤)) q))
                                 (Vecₚ.map-∘ suc ((k + m) ∸_) w)))
            (sym (Vecₚ.map-reverse suc (map ((k + m) ∸_) w)))

------------------------------------------------------------------------
-- Reflection preserves the Vandermonde product

Vℕ-snoc : ∀ (w : Vec ℕ n) z → Vℕ (w ∷ʳ z) ≡ Vℕ w * ΠN (map (_∸ z) w)
Vℕ-snoc []      z = refl
Vℕ-snoc (x ∷ u) z
  rewrite Vecₚ.map-∷ʳ (x ∸_) z u | ΠN-snoc (map (x ∸_) u) (x ∸ z) | Vℕ-snoc u z =
  solveℕ 4 (λ V P Q D → (V :*ℕ P) :*ℕ (Q :*ℕ D) :=ℕ (V :*ℕ Q) :*ℕ (D :*ℕ P))
    refl (Vℕ u) (ΠN (map (_∸ z) u)) (ΠN (map (x ∸_) u)) (x ∸ z)

ΠN-reverse : ∀ (w : Vec ℕ n) → ΠN (reverse w) ≡ ΠN w
ΠN-reverse []      = refl
ΠN-reverse (x ∷ u) = trans (cong ΠN (Vecₚ.reverse-∷ x u))
  (trans (ΠN-snoc (reverse u) x) (trans (cong (_* x) (ΠN-reverse u)) (ℕₚ.*-comm (ΠN u) x)))

-- V(c − b_n, …, c − b_1) = V(b_1, …, b_n) for b_1 ≥ … ≥ b_n, all ≤ c.
V-reflect : ∀ c {b : Vec ℕ n} → All (_≤ c) b → AllPairs (λ x y → y ≤ x) b →
  Vℕ (reverse (map (c ∸_) b)) ≡ Vℕ b
V-reflect c {b = []} _ _ = refl
V-reflect c {b = x ∷ u} (x≤c ∷ us≤c) (qs AP.∷ pss) =
  trans (cong Vℕ (Vecₚ.reverse-∷ (c ∸ x) (map (c ∸_) u)))
   (trans (Vℕ-snoc (reverse (map (c ∸_) u)) (c ∸ x))
    (cong₂ _*_ (V-reflect c us≤c pss) prod))
  where
    prod : ΠN (map (_∸ (c ∸ x)) (reverse (map (c ∸_) u))) ≡ ΠN (map (x ∸_) u)
    prod = trans (cong ΠN (Vecₚ.map-reverse (_∸ (c ∸ x)) (map (c ∸_) u)))
            (trans (ΠN-reverse (map (_∸ (c ∸ x)) (map (c ∸_) u)))
             (cong ΠN (trans (sym (Vecₚ.map-∘ (_∸ (c ∸ x)) (c ∸_) u))
                             (map-all {f = (_∸ (c ∸ x)) ∘ (c ∸_)} {g = x ∸_} (All.map (λ y≤x → sandwich y≤x x≤c) qs)))))

-- The complement has the same Vandermonde product of shifted parts.
V-complement : ∀ k {ν : Vec ℕ a} → Decreasing ν → Inside k ν → Vℕ (bn (compl k ν)) ≡ Vℕ (bn ν)
V-complement k {ν = ν} d ins =
  trans (sym (Vℕ-shift 1 (bn (compl k ν))))
   (trans (cong Vℕ (bn-compl k ins))
          (V-reflect _ (bn-bound ν ins) (bn-pairs ν d)))

------------------------------------------------------------------------
-- The complement law

-- |ν^c|! · (#SYT(ν) · Π b_i!)  =  |ν|! · (#SYT(ν^c) · Π b_i'!)  for ν ⊆ k^a.
complement-law : ∀ k (ν : Partition a) → Inside k (rows ν) →
  (size (rows (complement k ν)) !) * (#SYT ν * Fb (rows ν))
    ≡ (size (rows ν) !) * (#SYT (complement k ν) * Fb (rows (complement k ν)))
complement-law k ν ins =
  trans (cong (sm ! *_) (aitken ν))
   (trans (solveℕ 3 (λ M N V → M :*ℕ (N :*ℕ V) :=ℕ N :*ℕ (M :*ℕ V)) refl (sm !) (sn !) (Vℕ (bn (rows ν))))
    (trans (cong (λ v → sn ! * (sm ! * v)) (sym (V-complement k (decr ν) ins)))
           (cong (sn ! *_) (sym (aitken (complement k ν))))))
  where
    sn = size (rows ν)
    sm = size (rows (complement k ν))

-- |ν| + |ν^c| = a·k.
complement-size : ∀ k (ν : Partition a) → Inside k (rows ν) →
  size (rows ν) + size (rows (complement k ν)) ≡ a * k
complement-size k ν = size-compl k

-- (ν^c)^c = ν.
complement-involutive : ∀ k (ν : Partition a) → Inside k (rows ν) → rows (complement k (complement k ν)) ≡ rows ν
complement-involutive k ν = compl-compl k
