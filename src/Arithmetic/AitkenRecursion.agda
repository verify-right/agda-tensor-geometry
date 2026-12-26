{-# OPTIONS --safe --without-K #-}

-- The branching rule for standard Young tableaux, cleared of denominators.
--
-- For a partition ν with a rows put  b_i = ν_i + (a − i),  i = 1..a, and
--   Fb ν = Π b_i!,   V(b) = Π_{i<j} (b_i − b_j)   (in ℤ).
-- Aitken's formula  #SYT(ν) · Π b_i! = n! · V(b)  (n = |ν|)  is proved in
-- `Arithmetic.AitkenFormula` by induction on n.  This module proves the
-- inductive step: if the formula holds for all shapes of size n, it holds
-- for every shape of size n+1.
--
-- The step sums  #SYT(ν) = Σ_{corners k} #SYT(ν − e_k)  against the
-- identity  |ν| · V(b) = Σ_k b_k · V(b − e_k)  of `Arithmetic.VandermondeShift`.
-- A removable corner k satisfies  b(ν − e_k) = b(ν) − e_k  and
-- b_k! = b_k (b_k − 1)!.  A position k that is not a corner contributes 0:
-- either b_k = 0, or ν_k = ν_{k+1}, so that V(b − e_k) has the factor
-- (b_k − 1) − b_{k+1} = 0.
--
-- References:  A. C. Aitken, "The monomial expansion of determinantal
-- symmetric functions", Proc. Roy. Soc. Edinburgh 61 (1943);
-- G. Frobenius, "Über die Charaktere der symmetrischen Gruppe" (1900).

module Arithmetic.AitkenRecursion where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _*_; _!; pred)
open import Data.Nat.Properties as ℕₚ using (_≤?_; ≤-antisym; ≰⇒>)
open import Data.Integer.Base using (ℤ; +_; 1ℤ; 0ℤ) renaming (_+_ to _+ᶻ_; _*_ to _*ᶻ_; _-_ to _-ᶻ_)
import Data.Integer.Properties as ℤₚ
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Vec.Base using (Vec; []; _∷_; lookup; _[_]≔_; map)
import Data.Vec.Properties as Vecₚ
open import Data.Nat.Base using (z≤n)
open import Data.Vec.Relation.Unary.Linked using (_∷_)
open import Data.Empty using (⊥-elim)
open import Function.Base using (_∘_)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; sym; trans)
open import Relation.Binary.PropositionalEquality.Properties using (module ≡-Reasoning)
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Properties.CommutativeMonoid.Sum ℕₚ.+-0-commutativeMonoid using () renaming (sum to ∑)
open import Algebra.Properties.Semiring.Sum (CommutativeRing.semiring ℤₚ.+-*-commutativeRing)
  using (sum; sum-cong-≋; *-distribˡ-sum)
open import Polynomial.IntegerSolver ℤₚ.+-*-commutativeRing using (solve; _:+_; _:*_; _:=_; :-_; con)
open import Arithmetic.VandermondeShift ℤₚ.+-*-commutativeRing using (Vd; e₁; tri; nat; shift-identity-desc)
open import Arithmetic.DividedDifference ℤₚ.+-*-commutativeRing using (prodV)
open import Arithmetic.YoungDiagram
open ≡-Reasoning

private variable
  a m n : ℕ

------------------------------------------------------------------------
-- The shifted parts b_i = ν_i + (a − i) and the factorial product

bn : Vec ℕ a → Vec ℕ a
bn []            = []
bn {suc m} (x ∷ u) = (x + m) ∷ bn u

bv : Vec ℕ a → Vec ℤ a
bv ν = map +_ (bn ν)

-- Π b_i!
Fb : Vec ℕ a → ℕ
Fb []            = 1
Fb {suc m} (x ∷ u) = ((x + m) !) * Fb u

------------------------------------------------------------------------
-- Σ b_i − a(a−1)/2 = |ν|

nat≡pos : ∀ m → nat m ≡ + m
nat≡pos zero    = refl
nat≡pos (suc m) = cong (1ℤ +ᶻ_) (nat≡pos m)

e₁-bv : ∀ (u : Vec ℕ a) → e₁ (bv u) -ᶻ tri a ≡ + size u
e₁-bv [] = refl
e₁-bv {suc m} (x ∷ u) = trans step (trans (cong (+ x +ᶻ_) (e₁-bv u)) (sym (ℤₚ.pos-+ x (size u))))
  where
    E = e₁ (bv u)
    step : ((+ (x + m)) +ᶻ E) -ᶻ (tri m +ᶻ nat m) ≡ + x +ᶻ (E -ᶻ tri m)
    step = trans (cong (λ z → ((+ (x + m)) +ᶻ E) -ᶻ (tri m +ᶻ z)) (nat≡pos m))
           (trans (cong (λ z → (z +ᶻ E) -ᶻ (tri m +ᶻ + m)) (ℤₚ.pos-+ x m))
             (solve 4 (λ X M E T → ((X :+ M) :+ E) :+ :- (T :+ M) := X :+ (E :+ :- T)) refl (+ x) (+ m) E (tri m)))

------------------------------------------------------------------------
-- Removing a corner

bv-dec : ∀ {ν : Vec ℕ a} {k} → Corner ν k → bv (dec ν k) ≡ bv ν [ k ]≔ (lookup (bv ν) k -ᶻ 1ℤ)
bv-dec here-last = refl
bv-dec (here _)  = refl
bv-dec (there c) = cong (_ ∷_) (bv-dec c)

private
  swap : ∀ p b f → p * (b * f) ≡ b * (p * f)
  swap p b f = trans (sym (ℕₚ.*-assoc p b f)) (trans (cong (_* f) (ℕₚ.*-comm p b)) (ℕₚ.*-assoc b p f))

-- b_k! = b_k (b_k − 1)!
Fb-dec : ∀ {ν : Vec ℕ a} {k} → Corner ν k → Fb ν ≡ lookup (bn ν) k * Fb (dec ν k)
Fb-dec {ν = suc x ∷ []} here-last = ℕₚ.*-assoc (suc (x + 0)) ((x + 0) !) 1
Fb-dec (here {x} {y} {m} {ys} _) = ℕₚ.*-assoc (suc (x + suc m)) ((x + suc m) !) (Fb (y ∷ ys))
Fb-dec (there {x} {m} {ν} {k} c) = trans (cong (((x + m) !) *_) (Fb-dec c)) (swap ((x + m) !) (lookup (bn ν) k) (Fb (dec ν k)))

lookup-bv : ∀ (ν : Vec ℕ a) k → lookup (bv ν) k ≡ + lookup (bn ν) k
lookup-bv ν k = Vecₚ.lookup-map k +_ (bn ν)

------------------------------------------------------------------------
-- Positions that are not corners contribute zero

zr : ∀ (x : ℤ) {y} → y ≡ 0ℤ → x *ᶻ y ≡ 0ℤ
zr x p = trans (cong (x *ᶻ_) p) (ℤₚ.*-zeroʳ x)

-- Two equal leading entries make V vanish.
Vd-equal : ∀ {c b} {t : Vec ℤ m} → c ≡ b → Vd (c ∷ b ∷ t) ≡ 0ℤ
Vd-equal {b = b} {t} refl = zr (Vd (b ∷ t)) (trans (cong (_*ᶻ prodV (map (λ m → b -ᶻ m) t)) (ℤₚ.+-inverseʳ b)) (ℤₚ.*-zeroˡ (prodV (map (λ m → b -ᶻ m) t))))

-- b_k · V(b − e_k)
Vk : ∀ (ν : Vec ℕ a) (k : Fin a) → ℤ
Vk ν k = Vd (bv ν [ k ]≔ (lookup (bv ν) k -ᶻ 1ℤ))

Tm : ∀ (ν : Vec ℕ a) (k : Fin a) → ℤ
Tm ν k = lookup (bv ν) k *ᶻ Vk ν k

Vk-equal : ∀ x y (ys : Vec ℕ m) → (+ (x + suc m)) -ᶻ 1ℤ ≡ + (y + m) → Vk (x ∷ y ∷ ys) zero ≡ 0ℤ
Vk-equal {m} x y ys eq = Vd-equal {c = (+ (x + suc m)) -ᶻ 1ℤ} {b = + (y + m)} {t = bv ys} eq

tm-zero : ∀ (b c : ℤ) {m} (t : Vec ℤ m) → b *ᶻ Vd t ≡ 0ℤ → b *ᶻ Vd (c ∷ t) ≡ 0ℤ
tm-zero b c t h =
  trans (sym (ℤₚ.*-assoc b (Vd t) P)) (trans (cong (_*ᶻ P) h) (ℤₚ.*-zeroˡ P))
  where P = prodV (map (λ m → c -ᶻ m) t)

noncorner : ∀ (ν : Vec ℕ a) → Decreasing ν → ∀ k → ¬ Corner ν k → Tm ν k ≡ 0ℤ
noncorner (zero ∷ [])  _ zero ¬c = ℤₚ.*-zeroˡ (Vk (zero ∷ []) zero)
noncorner (suc x ∷ []) _ zero ¬c = ⊥-elim (¬c here-last)
noncorner (x ∷ []) _ (suc ())
noncorner ν@(zero ∷ y ∷ ys) (z≤n ∷ d) zero ¬c = zr (lookup (bv ν) zero) {Vk ν zero} (Vk-equal zero zero ys refl)
noncorner ν@(suc x ∷ y ∷ ys) (h ∷ d) zero ¬c with y ≤? x
... | yes p = ⊥-elim (¬c (here p))
... | no ¬p with ≤-antisym h (≰⇒> ¬p)
...   | refl = zr (lookup (bv ν) zero) {Vk ν zero} (Vk-equal (suc x) (suc x) ys (cong +_ (ℕₚ.+-suc x _)))
noncorner {suc m} (x ∷ w@(_ ∷ _)) (_ ∷ d) (suc k) ¬c =
  tm-zero (lookup (bv w) k) (+ (x + m)) (bv w [ k ]≔ (lookup (bv w) k -ᶻ 1ℤ)) (noncorner w d k (λ c → ¬c (there c)))

------------------------------------------------------------------------
-- The inductive step

-- Aitken's formula for all partitions with a rows and size n.
Ind : ∀ a → ℕ → Set
Ind a n = ∀ (ν : Partition a) → size (rows ν) ≡ n →
  + (cnt n ν * Fb (rows ν)) ≡ + (n !) *ᶻ Vd (bv (rows ν))

pos-sum : ∀ {n} (f : Fin n → ℕ) → + (∑ f) ≡ sum (λ k → + f k)
pos-sum {zero}  f = refl
pos-sum {suc n} f = trans (ℤₚ.pos-+ (f zero) (∑ (λ k → f (suc k)))) (cong (+ f zero +ᶻ_) (pos-sum (λ k → f (suc k))))

∑-* : ∀ {n} (f : Fin n → ℕ) c → ∑ f * c ≡ ∑ (λ k → f k * c)
∑-* {zero}  f c = refl
∑-* {suc n} f c = trans (ℕₚ.*-distribʳ-+ c (f zero) (∑ (λ k → f (suc k)))) (cong (λ z → f zero * c + z) (∑-* (λ k → f (suc k)) c))

-- Each position contributes  n! · b_k V(b − e_k)  (to the right) or the
-- count of the shape with the corner removed (to the left).
term-eq : ∀ n (ν : Partition a) k (d : Dec (Corner (rows ν) k)) → Ind a n → size (rows ν) ≡ suc n →
  + (cnt-term n ν k d * Fb (rows ν)) ≡ + (n !) *ᶻ Tm (rows ν) k
term-eq n ν k (no ¬c) ih sz = sym (trans (cong (+ (n !) *ᶻ_) (noncorner (rows ν) (decr ν) k ¬c)) (ℤₚ.*-zeroʳ (+ (n !))))
term-eq n ν k (yes c) ih sz = begin
  + (cnt n ν′ * Fb ρ)
    ≡⟨ cong (λ z → + (cnt n ν′ * z)) (Fb-dec c) ⟩
  + (cnt n ν′ * (bk * Fb ρ′))
    ≡⟨ cong +_ (swap (cnt n ν′) bk (Fb ρ′)) ⟩
  + (bk * (cnt n ν′ * Fb ρ′))
    ≡⟨ ℤₚ.pos-* bk _ ⟩
  + bk *ᶻ + (cnt n ν′ * Fb ρ′)
    ≡⟨ cong (+ bk *ᶻ_) (ih ν′ szν′) ⟩
  + bk *ᶻ (+ (n !) *ᶻ Vd (bv ρ′))
    ≡⟨ cong (λ z → + bk *ᶻ (+ (n !) *ᶻ Vd z)) (bv-dec c) ⟩
  + bk *ᶻ (+ (n !) *ᶻ Vk ρ k)
    ≡⟨ cong (λ z → z *ᶻ (+ (n !) *ᶻ Vk ρ k)) (sym (lookup-bv ρ k)) ⟩
  lookup (bv ρ) k *ᶻ (+ (n !) *ᶻ Vk ρ k)
    ≡⟨ solve 3 (λ b f v → b :* (f :* v) := f :* (b :* v)) refl (lookup (bv ρ) k) (+ (n !)) (Vk ρ k) ⟩
  + (n !) *ᶻ Tm ρ k ∎
  where
    ρ  = rows ν
    ν′ = remove ν c
    ρ′ = dec ρ k
    bk = lookup (bn ρ) k
    szν′ : size ρ′ ≡ n
    szν′ = ℕₚ.suc-injective (trans (sym (dec-size c)) sz)

-- (n+1)! · V(b) = Σ over corners of b_k (n!) V(b − e_k), so Aitken's
-- formula for size n implies it for size n+1.
recursion : ∀ n → Ind a n → Ind a (suc n)
recursion n ih ν sz = begin
  + (∑ f * Fb ρ)
    ≡⟨ cong +_ (∑-* f (Fb ρ)) ⟩
  + (∑ (λ k → f k * Fb ρ))
    ≡⟨ pos-sum (λ k → f k * Fb ρ) ⟩
  sum (λ k → + (f k * Fb ρ))
    ≡⟨ sum-cong-≋ {_} {λ k → + (f k * Fb ρ)} {λ k → + (n !) *ᶻ Tm ρ k} (λ k → term-eq n ν k (corner? ρ k) ih sz) ⟩
  sum (λ k → + (n !) *ᶻ Tm ρ k)
    ≡⟨ sym (*-distribˡ-sum (+ (n !)) (Tm ρ)) ⟩
  + (n !) *ᶻ sum (Tm ρ)
    ≡⟨ cong (+ (n !) *ᶻ_) (sym shift) ⟩
  + (n !) *ᶻ (+ (suc n) *ᶻ Vd (bv ρ))
    ≡⟨ solve 3 (λ f s v → f :* (s :* v) := s :* f :* v) refl (+ (n !)) (+ (suc n)) (Vd (bv ρ)) ⟩
  (+ (suc n) *ᶻ + (n !)) *ᶻ Vd (bv ρ)
    ≡⟨ cong (_*ᶻ Vd (bv ρ)) (sym (ℤₚ.pos-* (suc n) (n !))) ⟩
  + (suc n !) *ᶻ Vd (bv ρ) ∎
  where
    ρ = rows ν
    f = λ k → cnt-term n ν k (corner? ρ k)
    shift : + (suc n) *ᶻ Vd (bv ρ) ≡ sum (Tm ρ)
    shift = trans (cong (λ z → + z *ᶻ Vd (bv ρ)) (sym sz))
              (trans (cong (_*ᶻ Vd (bv ρ)) (sym (e₁-bv ρ))) (shift-identity-desc (bv ρ)))
