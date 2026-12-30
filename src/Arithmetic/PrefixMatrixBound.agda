{-# OPTIONS --safe --without-K #-}
-- Prefix bound (l_k ≤ g_k, 0 ≤ Σ_{i<k}(g_i − l_i) ≤ v(d_k)) for the local profile of an integer matrix.
--
-- Setting. A is an integer m × n matrix, x scores the columns, v is a valuation given by powers pw w.
-- The score of a k-minor with rows I and columns J is Σ_b x(J b) − v(det A_{I,J}); D_k is the largest
-- score of a minor with nonzero determinant, and l_k = D_{k+1} − D_k is the local profile.
-- The greedy data are columns c_0, c_1, … with g_k = x(c_k), the prefix selections J_k = (c_0 … c_{k−1}),
-- and integers d_k that are greatest common divisors of the k-minors with columns J_k.
-- Hypotheses (for k ≤ N): d_k ≠ 0, and the greedy threshold property: every column selection of size
-- k+1 with a nonzero minor contains a column of score ≤ g_k (the rank threshold of the greedy basis).
-- Result (`matrix-prefix-bound`): D_0 = 0 and, with V_k = v(d_k),
--     l_k ≤ g_k,    l_k := D_{k+1} − D_k,    0 ≤ Σ_{i<k} (g_i − l_i) ≤ V_k      for k ≤ N,
-- together with the weighted forms of `Arithmetic.PrefixProfileBound`.
-- Proof. `Arithmetic.PrefixValuationBound.descend` gives D_{k+1} ≤ D_k + g_k, `least-minor` gives
-- Σ_{i<k} g_i − V_k ≤ D_k, and `Arithmetic.PrefixProfileBound.prefix-bound` assembles them.
-- Source: Murota, Discrete Convex Analysis, §5.2 (valuated matroid greedy), with the valuation of
-- determinantal divisors as in Smith normal form.
module Arithmetic.PrefixMatrixBound where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
import Data.Nat.Properties as NP
open import Data.Fin.Base as Fin using (Fin; toℕ; funToFin; finToFun; combine; remQuot) renaming (zero to fz; suc to fs)
open import Data.Fin.Properties using (any?; remQuot-combine; finToFun-funToFin)
open import Data.Integer.Base as ℤ using (ℤ; +_; _+_; _-_; -_; _≤_)
import Data.Integer.Properties as ZP
open import Data.Integer.Divisibility.Signed using (_∣_)
open import Data.Product.Base using (_×_; _,_; ∃; proj₁; proj₂)
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (yes; no; Dec)
open import Relation.Nullary.Decidable using (¬?)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring ZP.+-*-commutativeRing) using (Matrix)
open import Matrix.Determinant ZP.+-*-commutativeRing using (det; det-cong)
open import Arithmetic.PrefixValuationBound

-- A finite maximum among the elements satisfying a decidable predicate.
argmax : ∀ {k} (f : Fin k → ℤ) (P : Fin k → Set) → (∀ a → Dec (P a)) → ∃ P →
  ∃ λ a → P a × ∀ b → P b → f b ℤ.≤ f a
argmax {zero} f P dec (() , _)
argmax {suc k} f P dec (a , Pa) = go (any? (λ b → dec (fs b)))
  where
    go : Dec (∃ λ b → P (fs b)) → ∃ λ a → P a × ∀ b → P b → f b ℤ.≤ f a
    go (no none) = fz , zeroP , least
      where
        zeroP : P fz
        zeroP = pick a Pa
          where pick : ∀ a → P a → P fz
                pick fz p = p
                pick (fs b) p = ⊥-elim (none (b , p))
        least : ∀ b → P b → f b ≤ f fz
        least fz _ = ZP.≤-refl
        least (fs b) p = ⊥-elim (none (b , p))
    go (yes ex) with argmax (λ b → f (fs b)) (λ b → P (fs b)) (λ b → dec (fs b)) ex
    ... | (a′ , Pa′ , m) = choose (dec fz)
      where
        choose : Dec (P fz) → ∃ λ a → P a × ∀ b → P b → f b ℤ.≤ f a
        choose (no ¬P0) = fs a′ , Pa′ , λ { fz p → ⊥-elim (¬P0 p) ; (fs b) p → m b p }
        choose (yes P0) with ZP.≤-total (f fz) (f (fs a′))
        ... | inj₁ le = fs a′ , Pa′ , λ { fz _ → le ; (fs b) p → m b p }
        ... | inj₂ ge = fz , P0 , λ { fz _ → ZP.≤-refl ; (fs b) p → ZP.≤-trans (m b p) ge }

open import Finite.SumZ using (sumZ; sumZ-head)
import Arithmetic.PrefixProfileBound as PP

wsum-cong : ∀ {k} {f g : Fin k → ℤ} → (∀ b → f b ≡ g b) → wsum f ≡ wsum g
wsum-cong {zero} _ = refl
wsum-cong {suc k} e = cong₂ _+_ (e fz) (wsum-cong (λ b → e (fs b)))

wsum-sumZ : ∀ k (f : ℕ → ℤ) → wsum {k} (λ b → f (toℕ b)) ≡ sumZ k f
wsum-sumZ zero f = refl
wsum-sumZ (suc k) f = trans (cong (λ z → f 0 + z) (wsum-sumZ k (λ i → f (suc i)))) (sym (sumZ-head k f))

-- Optimize any extensional score over the nonzero minors of a fixed
-- size. Row shifts and valuation penalties may vary between objectives.
module _ {m n : ℕ} (A : Matrix m n) (k : ℕ) where
  private
    minor : (Fin k → Fin m) → (Fin k → Fin n) → ℤ
    minor I J = det (λ a b → A (I a) (J b))

    minor-cong : ∀ {I I′ J J′} → (∀ a → I a ≡ I′ a) → (∀ b → J b ≡ J′ b) →
      minor I J ≡ minor I′ J′
    minor-cong eI eJ = det-cong (λ a b → cong₂ A (eI a) (eJ b))

  best-minor : (sc : (Fin k → Fin m) → (Fin k → Fin n) → ℤ) →
    (∀ {I I′ J J′} → (∀ a → I a ≡ I′ a) → (∀ b → J b ≡ J′ b) → sc I J ≡ sc I′ J′) →
    (∃ λ I → ∃ λ J → minor I J ≢ + 0) →
    ∃ λ I → ∃ λ J → minor I J ≢ + 0 × (∀ R C → minor R C ≢ + 0 → sc R C ≤ sc I J)
  best-minor sc respects (I₀ , J₀ , nz₀) = I* , J* , nz* , maxi
    where
      Q : ℕ
      Q = m ℕ.^ k ℕ.* n ℕ.^ k

      I′ : Fin Q → Fin k → Fin m
      I′ e = finToFun (proj₁ (remQuot {m ℕ.^ k} (n ℕ.^ k) e))
      J′ : Fin Q → Fin k → Fin n
      J′ e = finToFun (proj₂ (remQuot {m ℕ.^ k} (n ℕ.^ k) e))

      Pt : Fin Q → Set
      Pt e = minor (I′ e) (J′ e) ≢ + 0

      dec : ∀ e → Dec (Pt e)
      dec e = ¬? (minor (I′ e) (J′ e) ZP.≟ + 0)

      rep : ∀ I J → ∃ λ e → (∀ a → I′ e a ≡ I a) × (∀ b → J′ e b ≡ J b)
      rep I J = combine (funToFin I) (funToFin J) , eI , eJ
        where
          rq : remQuot {m ℕ.^ k} (n ℕ.^ k) (combine (funToFin I) (funToFin J)) ≡ (funToFin I , funToFin J)
          rq = remQuot-combine (funToFin I) (funToFin J)
          eI : ∀ a → I′ (combine (funToFin I) (funToFin J)) a ≡ I a
          eI a = trans (cong (λ p → finToFun (proj₁ p) a) rq) (finToFun-funToFin I a)
          eJ : ∀ b → J′ (combine (funToFin I) (funToFin J)) b ≡ J b
          eJ b = trans (cong (λ p → finToFun (proj₂ p) b) rq) (finToFun-funToFin J b)

      ex : ∃ Pt
      ex with rep I₀ J₀
      ... | e , eI , eJ = e , λ z → nz₀ (trans (sym (minor-cong eI eJ)) z)

      am = argmax (λ e → sc (I′ e) (J′ e)) Pt dec ex
      e* = proj₁ am
      I* = I′ e*
      J* = J′ e*
      nz* = proj₁ (proj₂ am)

      maxi : ∀ I J → minor I J ≢ + 0 → sc I J ≤ sc I* J*
      maxi I J nz with rep I J
      ... | e , eI , eJ = ZP.≤-trans (ZP.≤-reflexive (sym (respects eI eJ)))
          (proj₂ (proj₂ am) e (λ z → nz (trans (sym (minor-cong eI eJ)) z)))

module _ (pw : ℕ → ℤ) (v : ℤ → ℕ)
  (pw-div : ∀ {w w′} → w ℕ.≤ w′ → pw w ∣ pw w′)
  (vdiv : ∀ n → pw (v n) ∣ n)
  (vmax : ∀ {n w} → n ≢ + 0 → pw w ∣ n → w ℕ.≤ v n)
  (v1 : v (+ 1) ≡ 0)
  {m n : ℕ} (A : Matrix m n) (x : Fin n → ℤ) (N : ℕ) (c : ℕ → Fin n) (d : ℕ → ℤ)
  where

  open Descent pw v pw-div vdiv vmax A x

  Jk : ∀ k → Fin k → Fin n
  Jk k b = c (toℕ b)

  g : ℕ → ℤ
  g k = x (c k)

  V : ℕ → ℤ
  V k = + v (d k)

  sc : ∀ {k} → (Fin k → Fin m) → (Fin k → Fin n) → ℤ
  sc I J = wsum (λ b → x (J b)) - + v (mnr I J)

  IsMax : ℕ → ℤ → Set
  IsMax k t = Reach k t × ∀ t′ → Reach k t′ → t′ ≤ t

  mnr-cong : ∀ {k} {I I′ : Fin k → Fin m} {J J′ : Fin k → Fin n} →
    (∀ a → I a ≡ I′ a) → (∀ b → J b ≡ J′ b) → mnr I J ≡ mnr I′ J′
  mnr-cong eI eJ = det-cong (λ a b → cong₂ A (eI a) (eJ b))

  sc-cong : ∀ {k} {I I′ : Fin k → Fin m} {J J′ : Fin k → Fin n} →
    (∀ a → I a ≡ I′ a) → (∀ b → J b ≡ J′ b) → sc I J ≡ sc I′ J′
  sc-cong eI eJ = cong₂ (λ s z → s - + v z) (wsum-cong (λ b → cong x (eJ b))) (mnr-cong eI eJ)

  -- The best score over all k-minors with nonzero determinant exists when one such minor does.
  best : ∀ k → (∃ λ (I : Fin k → Fin m) → ∃ λ (J : Fin k → Fin n) → mnr I J ≢ + 0) → ∃ (IsMax k)
  best k witness with best-minor A k sc sc-cong witness
  ... | I , J , nz , upper = sc I J , (I , J , nz , ZP.≤-refl) ,
    λ { _ (R , C , ne , le) → ZP.≤-trans le (upper R C ne) }

  module Greedy
    (d≠0 : ∀ k → k ℕ.≤ N → d k ≢ + 0)
    (d-div : ∀ k → k ℕ.≤ N → ∀ (I : Fin k → Fin m) → d k ∣ mnr I (Jk k))
    (d-great : ∀ k → k ℕ.≤ N → ∀ h → (∀ (I : Fin k → Fin m) → h ∣ mnr I (Jk k)) → h ∣ d k)
    (thr : ∀ k → suc k ℕ.≤ N → ∀ (I : Fin (suc k) → Fin m) (J : Fin (suc k) → Fin n) →
       mnr I J ≢ + 0 → ∃ λ q → x (J q) ≤ g k)
    (d0 : v (d 0) ≡ 0) where

    lower-reach : ∀ k → k ℕ.≤ N → Reach k (wsum (λ b → x (Jk k b)) - V k)
    lower-reach k k≤N with least-minor pw v pw-div vdiv vmax A (Jk k) (d k) (d≠0 k k≤N) (d-div k k≤N) (d-great k k≤N)
    ... | I , nz , le = I , Jk k , nz , ZP.+-monoʳ-≤ (wsum (λ b → x (Jk k b))) (ZP.neg-mono-≤ (ℤ.+≤+ le))

    best-at : ∀ k → k ℕ.≤ N → ∃ (IsMax k)
    best-at k k≤N with lower-reach k k≤N
    ... | I , J , nz , _ = best k (I , J , nz)

    abstract
      Dsel : ∀ k → Dec (k ℕ.≤ N) → ℤ
      Dsel k (yes p) = proj₁ (best-at k p)
      Dsel k (no _) = + 0

      D : ℕ → ℤ
      D k = Dsel k (k NP.≤? N)

      D-max : ∀ k → k ℕ.≤ N → IsMax k (D k)
      D-max k k≤N with k NP.≤? N
      ... | yes p = proj₂ (best-at k p)
      ... | no ¬p = ⊥-elim (¬p k≤N)

    -- The empty minor has determinant 1 and score 0.
    D0 : D 0 ≡ + 0
    D0 = ZP.≤-antisym upper lower0
      where
        z : Reach 0 (+ 0)
        z = (λ ()) , (λ ()) , (λ ()) , ZP.≤-reflexive (sym (cong (λ k → + 0 - + k) v1))
        lower0 : + 0 ≤ D 0
        lower0 = proj₂ (D-max 0 ℕ.z≤n) (+ 0) z
        upper : D 0 ≤ + 0
        upper with proj₁ (D-max 0 ℕ.z≤n)
        ... | I , J , nz , le = ZP.≤-trans le (ZP.≤-reflexive (cong (λ k → + 0 - + k) v1))

    step : ∀ k → k ℕ.< N → D (suc k) ≤ D k + g k
    step k k<N = ZP.≤-trans (ZP.≤-reflexive (sym (alg (D (suc k)) (g k)))) (ZP.+-monoˡ-≤ (g k) bnd)
      where
        r : Reach k (D (suc k) - g k)
        r = descend {k} (g k) (thr k k<N) {D (suc k)} (proj₁ (D-max (suc k) k<N))
        bnd : D (suc k) - g k ≤ D k
        bnd = proj₂ (D-max k (NP.<⇒≤ k<N)) (D (suc k) - g k) r
        alg : ∀ a b → (a - b) + b ≡ a
        alg = solve-∀

    lower : ∀ k → k ℕ.≤ N → sumZ k g - V k ≤ D k
    lower k k≤N = ZP.≤-trans (ZP.≤-reflexive (cong (λ z → z - V k) (sym (wsum-sumZ k g))))
      (proj₂ (D-max k k≤N) _ (lower-reach k k≤N))

    V0 : V 0 ≡ + 0
    V0 = cong +_ d0

    -- The local profile l_k = D_{k+1} − D_k.
    prof : ℕ → ℤ
    prof k = D (suc k) - D k

    matrix-prefix-bound : ∀ k → k ℕ.≤ N →
      (sumZ k prof ≤ sumZ k g) × (sumZ k g - sumZ k prof ≤ V k)
    matrix-prefix-bound = PP.prefix-bound N D g V D0 V0 step lower

    profile-≤-g : ∀ k → k ℕ.< N → prof k ≤ g k
    profile-≤-g = PP.l≤g N D g V D0 V0 step lower
