{-# OPTIONS --safe --without-K #-}
-- The maximal weighted-minor score is concave in the minor size.
--
-- Fix an integer matrix A, column scores x_j = M − e_j (e_j ∈ ℕ) and a valuation v with powers pw w = p^w.
-- The score of a k-minor with J as column set is Σ_{j∈J} x_j − v(det A_{I,J}), and D_k is the maximal
-- score over nonzero k-minors. Then
--     D_k = k·M − v(g_k(B)),   B = A · diag(p^{e_j}),                   (`max-score`)
-- where g_k(B) is the product of the first k Smith invariant factors of B (the gcd of its k-minors), and
--     D_k + D_{k+2} ≤ 2·D_{k+1}                                         (`concave`).
-- Proof. A k-minor of B is the k-minor of A times p^{Σ_{j∈J} e_j}, so v(det B_{I,J}) = v(det A_{I,J}) + Σ e_j
-- and the score of (I,J) is k·M − v(det B_{I,J}). Maximising the score minimises v(det B_{I,J}) over nonzero
-- k-minors. That minimum m satisfies p^m ∣ every k-minor of B, so p^m ∣ g_k (`Integer.SmithDivisors.Divisors.greatest`),
-- while g_k divides every k-minor (`divides`), so v(g_k) ≤ m. Concavity is log-concavity of Smith prefix
-- products, `Arithmetic.SmithPrefixConcave.prefix-concave`, taken through the multiplicative valuation.
-- Hypotheses on the valuation beyond `Arithmetic.PrefixValuationBound`: multiplicativity on nonzero integers and
-- v(p^w) = w, which hold for a prime p.
-- Source: elementary divisors and Smith normal form, F. R. Gantmacher, The Theory of Matrices, Vol. 1, Ch. VI.
open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Integer.Base as ℤ using (ℤ; +_; _-_)
import Data.Integer.Properties as ZP
open import Data.Integer.Divisibility.Signed using (_∣_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring ZP.+-*-commutativeRing) using (Matrix)

module Arithmetic.MinorScoreConcave
  (pw : ℕ → ℤ) (v : ℤ → ℕ)
  (pw-div : ∀ {w w′} → w ℕ.≤ w′ → pw w ∣ pw w′)
  (vdiv : ∀ n → pw (v n) ∣ n)
  (vmax : ∀ {n w} → n ≢ + 0 → pw w ∣ n → w ℕ.≤ v n)
  (pw-nz : ∀ w → pw w ≢ + 0)
  (pw-zero : pw 0 ≡ + 1)
  (pw-add : ∀ a b → pw (a ℕ.+ b) ≡ pw a ℤ.* pw b)
  (v-pw : ∀ w → v (pw w) ≡ w)
  (v-mul : ∀ {a b} → a ≢ + 0 → b ≢ + 0 → v (a ℤ.* b) ≡ v a ℕ.+ v b)
  {m n : ℕ} (A : Matrix m n) (x : Fin n → ℤ) (M : ℤ) (e : Fin n → ℕ) (ex : ∀ j → x j ≡ M - + e j)
  where

open import Data.Nat.Base using (zero; suc)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (zero; suc)
open import Data.Integer.Base using (_+_; -_; _≤_)
open import Data.Integer.Divisibility.Signed using (divides; ∣-trans; 0∣⇒≡0; ∣ᵤ⇒∣)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂; subst; subst₂)
open import Data.Product.Base using (_×_; _,_; ∃; proj₁; proj₂)
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (yes; no)
open import Matrix.Determinant ZP.+-*-commutativeRing using (det; ∏; det-column-scale)
open import Integer.Smith using (smith; Result; normal)
open import Integer.SmithDivisors using (module Divisors)
open import Integer.SmithPrefix using (prefix)
open import Arithmetic.PrefixValuationBound using (wsum; module Descent)
open import Arithmetic.SmithPrefixConcave using (prefix-concave)

open Descent pw v pw-div vdiv vmax A x using (mnr; Reach)

private
  variable k : ℕ

IsMax : ℕ → ℤ → Set
IsMax k t = Reach k t × ∀ t′ → Reach k t′ → t′ ≤ t

-- The scaled matrix B = A · diag(p^{e_j}).
B : Matrix m n
B i j = A i j ℤ.* pw (e j)

mB : ∀ {k} → (Fin k → Fin m) → (Fin k → Fin n) → ℤ
mB I J = det (λ a b → B (I a) (J b))

nsum : ∀ {k} → (Fin k → ℕ) → ℕ
nsum {zero} f = 0
nsum {suc k} f = f zero ℕ.+ nsum (λ b → f (suc b))

KM : ℕ → ℤ
KM k = wsum {k} (λ _ → M)

∏-pw : ∀ {k} (f : Fin k → ℕ) → ∏ (λ b → pw (f b)) ≡ pw (nsum f)
∏-pw {zero} f = sym pw-zero
∏-pw {suc k} f = trans (cong (pw (f zero) ℤ.*_) (∏-pw (λ b → f (suc b)))) (sym (pw-add _ _))

minor-scale : ∀ {k} (I : Fin k → Fin m) (J : Fin k → Fin n) →
  mB I J ≡ mnr I J ℤ.* pw (nsum (λ b → e (J b)))
minor-scale I J = trans (det-column-scale (λ b → pw (e (J b))) (λ a b → A (I a) (J b)))
  (cong (mnr I J ℤ.*_) (∏-pw (λ b → e (J b))))

nz-B : ∀ {k} (I : Fin k → Fin m) (J : Fin k → Fin n) → mnr I J ≢ + 0 → mB I J ≢ + 0
nz-B I J nz z with ZP.i*j≡0⇒i≡0∨j≡0 (mnr I J) {pw (nsum (λ b → e (J b)))} (trans (sym (minor-scale I J)) z)
... | inj₁ a = nz a
... | inj₂ b = pw-nz _ b

nz-A : ∀ {k} (I : Fin k → Fin m) (J : Fin k → Fin n) → mB I J ≢ + 0 → mnr I J ≢ + 0
nz-A I J nz z = nz (trans (minor-scale I J) (trans (cong (ℤ._* pw (nsum (λ b → e (J b)))) z) (ZP.*-zeroˡ (pw (nsum (λ b → e (J b)))))))

v-B : ∀ {k} (I : Fin k → Fin m) (J : Fin k → Fin n) → mnr I J ≢ + 0 →
  v (mB I J) ≡ v (mnr I J) ℕ.+ nsum (λ b → e (J b))
v-B I J nz = trans (cong v (minor-scale I J)) (trans (v-mul nz (pw-nz _))
  (cong (v (mnr I J) ℕ.+_) (v-pw _)))

wsum-x : ∀ {k} (J : Fin k → Fin n) → wsum (λ b → x (J b)) ≡ KM k - + nsum (λ b → e (J b))
wsum-x {zero} J = refl
wsum-x {suc k} J = trans (cong₂ _+_ (ex (J zero)) (wsum-x (λ b → J (suc b)))) (alg M (+ e (J zero)) (KM k) (+ nsum (λ b → e (J (suc b)))))
  where
  alg : ∀ M a K s → (M - a) + (K - s) ≡ (M + K) - (a + s)
  alg = solve-∀

-- The score of a nonzero minor is k·M minus the valuation of the corresponding minor of B.
score : ∀ {k} (I : Fin k → Fin m) (J : Fin k → Fin n) → mnr I J ≢ + 0 →
  wsum (λ b → x (J b)) - + v (mnr I J) ≡ KM k - + v (mB I J)
score {k} I J nz = trans (cong (_- + v (mnr I J)) (wsum-x J))
  (trans (alg (KM k) (+ nsum (λ b → e (J b))) (+ v (mnr I J))) (cong (λ z → KM k - + z) (sym (v-B I J nz))))
  where
  alg : ∀ K s a → (K - s) - a ≡ K - (a + s)
  alg = solve-∀

-- Smith form of B.
rB : Result B
rB = smith B

module DB = Divisors rB

G : ℕ → ℤ
G k = + prefix (normal rB) k

dvd-v : ∀ {a b} → b ≢ + 0 → a ∣ b → v a ℕ.≤ v b
dvd-v nz h = vmax nz (∣-trans (vdiv _) h)

cancelˡ-≤ : ∀ K a b → K + a ≤ K + b → a ≤ b
cancelˡ-≤ K a b h = subst₂ _≤_ (cl K a) (cl K b) (ZP.+-monoʳ-≤ (- K) h)
  where
  cl : ∀ K a → - K + (K + a) ≡ a
  cl = solve-∀

zero-div : ∀ d → d ∣ + 0
zero-div d = divides (+ 0) (sym (ZP.*-zeroˡ d))

max-score : k ℕ.≤ m → k ℕ.≤ n → ∀ {t} → IsMax k t → t ≡ KM k - + v (G k) × G k ≢ + 0
max-score {k} k≤m k≤n {t} ((I* , J* , nz* , le) , mx) = tEq , gnz
  where
  nzB* : mB I* J* ≢ + 0
  nzB* = nz-B I* J* nz*

  gnz : G k ≢ + 0
  gnz z = nzB* (0∣⇒≡0 (subst (_∣ mB I* J*) z (DB.divides k I* J*)))

  sc* : ℤ
  sc* = wsum (λ b → x (J* b)) - + v (mnr I* J*)

  t≡ : t ≡ sc*
  t≡ = ZP.≤-antisym le (mx sc* (I* , J* , nz* , ZP.≤-refl))

  c1 : v (G k) ℕ.≤ v (mB I* J*)
  c1 = dvd-v nzB* (DB.divides k I* J*)

  h : ∀ (I : Fin k → Fin m) (J : Fin k → Fin n) → pw (v (mB I* J*)) ∣ mB I J
  h I J with mB I J ZP.≟ + 0
  ... | yes z = subst (pw (v (mB I* J*)) ∣_) (sym z) (zero-div _)
  ... | no nzb = ∣-trans (pw-div v≤) (vdiv _)
    where
    nza : mnr I J ≢ + 0
    nza = nz-A I J nzb
    ineq : wsum (λ b → x (J b)) - + v (mnr I J) ≤ t
    ineq = mx _ (I , J , nza , ZP.≤-refl)
    ineq′ : KM k - + v (mB I J) ≤ KM k - + v (mB I* J*)
    ineq′ = subst₂ _≤_ (score I J nza) (trans t≡ (score I* J* nz*)) ineq
    v≤ : v (mB I* J*) ℕ.≤ v (mB I J)
    v≤ = ZP.drop‿+≤+ (ZP.neg-cancel-≤ (cancelˡ-≤ (KM k) (- + v (mB I J)) (- + v (mB I* J*)) ineq′))

  c2 : v (mB I* J*) ℕ.≤ v (G k)
  c2 = vmax gnz (DB.greatest k≤m k≤n _ h)

  veq : v (mB I* J*) ≡ v (G k)
  veq = NP.≤-antisym c2 c1

  tEq : t ≡ KM k - + v (G k)
  tEq = trans t≡ (trans (score I* J* nz*) (cong (λ z → KM k - + z) veq))

-- Consecutive maxima are concave.
concave : ∀ {k a b c} → suc (suc k) ℕ.≤ m → suc (suc k) ℕ.≤ n →
  IsMax k a → IsMax (suc k) b → IsMax (suc (suc k)) c → a + c ≤ b + b
concave {k} {a} {b} {c} m2 n2 ma mb mc = subst₂ _≤_ (cong₂ _+_ (sym ea) (sym ec)) (cong₂ _+_ (sym eb) (sym eb)) final
  where
  m0 = NP.≤-trans (NP.n≤1+n _) (NP.≤-trans (NP.n≤1+n _) m2)
  n0 = NP.≤-trans (NP.n≤1+n _) (NP.≤-trans (NP.n≤1+n _) n2)
  m1 = NP.≤-trans (NP.n≤1+n _) m2
  n1 = NP.≤-trans (NP.n≤1+n _) n2
  ea = proj₁ (max-score m0 n0 ma)
  g0 = proj₂ (max-score m0 n0 ma)
  eb = proj₁ (max-score m1 n1 mb)
  g1 = proj₂ (max-score m1 n1 mb)
  ec = proj₁ (max-score m2 n2 mc)
  g2 = proj₂ (max-score m2 n2 mc)

  P0 = prefix (normal rB) k
  P1 = prefix (normal rB) (suc k)
  P2 = prefix (normal rB) (suc (suc k))

  g1g1 : G (suc k) ℤ.* G (suc k) ∣ G k ℤ.* G (suc (suc k))
  g1g1 = subst₂ _∣_ (ZP.pos-* P1 P1) (ZP.pos-* P0 P2) (∣ᵤ⇒∣ {+ (P1 ℕ.* P1)} {+ (P0 ℕ.* P2)} (prefix-concave (normal rB) k))

  nz02 : G k ℤ.* G (suc (suc k)) ≢ + 0
  nz02 z with ZP.i*j≡0⇒i≡0∨j≡0 (G k) {G (suc (suc k))} z
  ... | inj₁ p = g0 p
  ... | inj₂ p = g2 p

  vineq : v (G (suc k)) ℕ.+ v (G (suc k)) ℕ.≤ v (G k) ℕ.+ v (G (suc (suc k)))
  vineq = subst₂ ℕ._≤_ (v-mul g1 g1) (v-mul g0 g2) (dvd-v nz02 g1g1)

  final : (KM k - + v (G k)) + (KM (suc (suc k)) - + v (G (suc (suc k)))) ≤
          (KM (suc k) - + v (G (suc k))) + (KM (suc k) - + v (G (suc k)))
  final = subst₂ _≤_ (sym (lhs (KM k) M (+ v (G k)) (+ v (G (suc (suc k))))))
                     (sym (rhs (KM k) M (+ v (G (suc k)))))
          (ZP.+-monoʳ-≤ (M + M + (KM k + KM k)) (ZP.neg-mono-≤ (ℤ.+≤+ vineq)))
    where
    lhs : ∀ K M p r → (K - p) + ((M + (M + K)) - r) ≡ (M + M + (K + K)) - (p + r)
    lhs = solve-∀
    rhs : ∀ K M q → ((M + K) - q) + ((M + K) - q) ≡ (M + M + (K + K)) - (q + q)
    rhs = solve-∀
