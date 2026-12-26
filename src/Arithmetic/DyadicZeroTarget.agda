{-# OPTIONS --safe --without-K #-}
-- A tensor approximated by 0 is 0 (the `zero-target` step of Lemma 5.2).
--
-- Suppose X has entries m/2^a with |m| ≤ 2^β (`Bounded a β X`) and `Approx h s c n X Y` holds for a tensor Y with
-- every entry 0, for a rate c > a + β + 1 and a level n ≥ 1.  Then X = 0.
--
-- Proof.  Restrictions and direct copies of 0 are 0 (`Dy0`), so the approximating restriction Pₙ vanishes and
--     w = (Xᵢ)ⁿ = Gₙ + Lₙ ,   Gₙ = 2^(cn)·z (z ∈ ℤ) ,   2^(cn)·|Lₙ| ≤ 1
-- at the index (i, …, i) of the n-th power (`power-pivot`).  If Xᵢ ≠ 0 then w = m/2^(an) with |m| ≥ 1 and
-- |m| ≤ 2^(nβ), so 1 ≤ A|w| ≤ AB with A = 2^(an), B = 2^(nβ).  Since c > a + β + 1 and n ≥ 1 we have 2A ≤ C and
-- 2B ≤ C for C = 2^(cn).  Then z = 0 gives w = Lₙ and 2 ≤ 2A|w| ≤ C|Lₙ| ≤ 1; and z ≠ 0 gives C ≤ |Gₙ| ≤ B + |Lₙ|,
-- hence C ≤ 2|Lₙ| and C² ≤ 2C|Lₙ| ≤ 2, against C ≥ 2.  Both cases are impossible (`core`).
-- Source: the vanishing-target case in Lemma 5.2 of "Arithmetic tensor geometry" (OpenAI, Dec. 2026,
-- https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf).
module Arithmetic.DyadicZeroTarget where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; _<_; _^_; z≤n; s≤s) renaming (_+_ to _+ₙ_; _*_ to _×ₙ_)
import Data.Nat.Properties as NP
open import Data.Nat.Solver using (module +-*-Solver)
open +-*-Solver using (_:+_; _:*_; _:=_; con)
open +-*-Solver using () renaming (solve to nsolve)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.List.Base using (map)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Integer.Base as ℤ using (ℤ; +_)
import Data.Integer.Properties as ZP
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; 1ℚ)
import Data.Rational.Properties as QP
open import Relation.Nullary.Decidable.Core using (yes; no)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality as ≡ using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst; subst₂)
open import Arithmetic.IntegerRational using (ι)
open import Arithmetic.HeightBoundedRestrictionEntry
open import Arithmetic.HeightBoundedRestriction
open import Arithmetic.DyadicRestriction using (copies; Div2; Small; Approx)
open import Arithmetic.DyadicRestrictionSmallCopies using (ι-mono; mulMono; 0≤P; P-pos; cancelPos)
open import Arithmetic.DyadicRestrictionOtimes3 using (Bounded; Mag; Mag-Dy; Dy-power; Dy-copies)
open import Arithmetic.DyadicPivotPower using (pw; pw-inv; pivotIx; power-pivot; abs-ι)
open import Tensor.Finite CS
open import Tensor.Legwise using (unpair; power-step; module Ops)
open Ops CS using (kron; power)
open import Tensor.Restriction CS using (Restricts; witness; maps)
open import Tensor.Zero CS using (Z; act-zero)

------------------------------------------------------------------------
-- Zero entries

-- 2^k is cancellable.
mul0 : ∀ {k q} → P k ℚ.* q ≡ 0ℚ → q ≡ 0ℚ
mul0 {k} {q} Pq0 = QP.≤-antisym
  (cancelPos (P-pos k) (QP.≤-trans (QP.≤-reflexive Pq0) (QP.≤-reflexive (sym (QP.*-zeroʳ (P k))))))
  (cancelPos (P-pos k) (QP.≤-trans (QP.≤-reflexive (QP.*-zeroʳ (P k))) (QP.≤-reflexive (sym Pq0))))

ι0 : ∀ m → ℤ.∣ m ∣ ≡ 0 → ι m ≡ 0ℚ
ι0 m eq = cong ι (ZP.∣i∣≡0⇒i≡0 {m} eq)

-- A dyadic number with numerator bound 0 is 0.
Dy0 : ∀ {k q} → Dy k 0 q → q ≡ 0ℚ
Dy0 {k} (m , h , e) = mul0 {k} (trans (sym e) (ι0 m (NP.n≤0⇒n≡0 h)))

-- A nonzero dyadic number m/2^k has 2^k·|q| ≥ 1.
one≤abs : ∀ {k b q} → q ≢ 0ℚ → Dy k b q → 1ℚ ℚ.≤ P k ℚ.* ℚ.∣ q ∣
one≤abs {k} {q = q} q≠0 (m , h , e) = go ℤ.∣ m ∣ refl
  where
  lhs : P k ℚ.* ℚ.∣ q ∣ ≡ ι (+ ℤ.∣ m ∣)
  lhs = trans (cong (ℚ._* ℚ.∣ q ∣) (sym (QP.0≤p⇒∣p∣≡p (0≤P k))))
        (trans (sym (QP.∣p*q∣≡∣p∣*∣q∣ (P k) q)) (trans (cong ℚ.∣_∣ (sym e)) (abs-ι m)))
  go : ∀ u → ℤ.∣ m ∣ ≡ u → 1ℚ ℚ.≤ P k ℚ.* ℚ.∣ q ∣
  go zero    eq = ⊥-elim (q≠0 (mul0 {k} (trans (sym e) (ι0 m eq))))
  go (suc u) eq = subst (1ℚ ℚ.≤_) (sym (trans lhs (cong (λ t → ι (+ t)) eq))) (ι-mono {1} {suc u} (s≤s z≤n))

power-zero : ∀ {ds} {Y : Tensor ds} → (∀ i → Y i ≡ 0ℚ) → ∀ n i → power Y (suc n) i ≡ 0ℚ
power-zero {ds} {Y} y n i = trans (cong (ℚ._* power Y n (proj₂ u)) (y (proj₁ u))) (QP.*-zeroˡ (power Y n (proj₂ u)))
  where u = unpair (power-step ds n) i

------------------------------------------------------------------------
-- Powers of two in ℚ

one≤P : ∀ k → 1ℚ ℚ.≤ P k
one≤P k = subst (1ℚ ℚ.≤_) (ι-P k) (ι-mono {1} {2 ^ k} (NP.m^n>0 2 k))

P-mono : ∀ {k m} → k ≤ m → P k ℚ.≤ P m
P-mono {k} {m} le = subst₂ ℚ._≤_ (ι-P k) (ι-P m) (ι-mono {2 ^ k} {2 ^ m} (NP.^-monoʳ-≤ 2 le))

-- 2·2^k ≤ 2^m as soon as k < m.
P-double : ∀ {k m} → suc k ≤ m → P k ℚ.+ P k ℚ.≤ P m
P-double {k} {m} lt = QP.≤-trans (QP.≤-reflexive eq) (P-mono lt)
  where
  P1 : P 1 ≡ 1ℚ ℚ.+ 1ℚ
  P1 = sym (ι-P 1)
  eq : P k ℚ.+ P k ≡ P (suc k)
  eq = trans (cong₂ ℚ._+_ (sym (QP.*-identityˡ (P k))) (sym (QP.*-identityˡ (P k))))
       (trans (sym (QP.*-distribʳ-+ (P k) 1ℚ 1ℚ)) (trans (cong (ℚ._* P k) (sym P1)) (sym (P-+ 1 k))))

mulMonoʳ : ∀ {r p q} → 0ℚ ℚ.≤ r → p ℚ.≤ q → p ℚ.* r ℚ.≤ q ℚ.* r
mulMonoʳ {r} 0≤r le = QP.*-monoʳ-≤-nonNeg r {{ℚ.nonNegative 0≤r}} le

-- no rational is both ≥ 2 and ≤ 1
¬2≤1 : ¬ (1ℚ ℚ.+ 1ℚ ℚ.≤ 1ℚ)
¬2≤1 (ℚ.*≤* (ℤ.+≤+ (s≤s ())))

¬4≤2 : ¬ ((1ℚ ℚ.+ 1ℚ) ℚ.* (1ℚ ℚ.+ 1ℚ) ℚ.≤ 1ℚ ℚ.+ 1ℚ)
¬4≤2 (ℚ.*≤* (ℤ.+≤+ (s≤s (s≤s ()))))

------------------------------------------------------------------------
-- The rational inequalities

-- w = G + L with G ∈ C·ℤ, C·|L| ≤ 1, 1 ≤ A·|w|, |w| ≤ B, 2A ≤ C, 2B ≤ C is impossible.
core : ∀ {A B C w G L : ℚ} {z : ℤ} → 1ℚ ℚ.≤ A → A ℚ.+ A ℚ.≤ C → B ℚ.+ B ℚ.≤ C → 0ℚ ℚ.≤ C →
  1ℚ ℚ.≤ A ℚ.* ℚ.∣ w ∣ → ℚ.∣ w ∣ ℚ.≤ B → w ≡ G ℚ.+ L → G ≡ C ℚ.* ι z → C ℚ.* ℚ.∣ L ∣ ℚ.≤ 1ℚ → ⊥
core {A} {B} {C} {w} {G} {L} {z} 1≤A AA≤C BB≤C 0≤C 1≤Aw w≤B eqw eqG CL≤1 = go ℤ.∣ z ∣ refl
  where
  2≤C : 1ℚ ℚ.+ 1ℚ ℚ.≤ C
  2≤C = QP.≤-trans (QP.+-mono-≤ 1≤A 1≤A) AA≤C
  go : ∀ u → ℤ.∣ z ∣ ≡ u → ⊥
  go zero ez = ¬2≤1 (QP.≤-trans (QP.+-mono-≤ 1≤Aw′ 1≤Aw′) (QP.≤-trans (QP.≤-reflexive (sym (QP.*-distribʳ-+ ℚ.∣ L ∣ A A)))
                      (QP.≤-trans (mulMonoʳ (QP.0≤∣p∣ L) AA≤C) CL≤1)))
    where
    z0 : z ≡ + 0
    z0 = ZP.∣i∣≡0⇒i≡0 ez
    G0 : G ≡ 0ℚ
    G0 = trans eqG (trans (cong (λ t → C ℚ.* ι t) z0) (QP.*-zeroʳ C))
    wL : w ≡ L
    wL = trans eqw (trans (cong (ℚ._+ L) G0) (QP.+-identityˡ L))
    1≤Aw′ : 1ℚ ℚ.≤ A ℚ.* ℚ.∣ L ∣
    1≤Aw′ = subst (λ t → 1ℚ ℚ.≤ A ℚ.* ℚ.∣ t ∣) wL 1≤Aw
  go (suc u) ez = ¬4≤2 (QP.≤-trans (mulMono {1ℚ ℚ.+ 1ℚ} 0≤2 2≤C) (QP.≤-trans (mulMonoʳ 0≤C 2≤C)
                    (QP.≤-trans (mulMono {C} 0≤C C≤2l) (QP.≤-trans (QP.≤-reflexive (QP.*-distribˡ-+ C l l))
                       (QP.+-mono-≤ CL≤1 CL≤1)))))
    where
    l : ℚ
    l = ℚ.∣ L ∣
    0≤2 : 0ℚ ℚ.≤ 1ℚ ℚ.+ 1ℚ
    0≤2 = ℚ.*≤* (ℤ.+≤+ z≤n)
    1≤z : 1ℚ ℚ.≤ ℚ.∣ ι z ∣
    1≤z = subst (1ℚ ℚ.≤_) (sym (trans (abs-ι z) (cong (λ t → ι (+ t)) ez))) (ι-mono {1} {suc u} (s≤s z≤n))
    absG : ℚ.∣ G ∣ ≡ C ℚ.* ℚ.∣ ι z ∣
    absG = trans (cong ℚ.∣_∣ eqG) (trans (QP.∣p*q∣≡∣p∣*∣q∣ C (ι z)) (cong (ℚ._* ℚ.∣ ι z ∣) (QP.0≤p⇒∣p∣≡p 0≤C)))
    C≤g : C ℚ.≤ ℚ.∣ G ∣
    C≤g = QP.≤-trans (QP.≤-reflexive (sym (QP.*-identityʳ C))) (QP.≤-trans (mulMono 0≤C 1≤z) (QP.≤-reflexive (sym absG)))
    G≡ : G ≡ w ℚ.+ ℚ.- L
    G≡ = trans (sym (QP.+-identityʳ G)) (trans (cong (G ℚ.+_) (sym (QP.+-inverseʳ L)))
           (trans (sym (QP.+-assoc G L (ℚ.- L))) (cong (ℚ._+ ℚ.- L) (sym eqw))))
    g≤ : ℚ.∣ G ∣ ℚ.≤ ℚ.∣ w ∣ ℚ.+ l
    g≤ = QP.≤-trans (QP.≤-reflexive (cong ℚ.∣_∣ G≡)) (QP.≤-trans (QP.∣p+q∣≤∣p∣+∣q∣ w (ℚ.- L)) (QP.≤-reflexive (cong (ℚ.∣ w ∣ ℚ.+_) (QP.∣-p∣≡∣p∣ L))))
    C≤Bl : C ℚ.≤ B ℚ.+ l
    C≤Bl = QP.≤-trans C≤g (QP.≤-trans g≤ (QP.+-monoˡ-≤ l w≤B))
    B≤l : B ℚ.≤ l
    B≤l = QP.≤-trans (QP.≤-reflexive (sym eB)) (QP.≤-trans (QP.+-monoˡ-≤ (ℚ.- B) (QP.≤-trans BB≤C C≤Bl)) (QP.≤-reflexive el))
      where
      eB : (B ℚ.+ B) ℚ.+ ℚ.- B ≡ B
      eB = trans (QP.+-assoc B B (ℚ.- B)) (trans (cong (B ℚ.+_) (QP.+-inverseʳ B)) (QP.+-identityʳ B))
      el : (B ℚ.+ l) ℚ.+ ℚ.- B ≡ l
      el = trans (cong (ℚ._+ ℚ.- B) (QP.+-comm B l)) (trans (QP.+-assoc l B (ℚ.- B)) (trans (cong (l ℚ.+_) (QP.+-inverseʳ B)) (QP.+-identityʳ l)))
    C≤2l : C ℚ.≤ l ℚ.+ l
    C≤2l = QP.≤-trans C≤Bl (QP.+-monoˡ-≤ l B≤l)

------------------------------------------------------------------------
-- Arithmetic of the exponents

fit : ∀ x y N → 1 ≤ N → suc x ≤ (x +ₙ y) +ₙ (N +ₙ N)
fit x y N 1≤N = subst (suc x ≤_) (sym (NP.+-assoc x y (N +ₙ N)))
  (NP.≤-trans (NP.≤-reflexive (NP.+-comm 1 x)) (NP.+-monoʳ-≤ x pos))
  where pos : 1 ≤ y +ₙ (N +ₙ N)
        pos = NP.≤-trans 1≤N (NP.≤-trans (NP.m≤m+n N N) (NP.m≤n+m (N +ₙ N) y))

-- N·a + 1 ≤ c·N and N·β + 1 ≤ c·N when a + β + 1 < c and N ≥ 1.
rate : ∀ a β c N → a +ₙ β +ₙ 1 < c → 1 ≤ N → suc (N ×ₙ a) ≤ c ×ₙ N × suc (N ×ₙ β) ≤ c ×ₙ N
rate a β c N lt 1≤N = NP.≤-trans (fit (N ×ₙ a) (N ×ₙ β) N 1≤N) le , NP.≤-trans (subst (suc (N ×ₙ β) ≤_) (cong (_+ₙ (N +ₙ N)) (NP.+-comm (N ×ₙ β) (N ×ₙ a))) (fit (N ×ₙ β) (N ×ₙ a) N 1≤N)) le
  where
  le : (N ×ₙ a +ₙ N ×ₙ β) +ₙ (N +ₙ N) ≤ c ×ₙ N
  le = NP.≤-trans (NP.≤-reflexive (nsolve 3 (λ a β N → (N :* a :+ N :* β) :+ (N :+ N) := (con 1 :+ ((a :+ β) :+ con 1)) :* N) refl a β N))
         (NP.*-monoˡ-≤ N lt)

------------------------------------------------------------------------
-- The theorem

-- Each factor Pₙ, Gₙ, Lₙ at the diagonal index.
zero-target′ : ∀ {ds} {a β h s c n′} {X Y : Tensor ds} → (∀ i → Y i ≡ 0ℚ) → Bounded a β X → a +ₙ β +ₙ 1 < c →
  Approx h s c (suc n′) X Y → ∀ i → X i ≡ 0ℚ
zero-target′ {ds} {a} {β} {h} {s} {c} {n′} {X} {Y} y bX lt ap i with X i QP.≟ 0ℚ
... | yes e = e
... | no x≠0 = ⊥-elim (core {A} {B} {C} {w} {G} {L} {zG} (one≤P _) (P-double (proj₁ (rate a β c N lt (s≤s z≤n))))
                      (P-double (proj₂ (rate a β c N lt (s≤s z≤n)))) (0≤P _) 1≤Aw (Mag-Dy NP.≤-refl dw) eqw eqG low′)
  where
  open Approx ap
  N : ℕ
  N = suc n′
  piv : Index (map (_^ N) ds)
  piv = pivotIx ds i N
  A B C w G L : ℚ
  A = P (N ×ₙ a)
  B = P (N ×ₙ β)
  C = P (c ×ₙ N)
  w = pw (X i) N
  G = Gₙ piv
  L = Lₙ piv
  copies0 : ∀ j → copies m (power Y N) j ≡ 0ℚ
  copies0 j = Dy0 (Dy-mono (NP.≤-reflexive (NP.*-zeroʳ m)) (Dy-copies m {T = power Y N}
    (λ k → subst (Dy 0 0) (sym (power-zero y n′ k)) (Dy-0 0)) j))
  P0 : ∀ j → Pₙ j ≡ 0ℚ
  P0 j = trans (sym (witness (proj₁ restr) j))
           (trans (act-cong {As = maps (proj₁ restr)} ≋ᵐ-refl copies0 j) (act-zero (maps (proj₁ restr)) j))
  dw : Dy (N ×ₙ a) (2 ^ (N ×ₙ β)) w
  dw = subst (Dy (N ×ₙ a) (2 ^ (N ×ₙ β))) (power-pivot X i N) (Dy-power {a = a} {β = β} X N bX piv)
  eqw : w ≡ G ℚ.+ L
  eqw = trans (sym (power-pivot X i N)) (trans (split piv) (trans (cong (ℚ._+ (G ℚ.+ L)) (P0 piv)) (QP.+-identityˡ _)))
  zG : ℤ
  zG = proj₁ (high piv)
  eqG : G ≡ C ℚ.* ι zG
  eqG = proj₂ (high piv)
  low′ : C ℚ.* ℚ.∣ L ∣ ℚ.≤ 1ℚ
  low′ = low piv
  nz : ℚ.NonZero (X i)
  nz = ℚ.≢-nonZero x≠0
  inv₁ : ℚ
  inv₁ = ℚ.1/_ (X i) {{nz}}
  si : X i ℚ.* inv₁ ≡ 1ℚ
  si = QP.*-inverseʳ (X i) {{nz}}
  w≢0 : w ≢ 0ℚ
  w≢0 w0 = QP.<⇒≢ (ℚ.*<* (ℤ.+<+ (s≤s z≤n))) (trans (sym (QP.*-zeroˡ (pw inv₁ N)))
             (trans (cong (ℚ._* pw inv₁ N) (sym w0)) (pw-inv {X i} {inv₁} si N)))
  1≤Aw : 1ℚ ℚ.≤ A ℚ.* ℚ.∣ w ∣
  1≤Aw = one≤abs w≢0 dw

zero-target : ∀ {ds} {a β h s c n} {X Y : Tensor ds} → (∀ i → Y i ≡ 0ℚ) → Bounded a β X → a +ₙ β +ₙ 1 < c → 1 ≤ n →
  Approx h s c n X Y → ∀ i → X i ≡ 0ℚ
zero-target {n = suc n′} y bX lt (s≤s _) ap = zero-target′ y bX lt ap
