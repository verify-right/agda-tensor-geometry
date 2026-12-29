{-# OPTIONS --safe --without-K #-}
-- Maximal and gcd of k×k minors under products of integer matrices.
--
-- For an integer matrix A write
--   D_k(A) = `minors-gcd A k`  (gcd of the absolute values of all k×k minors),
--   U_k(A) = `minors-max A k`  (their maximum).
-- For A of size m×n and B of size n×l, every k×k minor of AB is a Cauchy–Binet sum over the c(n,k)
-- increasing k-subsets K of the columns of A:  minor_{I,J}(AB) = Σ_K minor_{I,K}(A)·minor_{K,J}(B). Hence
--   D_k(A)·D_k(B) ∣ D_k(AB)                             (`minors-gcd-product`),
--   U_k(AB) ≤ c(n,k)·U_k(A)·U_k(B)                      (`minors-max-product`),
-- with c(n,k) = `count n k`, the number of increasing words of length k over Fin n.
-- The divisibility is also `Arithmetic.SmithProduct.prefix-mul`, stated there for Smith prefixes.
-- The bound is the archimedean companion: every summand is bounded by U_k(A)·U_k(B), and there are c(n,k) of them.
-- Reference: F. R. Gantmacher, The Theory of Matrices, Vol. 1, Chelsea, 1959, Ch. I §2 (Binet–Cauchy formula).
module Arithmetic.MinorProductBound where

open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _*_; _≤_; z≤n; s≤s; _⊔_)
import Data.Nat.Properties as NP
import Data.Nat.Divisibility as ND
open import Data.Fin.Base using (Fin; zero; suc; funToFin; finToFun)
open import Data.Fin.Properties using (finToFun-funToFin)
open import Data.Integer.Base as ℤ using (ℤ; +_; ∣_∣)
import Data.Integer.Properties as Z
open import Data.Integer.Divisibility.Signed using (∣ᵤ⇒∣; ∣⇒∣ᵤ; ∣n⇒∣m*n; *-monoʳ-∣; *-monoˡ-∣)
import Data.Integer.Divisibility.Signed as ZD
open import Data.Vec.Base using (Vec; []; _∷_; lookup; tabulate)
open import Data.Vec.Properties using (lookup∘tabulate)
open import Relation.Nullary.Decidable using (does)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; sym; trans; subst)
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Properties.CommutativeMonoid.Sum (CommutativeRing.+-commutativeMonoid Z.+-*-commutativeRing) using (sum)
open import Matrix.Base (CommutativeRing.semiring Z.+-*-commutativeRing) using (Matrix; _·_)
open import Matrix.Determinant Z.+-*-commutativeRing using (det; det-cong; box; box-cong)
open import Matrix.Determinant.Sign Z.+-*-commutativeRing using (increasing?)
open import Matrix.CauchyBinet Z.+-*-commutativeRing using (increasing-weight)
import Matrix.Compound Z.+-*-commutativeRing as C
open import Integer.Smith using (∣-sum)
open import Integer.SmithPrefix using (box-div)
open import Arithmetic.SmithProduct using (bridge)
open import Integer.SmithDivisors using () renaming (minor to sminor)
open import Arithmetic.TorsionDeterminantalDivisor using (family-gcd; minor; choice; minors-gcd; minors-gcd-divides; minors-gcd-greatest)

private
  variable m n l k d : ℕ

------------------------------------------------------------------------
-- Maximum of a finite family and of the k×k minors

family-max : ∀ {k} → (Fin k → ℕ) → ℕ
family-max {zero} f = 0
family-max {suc k} f = f zero ⊔ family-max (λ i → f (suc i))

family-max-≥ : ∀ {k} (f : Fin k → ℕ) i → f i ≤ family-max f
family-max-≥ f zero = NP.m≤m⊔n _ _
family-max-≥ f (suc i) = NP.≤-trans (family-max-≥ (λ i → f (suc i)) i) (NP.m≤n⊔m _ _)

family-max-least : ∀ {k} (f : Fin k → ℕ) {u} → (∀ i → f i ≤ u) → family-max f ≤ u
family-max-least {zero} f h = z≤n
family-max-least {suc k} f h = NP.⊔-lub (h zero) (family-max-least (λ i → f (suc i)) (λ i → h (suc i)))

minors-max : Matrix m n → ℕ → ℕ
minors-max {m} {n} A k = family-max {m ℕ.^ k} λ i → family-max {n ℕ.^ k} λ j →
  ∣ det (minor A (choice m k i) (choice n k j)) ∣

minors-max-≥ : (A : Matrix m n) (k : ℕ) (i : Fin k → Fin m) (j : Fin k → Fin n) →
  ∣ det (minor A i j) ∣ ≤ minors-max A k
minors-max-≥ {m} {n} A k i j = subst (_≤ minors-max A k) (cong ∣_∣ same)
  (NP.≤-trans (family-max-≥ (entry (funToFin i)) (funToFin j)) (family-max-≥ row (funToFin i)))
  where
  entry : Fin (m ℕ.^ k) → Fin (n ℕ.^ k) → ℕ
  entry i j = ∣ det (minor A (choice m k i) (choice n k j)) ∣
  row : Fin (m ℕ.^ k) → ℕ
  row i = family-max (entry i)
  same : det (minor A (choice m k (funToFin i)) (choice n k (funToFin j))) ≡ det (minor A i j)
  same = det-cong (λ a b → cong₂ A (finToFun-funToFin i a) (finToFun-funToFin j b))

minors-max-least : (A : Matrix m n) (k : ℕ) {u : ℕ} →
  (∀ (i : Fin k → Fin m) (j : Fin k → Fin n) → ∣ det (minor A i j) ∣ ≤ u) → minors-max A k ≤ u
minors-max-least {m} {n} A k h = family-max-least {m ℕ.^ k} _ λ i →
  family-max-least {n ℕ.^ k} _ λ j → h (choice m k i) (choice n k j)

------------------------------------------------------------------------
-- Sums of natural numbers over letters and words, and the triangle inequality

sumN : ∀ {n} → (Fin n → ℕ) → ℕ
sumN {zero} f = 0
sumN {suc n} f = f zero + sumN (λ i → f (suc i))

boxN : ∀ {m d} → (Vec (Fin m) d → ℕ) → ℕ
boxN {d = zero} F = F []
boxN {d = suc d} F = sumN (λ a → boxN (λ v → F (a ∷ v)))

sumN-mono : ∀ {n} {f g : Fin n → ℕ} → (∀ i → f i ≤ g i) → sumN f ≤ sumN g
sumN-mono {zero} h = z≤n
sumN-mono {suc n} h = NP.+-mono-≤ (h zero) (sumN-mono (λ i → h (suc i)))

boxN-mono : ∀ {m d} {F G : Vec (Fin m) d → ℕ} → (∀ v → F v ≤ G v) → boxN F ≤ boxN G
boxN-mono {d = zero} h = h []
boxN-mono {d = suc d} h = sumN-mono (λ a → boxN-mono (λ v → h (a ∷ v)))

sumN-scale : ∀ {n} (f : Fin n → ℕ) c → sumN (λ i → f i * c) ≡ sumN f * c
sumN-scale {zero} f c = refl
sumN-scale {suc n} f c = trans (cong (λ x → f zero * c + x) (sumN-scale (λ i → f (suc i)) c)) (sym (NP.*-distribʳ-+ c (f zero) _))

sumN-cong : ∀ {n} {f g : Fin n → ℕ} → (∀ i → f i ≡ g i) → sumN f ≡ sumN g
sumN-cong {zero} h = refl
sumN-cong {suc n} h = cong₂ _+_ (h zero) (sumN-cong (λ i → h (suc i)))

boxN-cong : ∀ {m d} {F G : Vec (Fin m) d → ℕ} → (∀ v → F v ≡ G v) → boxN F ≡ boxN G
boxN-cong {d = zero} h = h []
boxN-cong {d = suc d} h = sumN-cong (λ a → boxN-cong (λ v → h (a ∷ v)))

boxN-scale : ∀ {m d} (F : Vec (Fin m) d → ℕ) c → boxN (λ v → F v * c) ≡ boxN F * c
boxN-scale {d = zero} F c = refl
boxN-scale {m = m} {d = suc d} F c = trans
  (sumN-cong {f = λ a → boxN (λ v → F (a ∷ v) * c)} {g = λ a → boxN (λ v → F (a ∷ v)) * c} (λ a → boxN-scale (λ v → F (a ∷ v)) c))
  (sumN-scale (λ a → boxN (λ v → F (a ∷ v))) c)

sum-abs : ∀ {n} (f : Fin n → ℤ) → ∣ sum f ∣ ≤ sumN (λ i → ∣ f i ∣)
sum-abs {zero} f = z≤n
sum-abs {suc n} f = NP.≤-trans (Z.∣i+j∣≤∣i∣+∣j∣ (f zero) (sum (λ i → f (suc i)))) (NP.+-mono-≤ NP.≤-refl (sum-abs (λ i → f (suc i))))

box-abs : ∀ {m d} (G : Vec (Fin m) d → ℤ) → ∣ box G ∣ ≤ boxN (λ v → ∣ G v ∣)
box-abs {d = zero} G = NP.≤-refl
box-abs {d = suc d} G = NP.≤-trans (sum-abs (λ a → box (λ v → G (a ∷ v))))
  (sumN-mono {f = λ a → ∣ box (λ v → G (a ∷ v)) ∣} (λ a → box-abs (λ v → G (a ∷ v))))

------------------------------------------------------------------------
-- The number of increasing words

wt : ∀ {n d} → Vec (Fin n) d → ℕ
wt S = if does (increasing? 0 S) then 1 else 0

count : ℕ → ℕ → ℕ
count n d = boxN {m = n} {d = d} wt

abs-weight : ∀ b (x : ℤ) → ∣ (if b then + 1 else + 0) ℤ.* x ∣ ≡ (if b then 1 else 0) * ∣ x ∣
abs-weight true x = trans (cong ∣_∣ (Z.*-identityˡ x)) (sym (NP.*-identityˡ ∣ x ∣))
abs-weight false x = cong ∣_∣ (Z.*-zeroˡ x)

-- A sum over increasing words, bounded termwise.
Σinc-bound : ∀ {n d} (F : Vec (Fin n) d → ℤ) {u} → (∀ S → ∣ F S ∣ ≤ u) →
  ∣ box (λ S → increasing-weight S ℤ.* F S) ∣ ≤ count n d * u
Σinc-bound {n} {d} F {u} h = NP.≤-trans (box-abs (λ S → increasing-weight S ℤ.* F S))
  (NP.≤-trans (boxN-mono {F = λ S → ∣ increasing-weight S ℤ.* F S ∣} {G = λ S → wt S * u} each)
    (NP.≤-reflexive (boxN-scale {n} {d} wt u)))
  where
  each : ∀ S → ∣ increasing-weight S ℤ.* F S ∣ ≤ wt S * u
  each S = subst (_≤ wt S * u) (sym (abs-weight (does (increasing? 0 S)) (F S)))
    (NP.*-monoʳ-≤ (wt S) (h S))

------------------------------------------------------------------------
-- Products

-- Cauchy–Binet for the minors selected by index functions.
cauchy-binet-minor : (A : Matrix m n) (B : Matrix n l) (i : Fin k → Fin m) (j : Fin k → Fin l) →
  det (minor (A · B) i j) ≡ box (λ K → increasing-weight K ℤ.* (det (minor A i (lookup K)) ℤ.* det (minor B (lookup K) j)))
cauchy-binet-minor {k = k} A B i j = trans (sym (trans (bridge (A · B) I J)
  (det-cong (λ u v → cong₂ (A · B) (lookup∘tabulate i u) (lookup∘tabulate j v)))))
  (trans (C.minor-product A B I J) (box-cong (λ K → cong (increasing-weight K ℤ.*_)
    (cong₂ ℤ._*_ (conv A I K i (lookup K) (lookup∘tabulate i) (λ _ → refl))
                 (conv B K J (lookup K) j (λ _ → refl) (lookup∘tabulate j))))))
  where
  I = tabulate i
  J = tabulate j
  conv : ∀ {p q} (X : Matrix p q) (I′ : Vec (Fin p) k) (J′ : Vec (Fin q) k) (i′ : Fin k → Fin p) (j′ : Fin k → Fin q) →
    (∀ u → lookup I′ u ≡ i′ u) → (∀ v → lookup J′ v ≡ j′ v) → C.minor X I′ J′ ≡ det (minor X i′ j′)
  conv X I′ J′ i′ j′ ei ej = trans (bridge X I′ J′) (det-cong (λ u v → cong₂ X (ei u) (ej v)))


private
  pres : ∀ {a b x y} → + a ZD.∣ x → + b ZD.∣ y → + (a * b) ZD.∣ x ℤ.* y
  pres {a} {b} {x} {y} h₁ h₂ = subst (ZD._∣ x ℤ.* y) (sym (Z.pos-* a b))
    (ZD.∣-trans (*-monoˡ-∣ (+ b) h₁) (*-monoʳ-∣ x h₂))

  gcd-term : (A : Matrix m n) (B : Matrix n l) (k : ℕ) (i : Fin k → Fin m) (j : Fin k → Fin l) (K : Vec (Fin n) k) →
    + (minors-gcd A k * minors-gcd B k) ZD.∣
      increasing-weight K ℤ.* (det (minor A i (lookup K)) ℤ.* det (minor B (lookup K) j))
  gcd-term A B k i j K = ∣n⇒∣m*n (increasing-weight K)
    (pres {a = minors-gcd A k} {b = minors-gcd B k} {x = det (minor A i (lookup K))} {y = det (minor B (lookup K) j)}
      (∣ᵤ⇒∣ {+ (minors-gcd A k)} {det (minor A i (lookup K))} (minors-gcd-divides A k i (lookup K)))
      (∣ᵤ⇒∣ {+ (minors-gcd B k)} {det (minor B (lookup K) j)} (minors-gcd-divides B k (lookup K) j)))

-- D_k(A)·D_k(B) divides D_k(AB).
minors-gcd-product : (A : Matrix m n) (B : Matrix n l) (k : ℕ) →
  minors-gcd A k * minors-gcd B k ND.∣ minors-gcd (A · B) k
minors-gcd-product A B k = minors-gcd-greatest (A · B) k λ i j →
  ∣⇒∣ᵤ (subst (+ (minors-gcd A k * minors-gcd B k) ZD.∣_) (sym (cauchy-binet-minor A B i j))
    (box-div (+ (minors-gcd A k * minors-gcd B k))
      (λ K → increasing-weight K ℤ.* (det (minor A i (lookup K)) ℤ.* det (minor B (lookup K) j))) (gcd-term A B k i j)))

-- U_k(AB) ≤ c(n,k)·U_k(A)·U_k(B).
minors-max-product : (A : Matrix m n) (B : Matrix n l) (k : ℕ) →
  minors-max (A · B) k ≤ count n k * (minors-max A k * minors-max B k)
minors-max-product A B k = minors-max-least (A · B) k λ i j →
  subst (_≤ _) (cong ∣_∣ (sym (cauchy-binet-minor A B i j)))
    (Σinc-bound (λ K → det (minor A i (lookup K)) ℤ.* det (minor B (lookup K) j)) λ K →
      subst (_≤ _) (sym (Z.abs-* (det (minor A i (lookup K))) (det (minor B (lookup K) j))))
        (NP.*-mono-≤ (minors-max-≥ A k i (lookup K)) (minors-max-≥ B k (lookup K) j)))
