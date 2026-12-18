{-# OPTIONS --safe --without-K #-}
-- On a stretch of constant grade the HN polygon is a line.
--
-- Data (abstract, so that the lemma is independent of the HN machinery):
--   graded chain pieces i < len with grades `grade i`, a flag Fc with grades `g j` (j < nq),
--   increments U x i (ρ(x∧C_{i+1}) − ρ(x∧C_i)), joint multiplicities mt i j with
--   `cell`:   mt i j = U(F_{j+1}) i − U(F_j) i,
--   `gm`:     mt i j = 0 or grade i = g j                      (grade matching),
--   `mono`:   x ⊑ y ⇒ U x i ≤ U y i,
--   W x = Σᵢ gradeᵢ · U x i   (the polygon) and Σᵢ U x i = R x − R a on a ⊑ x ⊑ b.
-- If g = γ on pieces p, …, p+k−1, then for Fc p ⊑ x ⊑ Fc (k+p)
--     W x − W (Fc p) = γ · (R x − R (Fc p)).
-- Proof: for grade i ≠ γ the increment U x i is squeezed between U(F_p) i and U(F_{k+p}) i = U(F_p) i
-- (cell + gm, induction on k); for grade i = γ the term is already γ · (…); then sum.
open import Data.Nat.Base as ℕ using (ℕ; zero; suc) renaming (_<_ to _<ₙ_; _≤_ to _≤ₙ_; _+_ to _+ₙ_)
open import Data.Nat.Properties as ℕP using ()
open import Data.Integer.Base using (ℤ; +_; _+_; _-_; _*_; 0ℤ) renaming (_≤_ to _≤ᶻ_)
open import Data.Integer.Properties using (≤-antisym; i-j≡0⇒i≡j; _≟_)
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Nullary using (yes; no)
open import Relation.Binary.PropositionalEquality as PE using (_≡_)
open import Finite.SumZ using (sumZ; sumZ-cong; sumZ-sub; sumZ-scale)

module HN.GradeSegment {ℓ ℓ′} {A : Set ℓ} (_⊑_ : A → A → Set ℓ′)
  (len nq : ℕ) (grade g : ℕ → ℤ) (Fc : ℕ → A) (U : A → ℕ → ℤ) (mt : ℕ → ℕ → ℕ)
  (cell : ∀ i j → + mt i j ≡ U (Fc (suc j)) i - U (Fc j) i)
  (gm : ∀ i j → i <ₙ len → j <ₙ nq → mt i j ≡ 0 ⊎ grade i ≡ g j)
  (mono : ∀ i {x y} → x ⊑ y → U x i ≤ᶻ U y i)
  (Wf : A → ℤ) (Wsum : ∀ x → Wf x ≡ sumZ len (λ i → grade i * U x i))
  (R : A → ℤ) (a b : A) (tot : ∀ x → a ⊑ x → x ⊑ b → sumZ len (U x) ≡ R x - R a)
  (p : ℕ) (γ : ℤ) where

stay : ∀ k → k +ₙ p ≤ₙ nq → (∀ m → m <ₙ k → g (m +ₙ p) ≡ γ) →
       ∀ i → i <ₙ len → (grade i ≡ γ → ⊥) → U (Fc (k +ₙ p)) i ≡ U (Fc p) i
stay zero _ _ i _ _ = PE.refl
stay (suc k) kp<nq hγ i i<n ne = PE.trans (i-j≡0⇒i≡j _ _ step) ih
  where
  ih : U (Fc (k +ₙ p)) i ≡ U (Fc p) i
  ih = stay k (ℕP.<⇒≤ kp<nq) (λ m m<k → hγ m (ℕP.m<n⇒m<1+n m<k)) i i<n ne
  step : U (Fc (suc k +ₙ p)) i - U (Fc (k +ₙ p)) i ≡ 0ℤ
  step with gm i (k +ₙ p) i<n kp<nq
  ... | inj₁ m0 = PE.trans (PE.sym (cell i (k +ₙ p))) (PE.cong +_ m0)
  ... | inj₂ eq = ⊥-elim (ne (PE.trans eq (hγ k (ℕP.n<1+n k))))

private
  d0 : ∀ {c d u v : ℤ} → u ≡ v → c * (u - v) ≡ d * (u - v)
  d0 {c} {d} {u} PE.refl = z c d u
    where z : ∀ c d u → c * (u - u) ≡ d * (u - u)
          z = solve-∀

  fact : ∀ g u v → g * u - g * v ≡ g * (u - v)
  fact = solve-∀

  fin : ∀ x y a → (x - a) - (y - a) ≡ x - y
  fin = solve-∀

segment : ∀ k → k +ₙ p ≤ₙ nq → (∀ m → m <ₙ k → g (m +ₙ p) ≡ γ) →
          a ⊑ Fc p → Fc p ⊑ b →
          ∀ x → Fc p ⊑ x → x ⊑ Fc (k +ₙ p) → a ⊑ x → x ⊑ b →
          Wf x - Wf (Fc p) ≡ γ * (R x - R (Fc p))
segment k kp≤ hγ a⊑Fp Fp⊑b x Fp⊑x x⊑Fk a⊑x x⊑b =
  PE.trans (PE.cong₂ _-_ (Wsum x) (Wsum (Fc p)))
    (PE.trans (PE.sym (sumZ-sub len _ _))
      (PE.trans (sumZ-cong len λ i i<n → PE.trans (fact (grade i) (U x i) (U (Fc p) i)) (term i i<n))
        (PE.trans (sumZ-scale len γ (λ i → U x i - U (Fc p) i))
          (PE.cong (λ t → γ * t) (PE.trans (sumZ-sub len (U x) (U (Fc p)))
            (PE.trans (PE.cong₂ _-_ (tot x a⊑x x⊑b) (tot (Fc p) a⊑Fp Fp⊑b)) (fin (R x) (R (Fc p)) (R a))))))))
  where
  term : ∀ i → i <ₙ len → grade i * (U x i - U (Fc p) i) ≡ γ * (U x i - U (Fc p) i)
  term i i<n with grade i ≟ γ
  ... | yes e = PE.cong (λ t → t * (U x i - U (Fc p) i)) e
  ... | no ne = d0 {grade i} {γ} (≤-antisym (PE.subst (U x i ≤ᶻ_) (stay k kp≤ hγ i i<n ne) (mono i x⊑Fk)) (mono i Fp⊑x))
