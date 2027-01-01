{-# OPTIONS --safe --without-K #-}
-- Type-refined determinantal divisors under group-aligned frames.
--
-- Setting. Rows are grouped by γr : Fin m → Fin c and columns by γc : Fin n → Fin c′. A row pattern
-- π : Fin k → Fin c prescribes the group of each selected row; a selection K has pattern π when
-- γr (K a) = π a for all a, and likewise for columns with ρ. `TDiv d B π ρ` says that d divides every
-- k-minor of B with row pattern π and column pattern ρ; the gcd of these minors is δ_{π,ρ}(B).
-- Reordering a selection permutes its pattern and changes only the sign of the minor, so δ_{π,ρ}
-- depends only on the numbers of selected rows and columns in each group: it is δ_{μ,ν} of the report.
-- A frame E is aligned if E i l ≠ 0 only when i and l lie in the same group (block diagonal).
-- Results:
--   `rows-transfer`: for aligned E, a divisor of the minors of A with row pattern π (columns J fixed)
--     divides the minors of E·A with row pattern π.
--     Proof: Cauchy–Binet over words τ, det (E·A)_{I,J} = Σ_τ (∏_a E(I a, τ a))·det A_{τ,J}
--     (`MinorRowOperation.expand-minor`). A nonzero product forces γr(τ a) = γr(I a) = π a, so τ has
--     pattern π; the other summands vanish. No counting of group sizes is needed.
--   `left`, `right`: TDiv d A π ρ implies TDiv d (L·A) π ρ and TDiv d (A·R) π ρ (columns by transposition).
--   `typed-invariant`: if L, L′ and R, R′ are aligned with L′·L = I and R·R′ = I, then
--     TDiv d A π ρ ⇔ TDiv d (L·A·R) π ρ for every d, so δ_{π,ρ}(L·A·R) = δ_{π,ρ}(A) up to sign.
-- Reference: F. R. Gantmacher, The Theory of Matrices, Vol. 1, Ch. I §2 (Binet–Cauchy formula).
module Arithmetic.TypedFrameMinors where

open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin)
open import Data.Integer.Base using (ℤ; +_; _*_; 0ℤ)
import Data.Integer.Properties as Z
open import Data.Integer.Divisibility.Signed using (_∣_; ∣n⇒∣m*n)
import Data.Integer.Divisibility.Signed as DS
open import Data.Vec.Base using (Vec; []; _∷_; lookup; tabulate)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Nullary using (yes; no)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; _≢_; refl; sym; trans; cong; subst)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring Z.+-*-commutativeRing) using (Matrix; _·_; _ᵀ; I; ·-assoc; ·-cong; ·-identityˡ; ·-identityʳ; sum-cong-≋)
open import Matrix.Determinant Z.+-*-commutativeRing using (Row; term; box; det; det-cong)
open import Matrix.Determinant.Transpose Z.+-*-commutativeRing using (det-transpose)
open import Integer.SmithPrefix using (box-div)
open import Arithmetic.LocalMinorGrades using (module Place)
open import Arithmetic.PrimeLogLedger using (ord)
import Arithmetic.FrameChangeBound as FCB
import Arithmetic.MinorRowOperation as MRO

private
  variable m n p c c′ : ℕ

  module P0 = Place 0

  -- Cauchy–Binet over words; the valuation parameters of `MinorRowOperation` are not used by it.
  expand : ∀ {m n p k} (E : Matrix p m) (A : Matrix m n) (R : Fin k → Fin p) (J : Fin k → Fin n) →
    det (λ a b → (E · A) (R a) (J b)) ≡
      box (λ τ → term (tabulate (λ a → E (R a))) τ * det (λ a b → A (lookup τ a) (J b)))
  expand = MRO.expand-minor P0.pw (ord 0) (λ {i} {j} → P0.mono {i} {j}) P0.divides
    (λ {n} {w} → P0.maximal {n} {w}) P0.unit (λ {w} {w′} → FCB.pw-mul 0 {w} {w′})

  -- A nonzero word product has nonzero factors.
  factors : ∀ {m d} (f : Fin d → Row m) (τ : Vec (Fin m) d) → term (tabulate f) τ ≢ + 0 →
    ∀ a → f a (lookup τ a) ≢ + 0
  factors f (l ∷ τ) ne Data.Fin.Base.zero z = ne (cong (_* term (tabulate (λ a → f (Data.Fin.Base.suc a))) τ) z)
  factors f (l ∷ τ) ne (Data.Fin.Base.suc a) = factors (λ a → f (Data.Fin.Base.suc a)) τ
    (λ z → ne (trans (cong (f Data.Fin.Base.zero l *_) z) (Z.*-zeroʳ (f Data.Fin.Base.zero l)))) a

-- Frames that do not mix groups.
Aligned : (Fin p → Fin c) → (Fin m → Fin c) → Matrix p m → Set
Aligned γ′ γ E = ∀ i l → E i l ≢ + 0 → γ′ i ≡ γ l

rows-transfer : ∀ {k} (γ′ : Fin p → Fin c) (γ : Fin m → Fin c) (E : Matrix p m) → Aligned γ′ γ E →
  (A : Matrix m n) (π : Fin k → Fin c) (J : Fin k → Fin n) (d : ℤ) →
  (∀ (K : Fin k → Fin m) → (∀ a → γ (K a) ≡ π a) → d ∣ det (λ a b → A (K a) (J b))) →
  ∀ (R : Fin k → Fin p) → (∀ a → γ′ (R a) ≡ π a) → d ∣ det (λ a b → (E · A) (R a) (J b))
rows-transfer γ′ γ E al A π J d h R pat = subst (d ∣_) (sym (expand E A R J))
  (box-div d (λ τ → term (tabulate (λ a → E (R a))) τ * det (λ a b → A (lookup τ a) (J b))) each)
  where
  each : ∀ τ → d ∣ term (tabulate (λ a → E (R a))) τ * det (λ a b → A (lookup τ a) (J b))
  each τ with term (tabulate (λ a → E (R a))) τ Z.≟ + 0
  ... | yes z = subst (d ∣_) (sym (trans (cong (_* det (λ a b → A (lookup τ a) (J b))) z) refl)) (DS.divides 0ℤ refl)
  ... | no ne = ∣n⇒∣m*n (term (tabulate (λ a → E (R a))) τ)
    (h (lookup τ) (λ a → trans (sym (al (R a) (lookup τ a) (factors (λ a → E (R a)) τ ne a))) (pat a)))

module _ (γr : Fin m → Fin c) (γc : Fin n → Fin c′) where
  -- d divides every minor with row pattern π and column pattern ρ.
  TDiv : ℤ → Matrix m n → ∀ {k} → (Fin k → Fin c) → (Fin k → Fin c′) → Set
  TDiv d B {k} π ρ = ∀ (K : Fin k → Fin m) (J : Fin k → Fin n) →
    (∀ a → γr (K a) ≡ π a) → (∀ b → γc (J b) ≡ ρ b) → d ∣ det (λ a b → B (K a) (J b))

  private
    resp : ∀ {d} {B C : Matrix m n} → (∀ i j → B i j ≡ C i j) → ∀ {k} {π : Fin k → Fin c} {ρ} → TDiv d B π ρ → TDiv d C π ρ
    resp {d} e t K J pk pj = subst (d ∣_) (det-cong (λ a b → e (K a) (J b))) (t K J pk pj)

  left : ∀ (L : Matrix m m) → Aligned γr γr L → ∀ {d A k} {π : Fin k → Fin c} {ρ} → TDiv d A π ρ → TDiv d (L · A) π ρ
  left L al {d} {A} {π = π} t K J pk pj = rows-transfer γr γr L al A π J d (λ K′ pk′ → t K′ J pk′ pj) K pk

  right : ∀ (R : Matrix n n) → (∀ l j → R l j ≢ + 0 → γc l ≡ γc j) →
    ∀ {d A k} {π : Fin k → Fin c} {ρ : Fin k → Fin c′} → TDiv d A π ρ → TDiv d (A · R) π ρ
  right R al {d} {A} {π = π} {ρ} t K J pk pj = subst (d ∣_) flip
    (rows-transfer γc γc (R ᵀ) (λ i l ne → sym (al l i ne)) (A ᵀ) ρ K d
      (λ J′ pj′ → subst (d ∣_) (sym (det-transpose (λ a b → A (K a) (J′ b)))) (t K J′ pk pj′)) J pj)
    where
    flip : det (λ a b → ((R ᵀ) · (A ᵀ)) (J a) (K b)) ≡ det (λ a b → (A · R) (K a) (J b))
    flip = trans (det-cong (λ a b → sum-cong-≋ (λ l → Z.*-comm (R l (J a)) (A (K b) l))))
      (det-transpose (λ a b → (A · R) (K a) (J b)))

  typed-invariant : ∀ (L L′ : Matrix m m) (R R′ : Matrix n n) →
    Aligned γr γr L → Aligned γr γr L′ → (∀ l j → R l j ≢ + 0 → γc l ≡ γc j) → (∀ l j → R′ l j ≢ + 0 → γc l ≡ γc j) →
    (∀ i j → (L′ · L) i j ≡ I i j) → (∀ i j → (R · R′) i j ≡ I i j) →
    ∀ {d A k} {π : Fin k → Fin c} {ρ : Fin k → Fin c′} →
    (TDiv d A π ρ → TDiv d ((L · A) · R) π ρ) × (TDiv d ((L · A) · R) π ρ → TDiv d A π ρ)
  typed-invariant L L′ R R′ aL aL′ aR aR′ iL iR {d} {A} {k} {π} {ρ} =
    (λ t → right R aR {d} {L · A} {k} {π} {ρ} (left L aL {d} {A} {k} {π} {ρ} t)) ,
    λ t → resp {d} {(L′ · ((L · A) · R)) · R′} {A} back {k} {π} {ρ}
      (right R′ aR′ {d} {L′ · ((L · A) · R)} {k} {π} {ρ} (left L′ aL′ {d} {(L · A) · R} {k} {π} {ρ} t))
    where
    step : ∀ i j → (L′ · ((L · A) · R)) i j ≡ (A · R) i j
    step i j = trans (sym (·-assoc L′ (L · A) R i j))
      (·-cong {B = R} {B′ = R} (λ i′ j′ → trans (sym (·-assoc L′ L A i′ j′))
        (trans (·-cong {B = A} {B′ = A} iL (λ _ _ → refl) i′ j′) (·-identityˡ A i′ j′))) (λ _ _ → refl) i j)
    back : ∀ i j → ((L′ · ((L · A) · R)) · R′) i j ≡ A i j
    back i j = trans (·-cong {B = R′} {B′ = R′} step (λ _ _ → refl) i j)
      (trans (·-assoc A R R′ i j) (trans (·-cong {A = A} {A′ = A} (λ _ _ → refl) iR i j) (·-identityʳ A i j)))
