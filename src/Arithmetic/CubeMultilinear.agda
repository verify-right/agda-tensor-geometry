{-# OPTIONS --safe --without-K #-}
-- Multilinear polynomials on the Boolean cube over ℚ (ML-1).
--
-- A polynomial is its coefficient table c : Cube n → ℚ on subsets S;
-- eval c x = Σ_S c(S)·x^S with x^S = Π_{i∈S} xᵢ (the zeta transform Z).
-- The Möbius table μ gives the inverse, so the multilinear representative
-- of a function on the cube is unique.  Squares reduce: xᵢ² = xᵢ.
-- Product kernels: a coordinate kernel k : Bool → Bool → ℚ induces
-- Kron k on Cube n; sums of products of kernels contract coordinatewise.
-- Reference: R. O'Donnell, Analysis of Boolean Functions (2014), §1.2.
module Arithmetic.CubeMultilinear where

open import Data.Nat.Base using (ℕ; zero; suc; _<_)
import Data.Nat.Base as ℕ
open import Data.Vec.Base using (Vec; []; _∷_; zipWith)
open import Data.Bool.Base using (Bool; true; false; _∨_)
open import Data.Rational.Base as Q using (ℚ; 0ℚ; 1ℚ; _+_; _*_; -_)
import Data.Rational.Properties as QP
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Arithmetic.CubeBasics using (Cube)
open import Arithmetic.CubeSums

------------------------------------------------------------------------
-- Product kernels

Kron : (Bool → Bool → ℚ) → ∀ {n} → Cube n → Cube n → ℚ
Kron k []      []      = 1ℚ
Kron k (a ∷ A) (b ∷ B) = k a b * Kron k A B

flipK : (Bool → Bool → ℚ) → Bool → Bool → ℚ
flipK k a b = k b a

Kron-T : ∀ k {n} (X S : Cube n) → Kron (flipK k) X S ≡ Kron k S X
Kron-T k []      []      = refl
Kron-T k (a ∷ A) (b ∷ B) = cong (k b a *_) (Kron-T k A B)

private
  step : ∀ p q a b → (p * a) * (q * b) ≡ (p * q) * (a * b)
  step = solve-∀
  split : ∀ p q K → (p * K) + (q * K) ≡ (p + q) * K
  split = solve-∀

-- Contraction over the first index: Σ_S Kron k S X · Kron k' S T.
kron-contract : ∀ (k k' c : Bool → Bool → ℚ) →
  (∀ x t → k false x * k' false t + k true x * k' true t ≡ c x t) →
  ∀ {n} (X T : Cube n) → sumV (λ S → Kron k S X * Kron k' S T) ≡ Kron c X T
kron-contract k k' c h []      []      = refl
kron-contract k k' c h {suc n} (x ∷ X) (t ∷ T) =
  trans (cong₂ _+_ (trans (sumV-cong {n} (λ S → step (k false x) (k' false t) (Kron k S X) (Kron k' S T)))
                          (sumV-scale n (k false x * k' false t) (λ S → Kron k S X * Kron k' S T)))
                   (trans (sumV-cong {n} (λ S → step (k true x) (k' true t) (Kron k S X) (Kron k' S T)))
                          (sumV-scale n (k true x * k' true t) (λ S → Kron k S X * Kron k' S T))))
  (trans (cong₂ _+_ (cong ((k false x * k' false t) *_) (kron-contract k k' c h X T))
                    (cong ((k true x * k' true t) *_) (kron-contract k k' c h X T)))
  (trans (split (k false x * k' false t) (k true x * k' true t) (Kron c X T))
         (cong (_* Kron c X T) (h x t))))

-- Contraction over the second index.
kron-contract₂ : ∀ (k k' c : Bool → Bool → ℚ) →
  (∀ s t → k s false * k' t false + k s true * k' t true ≡ c s t) →
  ∀ {n} (S T : Cube n) → sumV (λ X → Kron k S X * Kron k' T X) ≡ Kron c S T
kron-contract₂ k k' c h S T =
  trans (sumV-cong (λ X → cong₂ _*_ (sym (Kron-T k X S)) (sym (Kron-T k' X T))))
        (kron-contract (flipK k) (flipK k') c h S T)

-- The identity kernel gives δ.
δb : Bool → Bool → ℚ
δb false false = 1ℚ
δb false true  = 0ℚ
δb true  false = 0ℚ
δb true  true  = 1ℚ

Kron-δ : ∀ {n} (X T : Cube n) → Kron δb X T ≡ δ X T
Kron-δ []             []             = refl
Kron-δ (false ∷ X) (false ∷ T) = trans (cong (1ℚ *_) (Kron-δ X T)) (QP.*-identityˡ (δ X T))
Kron-δ (false ∷ X) (true ∷ T)  = trans (cong (0ℚ *_) (Kron-δ X T)) (QP.*-zeroˡ (δ X T))
Kron-δ (true ∷ X)  (false ∷ T) = trans (cong (0ℚ *_) (Kron-δ X T)) (QP.*-zeroˡ (δ X T))
Kron-δ (true ∷ X)  (true ∷ T)  = trans (cong (1ℚ *_) (Kron-δ X T)) (QP.*-identityˡ (δ X T))

-- Associativity of the matrix–vector product with the first index summed.
assoc : ∀ {n} (a : Cube n → ℚ) (B : Cube n → Cube n → ℚ) (g : Cube n → ℚ) →
  sumV (λ S → a S * sumV (λ T → B S T * g T))
  ≡ sumV (λ T → sumV (λ S → a S * B S T) * g T)
assoc {n} a B g =
  trans (sumV-cong {n} (λ S → sym (sumV-scale n (a S) (λ T → B S T * g T))))
  (trans (sumV-swap n n (λ S T → a S * (B S T * g T)))
  (sumV-cong {n} (λ T →
    trans (sumV-cong {n} (λ S → sym (QP.*-assoc (a S) (B S T) (g T))))
          (sumV-scale-r n (g T) (λ S → a S * B S T)))))
  where
  sumV-scale-r : ∀ m (k : ℚ) (f : Cube m → ℚ) → sumV (λ x → f x * k) ≡ sumV f * k
  sumV-scale-r m k f = trans (sumV-cong {m} (λ x → QP.*-comm (f x) k))
                        (trans (sumV-scale m k f) (QP.*-comm k (sumV f)))

------------------------------------------------------------------------
-- Monomials, zeta and Möbius transforms

-- Coordinate of x^S: xᵢ if i ∈ S, else 1.
ζk : Bool → Bool → ℚ
ζk false _     = 1ℚ
ζk true  false = 0ℚ
ζk true  true  = 1ℚ

-- Möbius kernel: [x ⊆ s]·(−1)^{|s|−|x|}.
μk : Bool → Bool → ℚ
μk false false = 1ℚ
μk false true  = 0ℚ
μk true  false = - 1ℚ
μk true  true  = 1ℚ

-- x^S as a function of S and the point x ∈ {0,1}ⁿ.
mono : ∀ {n} → Cube n → Cube n → ℚ
mono = Kron ζk

-- Evaluation of the multilinear polynomial with coefficients c.
eval : ∀ {n} → (Cube n → ℚ) → Cube n → ℚ
eval c x = sumV (λ S → mono S x * c S)

-- Möbius transform of a function on the cube.
mobius : ∀ {n} → (Cube n → ℚ) → Cube n → ℚ
mobius g S = sumV (λ T → Kron μk S T * g T)

-- Σ_s ζ(s,x)·μ(s,t) = [x = t]
ζμ : ∀ x t → ζk false x * μk false t + ζk true x * μk true t ≡ δb x t
ζμ false false = refl
ζμ false true  = refl
ζμ true  false = refl
ζμ true  true  = refl

-- Σ_x μ(s,x)·ζ(t,x) = [s = t]
μζ : ∀ s t → μk s false * ζk t false + μk s true * ζk t true ≡ δb s t
μζ false false = refl
μζ false true  = refl
μζ true  false = refl
μζ true  true  = refl

-- The evaluation of the Möbius transform returns the function.
eval-mobius : ∀ {n} (g : Cube n → ℚ) (x : Cube n) → eval (mobius g) x ≡ g x
eval-mobius {n} g x =
  trans (assoc (λ S → Kron ζk S x) (Kron μk) g)
  (trans (sumV-cong {n} (λ T → cong (_* g T)
            (trans (kron-contract ζk μk δb ζμ x T) (Kron-δ x T))))
         (δ-apply g x))

-- The Möbius transform of an evaluation returns the coefficients.
mobius-eval : ∀ {n} (c : Cube n → ℚ) (S : Cube n) → mobius (eval c) S ≡ c S
mobius-eval {n} c S =
  trans (assoc (λ T → Kron μk S T) (λ T U → mono U T) c)
  (trans (sumV-cong {n} (λ U → cong (_* c U)
            (trans (kron-contract₂ μk ζk δb μζ S U) (Kron-δ S U))))
         (δ-apply c S))

-- Uniqueness of the multilinear representative.
eval-inj : ∀ {n} (c c′ : Cube n → ℚ) → (∀ x → eval c x ≡ eval c′ x) → ∀ S → c S ≡ c′ S
eval-inj {n} c c′ h S =
  trans (sym (mobius-eval c S))
  (trans (sumV-cong {n} (λ T → cong (Kron μk S T *_) (h T))) (mobius-eval c′ S))

------------------------------------------------------------------------
-- Idempotence of coordinates and monomial products

ζ-idem : ∀ s x → ζk s x * ζk s x ≡ ζk s x
ζ-idem false x     = refl
ζ-idem true  false = refl
ζ-idem true  true  = refl

ζ-∨ : ∀ s t x → ζk s x * ζk t x ≡ ζk (s ∨ t) x
ζ-∨ false false x     = refl
ζ-∨ false true  x     = QP.*-identityˡ _
ζ-∨ true  false x     = QP.*-identityʳ _
ζ-∨ true  true  x     = ζ-idem true x

-- xᵢ² = xᵢ: a monomial is idempotent.
mono-idem : ∀ {n} (S x : Cube n) → mono S x * mono S x ≡ mono S x
mono-idem []       []       = refl
mono-idem (s ∷ S) (x ∷ X) =
  trans (lemma (ζk s x) (Kron ζk S X)) (cong₂ _*_ (ζ-idem s x) (mono-idem S X))
  where lemma : ∀ p a → (p * a) * (p * a) ≡ (p * p) * (a * a)
        lemma = solve-∀

-- Product of monomials is the monomial of the union.
mono-mul : ∀ {n} (S T x : Cube n) → mono S x * mono T x ≡ mono (zipWith _∨_ S T) x
mono-mul []       []       []       = refl
mono-mul (s ∷ S) (t ∷ T) (x ∷ X) =
  trans (lemma (ζk s x) (ζk t x) (mono S X) (mono T X))
        (cong₂ _*_ (ζ-∨ s t x) (mono-mul S T X))
  where lemma : ∀ p q a b → (p * a) * (q * b) ≡ (p * q) * (a * b)
        lemma = solve-∀

------------------------------------------------------------------------
-- Degree

-- `weight` is ∣_∣ of the standard library: the number of entries `true`.
open import Data.Fin.Subset public using () renaming (∣_∣ to weight)

-- c has degree at most d.
Deg≤ : ∀ {n} → ℕ → (Cube n → ℚ) → Set
Deg≤ d c = ∀ S → d < weight S → c S ≡ 0ℚ
