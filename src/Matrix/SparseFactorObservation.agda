{-# OPTIONS --safe --without-K #-}
-- Sparse-plus-low-rank factorizations as a typed resource observation (`Algebra.ResourceObservation`).
--
-- Objects: m × n matrices up to entrywise equality. Grade (r , s) ∈ ℕ × ℕ with the componentwise order:
-- inner dimension r of the low-rank part and number s of positions of the sparse part. A witness of grade
-- (r , s) is a factorization `SF r′ s′ M` with r′ ≤ r and s′ ≤ s.
--   * ⊞ is `Closed₂` with grade (r + r′ , s + s′) (`add-Tot`); with the zero matrix as unit it is `Additive`.
--   * Hadamard product is `Closed₂` with grade (r · r′ , s + s′) (`hadamard-Tot`).
--   * Matrix product is `Closed₂` with grade (r′ + r , s · s′) (`mult-Tot`), on matrices of composable shapes.
-- Not claimed: a distributive law between ⊞ and the Hadamard product at the level of grades; the witness for
-- (A ⊞ B) ∘ C obtained by `compose` has sparse grade s_A + s_B + s_C.
open import Algebra.Bundles using (CommutativeRing)
module Matrix.SparseFactorObservation {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R
open import Level using (_⊔_)
open import Data.Nat.Base as ℕ using (ℕ; z≤n)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (Σ; _,_; _×_; proj₁; proj₂)
open import Data.List.Base using ([])
open import Data.List.Membership.Propositional using (_∉_)
open import Relation.Binary.Bundles using (Setoid)
open import Relation.Binary.PropositionalEquality as PE using (_≡_)
open import Matrix.Base semiring using (Matrix; _≋_; _·_; ≋-refl; ≋-sym; ≋-trans)
open import Freyd.Presentation semiring using (_⊞_; ⊞-assoc)
open import Matrix.SparseFactor R
open import Algebra.PoMonoid
open import Algebra.PoMonoidInstances using (_×-po_)
open import Algebra.ResourceObservation

MatrixSetoid : ℕ → ℕ → Setoid c ℓ
MatrixSetoid m n = record
  { Carrier = Matrix m n ; _≈_ = _≋_
  ; isEquivalence = record { refl = ≋-refl ; sym = ≋-sym ; trans = ≋-trans } }

SFGrade : PoMonoid _ _
SFGrade = ℕ-po ×-po ℕ-po

sf-cong : ∀ {m n r s} {M M′ : Matrix m n} → M ≋ M′ → SF r s M → SF r s M′
sf-cong e X = record { S = S X ; U = U X ; V = V X ; L = L X ; bud = bud X ; off = off X ; eq = ≋-trans (≋-sym e) (eq X) }

SFObs : (m n : ℕ) → Observation (MatrixSetoid m n) SFGrade _
SFObs m n = record
  { W = λ M g → Σ ℕ (λ r → Σ ℕ (λ s → (r ℕ.≤ proj₁ g × s ℕ.≤ proj₂ g) × SF r s M))
  ; W-cong = λ e (r , s , le , X) → r , s , le , sf-cong e X
  ; relax = λ le (r , s , le′ , X) → r , s , (ℕP.≤-trans (proj₁ le′) (proj₁ le) , ℕP.≤-trans (proj₂ le′) (proj₂ le)) , X }

sf-cert : ∀ {m n r s} {M : Matrix m n} → SF r s M → Observation.W (SFObs m n) M (r , s)
sf-cert X = _ , _ , (ℕP.≤-refl , ℕP.≤-refl) , X

zeroM : ∀ {m n} → Matrix m n
zeroM _ _ = 0#

-- The zero matrix has a factorization of grade (0 , 0).
SF-zero : ∀ {m n} → SF 0 0 {m} {n} zeroM
SF-zero = record
  { S = zeroM ; U = λ { _ () } ; V = λ { () _ } ; L = [] ; bud = z≤n
  ; off = λ _ _ _ → refl ; eq = λ i j → sym (+-identityˡ _) }

SF-Additive : ∀ m n → Additive (SFObs m n)
SF-Additive m n = record
  { op = _⊞_ ; e = zeroM
  ; op-cong = λ e f i j → +-cong (e i j) (f i j)
  ; op-assoc = ⊞-assoc
  ; op-idˡ = λ x i j → +-identityˡ _ ; op-idʳ = λ x i j → +-identityʳ _
  ; closed = record { compose = λ { (r , s , (a , b) , X) (r′ , s′ , (a′ , b′) , Y) →
      r ℕ.+ r′ , s ℕ.+ s′ , (ℕP.+-mono-≤ a a′ , ℕP.+-mono-≤ b b′) , add-Tot X Y } }
  ; unit = 0 , 0 , (z≤n , z≤n) , SF-zero
  ; +-assoc = λ a b c → PE.cong₂ _,_ (ℕP.+-assoc (proj₁ a) (proj₁ b) (proj₁ c)) (ℕP.+-assoc (proj₂ a) (proj₂ b) (proj₂ c)) }

-- Hadamard product: grade (r · r′ , s + s′).
SF-Hadamard : ∀ m n → Closed₂ (SFObs m n) _∘ₕ_ (λ g h → proj₁ g ℕ.* proj₁ h , proj₂ g ℕ.+ proj₂ h)
SF-Hadamard m n = record { compose = λ { (r , s , (a , b) , X) (r′ , s′ , (a′ , b′) , Y) →
  r ℕ.* r′ , s ℕ.+ s′ , (ℕP.*-mono-≤ a a′ , ℕP.+-mono-≤ b b′) , hadamard-Tot X Y } }

-- Matrix product on composable shapes: grade (r′ + r , s · s′).
SF-Mult : ∀ m k n → ∀ {g h} {M : Matrix m k} {M′ : Matrix k n} →
  Observation.W (SFObs m k) M g → Observation.W (SFObs k n) M′ h →
  Observation.W (SFObs m n) (M · M′) (proj₁ h ℕ.+ proj₁ g , proj₂ g ℕ.* proj₂ h)
SF-Mult m k n (r , s , (a , b) , X) (r′ , s′ , (a′ , b′) , Y) =
  r′ ℕ.+ r , s ℕ.* s′ , (ℕP.+-mono-≤ a′ a , ℕP.*-mono-≤ b b′) , mult-Tot X Y
