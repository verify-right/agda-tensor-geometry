{-# OPTIONS --safe --without-K #-}
-- Weights of π-adic order at most b, and the diagonal π^b·Δ.
--
-- In a commutative ring R with an element π, a weight w has order at most b (`OrderLe b w`)
-- when w = π^k · u with k ≤ b and u a unit.  Then c · w = π^b for c = π^{b−k} · u⁻¹
-- (`cofactor`).  Combined with `Tensor.WeightedDiagonal`: if the columns of A and B have left
-- inverses and every weight has order at most b, then T_w restricts to π^b · Δ
-- (`restricts-power-diagonal`).  This is the easy direction of the local subrank criterion
-- (Chen–Yuan, local subrank theorem: a common independent set whose weights have
-- v_p(w_e) ≤ b gives T_w ≥ p^b Δ); R = ℤ_(p), π = p in `Tensor.LocalSubrank`.
open import Algebra.Bundles using (CommutativeRing)
module Tensor.PowerWeightedDiagonal {c ℓ} (R : CommutativeRing c ℓ) (π : CommutativeRing.Carrier R) where

open CommutativeRing R hiding (zero)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_)
open import Data.Nat.Properties using (m≤n⇒∃[o]m+o≡n)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality as ≡ using (_≡_)
open import Level using (_⊔_)
open import Relation.Binary.Reasoning.Setoid setoid
open import Tensor.Restriction (CommutativeRing.commutativeSemiring R) using (Restricts)
open import Ring.IntegerSolver R using (solve; _:=_; _:+_; _:*_)
open import Tensor.Finite (CommutativeRing.commutativeSemiring R) using (Matrix; sum; I)
import Tensor.WeightedDiagonal R as WD

pow : ℕ → Carrier
pow zero = 1#
pow (suc n) = π * pow n

pow-+ : ∀ m n → pow (m ℕ.+ n) ≈ pow m * pow n
pow-+ zero n = sym (*-identityˡ (pow n))
pow-+ (suc m) n = trans (*-cong refl (pow-+ m n)) (sym (*-assoc π (pow m) (pow n)))

OrderLe : ℕ → Carrier → Set (c ⊔ ℓ)
OrderLe b w = Σ[ k ∈ ℕ ] Σ[ u ∈ Carrier ] Σ[ u′ ∈ Carrier ]
  (k ≤ b × u * u′ ≈ 1# × w ≈ pow k * u)

-- c · w = π^b.
cofactor : ∀ {b w} → OrderLe b w → Σ[ c ∈ Carrier ] c * w ≈ pow b
cofactor {b} {w} (k , u , u′ , k≤b , uu′ , refl-w) with m≤n⇒∃[o]m+o≡n k≤b
... | j , b≡k+j = pow j * u′ , calc b≡k+j
  where
  calc : k ℕ.+ j ≡ b → (pow j * u′) * w ≈ pow b
  calc ≡.refl = begin
      (pow j * u′) * w                  ≈⟨ *-cong refl refl-w ⟩
      (pow j * u′) * (pow k * u)        ≈⟨ solve 4 (λ a b c d → (a :* b) :* (c :* d) := (c :* a) :* (d :* b)) refl (pow j) u′ (pow k) u ⟩
      (pow k * pow j) * (u * u′)        ≈⟨ *-cong refl uu′ ⟩
      (pow k * pow j) * 1#              ≈⟨ *-identityʳ _ ⟩
      pow k * pow j                     ≈⟨ sym (pow-+ k j) ⟩
      pow (k ℕ.+ j)                     ∎

module _ {r s k : ℕ} (A : Matrix r k) (B : Matrix s k) (w : Fin k → Carrier)
  (LA : Matrix k r) (LB : Matrix k s)
  (LA·A : ∀ a e → sum (λ i → LA a i * A i e) ≈ I a e)
  (LB·B : ∀ c e → sum (λ j → LB c j * B j e) ≈ I c e)
  (b : ℕ) (ord : ∀ e → OrderLe b (w e)) where

  restricts-power-diagonal : Restricts (WD.Tw A B w) (WD.Δ₃ (pow b))
  restricts-power-diagonal = WD.weighted-restricts-diagonal A B w LA LB LA·A LB·B
    (pow b) (λ e → proj₁ (cofactor (ord e))) (λ e → proj₂ (cofactor (ord e)))
