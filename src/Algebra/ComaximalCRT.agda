{-# OPTIONS --safe --without-K #-}
-- The classical Chinese remainder theorem as an instance of `Algebra.LinearCRT`:
-- pairwise comaximal ideals A₀,…,A_n of a commutative ring (1 = aᵢⱼ + bᵢⱼ, aᵢⱼ ∈ Aᵢ, bᵢⱼ ∈ Aⱼ, given)
-- satisfy `DualDist`, so pairwise compatible residues glue (`crt`).
-- Construction: P = Πᵢ aᵢ (aᵢ ∈ A_{i+1}, 1 = aᵢ + bᵢ, bᵢ ∈ A₀) lies in every A_{i+1}, and P + c = 1 with
-- c ∈ A₀ (c = b + a·c′ inductively); then x = x·P + x·c.
open import Algebra.Bundles using (CommutativeRing)
module Algebra.ComaximalCRT {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R hiding (zero) renaming (Carrier to A)
open import Algebra.DeletionComplex +-abelianGroup using (Subgroup; member; resp)
import Algebra.LinearCRT +-abelianGroup as L
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin) renaming (zero to fz; suc to fs)
open import Data.Fin.Properties using (suc-injective)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Unit.Polymorphic using (tt)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬_)
import Relation.Binary.PropositionalEquality as P
open import Level using (Level; _⊔_)
import Polynomial.IntegerSolver R as S
open S using (_:=_; _:+_; _:*_)

record Ideal p : Set (c ⊔ ℓ ⊔ Level.suc p) where
  field
    sub : Subgroup p
    mul : ∀ r {x} → member sub x → member sub (r * x)
open Ideal

module _ {p : Level} where
  Comax : ∀ {n} → (Fin n → Ideal p) → Set (c ⊔ ℓ ⊔ p)
  Comax As = ∀ i j → ¬ i P.≡ j → Σ[ a ∈ A ] Σ[ b ∈ A ] (member (sub (As i)) a × member (sub (As j)) b × 1# ≈ a + b)

  private
    drop1 : ∀ {n} → (Fin (suc (suc n)) → Ideal p) → Fin (suc n) → Ideal p
    drop1 As fz = As fz
    drop1 As (fs i) = As (fs (fs i))

    drop1-comax : ∀ {n} (As : Fin (suc (suc n)) → Ideal p) → Comax As → Comax (drop1 As)
    drop1-comax As cm fz fz ne = ⊥-elim (ne P.refl)
    drop1-comax As cm fz (fs j) ne = cm fz (fs (fs j)) (λ ())
    drop1-comax As cm (fs i) fz ne = cm (fs (fs i)) fz (λ ())
    drop1-comax As cm (fs i) (fs j) ne = cm (fs (fs i)) (fs (fs j)) (λ e → ne (P.cong fs (suc-injective (suc-injective e))))

    -- P = Π aᵢ with P ∈ every A_{i+1} and P + c = 1, c ∈ A₀.
    product : ∀ {n} (As : Fin (suc n) → Ideal p) → Comax As →
      Σ[ q ∈ A ] Σ[ k ∈ A ] ((∀ i → member (sub (As (fs i))) q) × member (sub (As fz)) k × q + k ≈ 1#)
    product {zero} As cm = 1# , 0# , (λ ()) , Subgroup.ε-closed (sub (As fz)) , +-identityʳ 1#
    product {suc n} As cm = step (cm (fs fz) fz (λ ())) (product {n} (drop1 As) (drop1-comax As cm))
      where
      step : Σ[ a ∈ A ] Σ[ b ∈ A ] (member (sub (As (fs fz))) a × member (sub (As fz)) b × 1# ≈ a + b) →
             Σ[ q ∈ A ] Σ[ k ∈ A ] ((∀ i → member (sub (drop1 As (fs i))) q) × member (sub (As fz)) k × q + k ≈ 1#) →
             Σ[ q ∈ A ] Σ[ k ∈ A ] ((∀ i → member (sub (As (fs i))) q) × member (sub (As fz)) k × q + k ≈ 1#)
      step (a , b , a∈ , b∈ , one) (q′ , k′ , q′∈ , k′∈ , sum) =
        a * q′ , b + a * k′ , q∈ , Subgroup.∙-closed (sub (As fz)) b∈ (mul (As fz) a k′∈) ,
        trans (S.solve 4 (λ a q b k → a :* q :+ (b :+ a :* k) := a :* (q :+ k) :+ b) refl a q′ b k′)
          (trans (+-cong (trans (*-cong refl sum) (*-identityʳ a)) refl) (sym one))
        where
        q∈ : ∀ i → member (sub (As (fs i))) (a * q′)
        q∈ fz = resp (sub (As (fs fz))) (*-comm q′ a) (mul (As (fs fz)) q′ a∈)
        q∈ (fs i) = mul (As (fs (fs i))) a (q′∈ i)

  dual-dist : ∀ {n} (As : Fin (suc n) → Ideal p) → Comax As → L.DualDist n (λ i → sub (As i))
  dual-dist {zero} As cm = tt
  dual-dist {suc n} As cm = decomp , dual-dist (λ i → As (fs i)) (λ i j ne → cm (fs i) (fs j) (λ e → ne (suc-injective e)))
    where
    decomp : ∀ x → _ → Σ[ d ∈ A ] Σ[ b ∈ A ] ((∀ i → member (sub (As (fs i))) d) × member (sub (As fz)) b × x ≈ d + b)
    decomp x _ with product As cm
    ... | q , k , q∈ , k∈ , sum =
      x * q , x * k , (λ i → mul (As (fs i)) x (q∈ i)) , mul (As fz) x k∈ ,
      trans (sym (*-identityʳ x)) (trans (*-cong refl (sym sum)) (distribˡ x q k))

  crt : ∀ {n} (As : Fin (suc n) → Ideal p) → Comax As → (v : Fin (suc n) → A) →
    L.Compat (λ i → sub (As i)) v → Σ[ w ∈ A ] (∀ i → member (sub (As i)) (w + - v i))
  crt As cm v compat = L.glue (λ i → sub (As i)) (dual-dist As cm) v compat
