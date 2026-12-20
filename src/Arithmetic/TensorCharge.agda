{-# OPTIONS --safe --without-K #-}
open import Algebra.Bundles using (CommutativeSemiring)
module Arithmetic.TensorCharge {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R using (Carrier; _≈_; 0#; semiring; zeroˡ; zeroʳ; *-cong; +-cong; +-identityˡ; +-identityʳ; refl; trans)
  renaming (_+_ to _⊕_; _*_ to _⊗_)
open import Data.Nat.Base using (ℕ; _≤_; _+_; _⊔_)
open import Data.Nat.Properties using (≤-refl; ≤-trans; +-mono-≤; ⊔-lub; ≤-total; m≤m⊔n; m≤n⊔m; m≤m+n)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (_×_; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Nullary using (¬_; Dec; yes; no)
open import Matrix.Base semiring using (sum; sum-zero; sum-cong-≋)
open import Algebra.ResourceComposition using (Profile; work; _∙_)

private variable X Y : Set

Tensor : Set → Set c
Tensor X = X → Carrier

Zero : Tensor X → Set ℓ
Zero T = ∀ x → T x ≈ 0#

Price : Set → Set c
Price X = Tensor X → ℕ

Charge : Price X → Tensor X → ℕ → Set ℓ
Charge P T p = ¬ Zero T → P T ≤ p

bound : (P : Price X) (T : Tensor X) → Charge P T (P T)
bound P T _ = ≤-refl

-- The layout determines which maps enjoy the price inequality.
res : {P : Price X} {Q : Price Y} {T : Tensor X} {U : Tensor Y} {p : ℕ} →
      (Zero T → Zero U) → (¬ Zero U → Q U ≤ P T) → Charge P T p → Charge Q U p
res z mono h u = ≤-trans (mono u) (h (λ t → u (z t)))

pull : (f : Y → X) (T : Tensor X) → Zero T → Zero (λ y → T (f y))
pull f T z y = z (f y)

contract : ∀ {n} → Tensor (X × Fin n) → Tensor X
contract V x = sum (λ i → V (x , i))

contract-zero : ∀ {n} (V : Tensor (X × Fin n)) → Zero V → Zero (contract V)
contract-zero {n = n} V z x = trans (sum-cong-≋ {n} (λ i → z (x , i))) (sum-zero n)

product : Tensor X → Tensor Y → Tensor (X × Y)
product T U (x , y) = T x ⊗ U y

module _ {P : Price X} {Q : Price Y} {H : Price (X × Y)}
         {T : Tensor X} {U : Tensor Y} where
  mul : ∀ {p q} → (¬ Zero T → ¬ Zero U → H (product T U) ≤ P T + Q U) →
        Charge P T p → Charge Q U q → Charge H (product T U) (p + q)
  mul law h k nz = ≤-trans (law t u) (+-mono-≤ (h t) (k u))
    where
    t : ¬ Zero T
    t z = nz λ { (x , y) → trans (*-cong (z x) refl) (zeroˡ _) }
    u : ¬ Zero U
    u z = nz λ { (x , y) → trans (*-cong refl (z y)) (zeroʳ _) }

  pipeline : (a b : Profile) → (¬ Zero T → ¬ Zero U → H (product T U) ≤ P T + Q U) →
             Charge P T (work a) → Charge Q U (work b) → Charge H (product T U) (work (a ∙ b))
  pipeline a b = mul

module _ (P : Price X) (d : ℕ) (T U : Tensor X) where
  private
    V : Tensor X
    V x = T x ⊕ U x

  winner : Dec (Zero T) → Dec (Zero U) →
           (∀ W → (∀ x → V x ≈ W x) → P V ≤ P W) →
           (¬ Zero T → ¬ Zero U → ¬ Zero V → P V ≤ (P T ⊔ P U) + d) →
           ¬ Zero V → (¬ Zero T × (P V ≤ P T + d)) ⊎ (¬ Zero U × (P V ≤ P U + d))
  winner (yes z) _ respects law nz =
    inj₂ ((λ u → nz (λ x → trans (eq x) (u x))) , ≤-trans (respects U eq) (m≤m+n _ d))
    where
    eq : ∀ x → V x ≈ U x
    eq x = trans (+-cong (z x) refl) (+-identityˡ _)
  winner (no t) (yes z) respects law nz =
    inj₁ (t , ≤-trans (respects T (λ x → trans (+-cong refl (z x)) (+-identityʳ _))) (m≤m+n _ d))
  winner (no t) (no u) respects law nz with ≤-total (P T) (P U)
  ... | inj₁ tu = inj₂ (u , ≤-trans (law t u nz) (+-mono-≤ (⊔-lub tu ≤-refl) ≤-refl))
  ... | inj₂ ut = inj₁ (t , ≤-trans (law t u nz) (+-mono-≤ (⊔-lub ≤-refl ut) ≤-refl))

  add : ∀ {p q} → Dec (Zero T) → Dec (Zero U) →
        (∀ W → (∀ x → V x ≈ W x) → P V ≤ P W) →
        (¬ Zero T → ¬ Zero U → ¬ Zero V → P V ≤ (P T ⊔ P U) + d) →
        Charge P T p → Charge P U q → Charge P V ((p ⊔ q) + d)
  add {p} {q} t? u? respects law h k nz with winner t? u? respects law nz
  ... | inj₁ (t , b) = ≤-trans b (+-mono-≤ (≤-trans (h t) (m≤m⊔n p q)) ≤-refl)
  ... | inj₂ (u , b) = ≤-trans b (+-mono-≤ (≤-trans (k u) (m≤n⊔m p q)) ≤-refl)

charge-pull : {P : Price X} {Q : Price Y} {p : ℕ} (f : Y → X) (T : Tensor X) →
              let U = λ y → T (f y) in
              (¬ Zero U → Q U ≤ P T) → Charge P T p → Charge Q U p
charge-pull {P = P} {Q = Q} f T = res {P = P} {Q = Q} (pull f T)

charge-contract : ∀ {n} {P : Price (X × Fin n)} {Q : Price X} {p : ℕ}
                  (V : Tensor (X × Fin n)) →
                  (¬ Zero (contract V) → Q (contract V) ≤ P V) →
                  Charge P V p → Charge Q (contract V) p
charge-contract {P = P} {Q = Q} V = res {P = P} {Q = Q} (contract-zero V)

-- Pointwise multiplication pulls the external product back along the diagonal.
pointwise : (P : Price X) (H : Price (X × X)) (T U : Tensor X) {p q : ℕ} →
            let V = λ x → T x ⊗ U x in
            (¬ Zero T → ¬ Zero U → H (product T U) ≤ P T + P U) →
            (¬ Zero V → P V ≤ H (product T U)) →
            Charge P T p → Charge P U q → Charge P V (p + q)
pointwise P H T U prod diag h k =
  charge-pull {P = H} {Q = P} (λ x → x , x) (product T U) diag
    (mul {P = P} {Q = P} {H = H} {T = T} {U = U} prod h k)
