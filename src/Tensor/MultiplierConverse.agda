{-# OPTIONS --safe --without-K #-}
-- Every certified bound has a multiplier certificate.
--
-- `Tensor.MultiplierCertificate.certificate` turns a multiplier certificate into a derivation of
-- `Tensor.RootBoundCertificate.Certificate`.  Here the converse (`flatten`): a derivation built from
-- `given`, `unit`, `mul`, `weaken` and `root` is flattened to one list of multipliers.
--   mul     scale the multipliers of both sides to the common exponent (n+1)(m+1) and concatenate,
--           using (a ⊠ b) ⊗^N ≲ a ⊗^N ⊠ b ⊗^N and a ⊗^(pq) ≃ (a ⊗^ p) ⊗^ q;
--   root    multiply the exponent: a ⊗^((k+1)(n+1)) ≲ (a ⊗^(k+1)) ⊗^(n+1);
--   weaken  powers are monotone.
-- So certificates and multiplier certificates prove the same bounds: the Farkas form of the calculus.
-- Assumptions beyond `Tensor.MultiplierCertificate`: ⊠ is symmetric monoidal up to restriction
-- (`Tensor.SymmetricRestriction`) and · is commutative and associative on V (`CommutativeValues`).
-- Source: as `Tensor.MultiplierCertificate`.
open import Tensor.RestrictionSpectrum using (RestrictionAlgebra; OrderedMonoid)
open import Tensor.SymmetricRestriction using (SymmetricMonoidal; CommutativeValues)
open import Data.Nat.Base using (ℕ; zero; suc)

module Tensor.MultiplierConverse (A : RestrictionAlgebra) (M : OrderedMonoid)
  (open RestrictionAlgebra A) (open OrderedMonoid M)
  (root-reflect : ∀ n {x y} → x ^ᵥ suc n ≤ᵥ y ^ᵥ suc n → x ≤ᵥ y)
  (S : SymmetricMonoidal A) (CV : CommutativeValues M) where

open import Data.Nat.Base using (_+_; _*_)
import Data.Nat.Properties as NP
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All as All
open import Data.Product.Base using (_×_; _,_; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Tensor.RootBoundCertificate A M root-reflect using (Bound; Certificate; given; unit; mul; weaken; root)
open import Tensor.MultiplierCertificate A M root-reflect using (Weighted; tensorOf; valueOf; MultiplierCertificate; multipliers)
open import Tensor.SymmetricRestriction using (module Laws)
open Laws A S
open SymmetricMonoidal S
open CommutativeValues CV

-- Laws of the powers in V.
≤-≡ˡ : ∀ {x y z} → x ≡ y → y ≤ᵥ z → x ≤ᵥ z
≤-≡ˡ refl h = h

≤-≡ʳ : ∀ {x y z} → x ≤ᵥ y → y ≡ z → x ≤ᵥ z
≤-≡ʳ h refl = h

^ᵥ-add : ∀ x i j → x ^ᵥ (i + j) ≡ x ^ᵥ i · x ^ᵥ j
^ᵥ-add x zero j = sym (identityˡ _)
^ᵥ-add x (suc i) j = trans (cong (x ·_) (^ᵥ-add x i j)) (sym (·-assoc _ _ _))

^ᵥ-dist : ∀ x y n → (x · y) ^ᵥ n ≡ x ^ᵥ n · y ^ᵥ n
^ᵥ-dist x y zero = sym (identityˡ _)
^ᵥ-dist x y (suc n) = trans (cong ((x · y) ·_) (^ᵥ-dist x y n)) (inter x y (x ^ᵥ n) (y ^ᵥ n))
  where
  inter : ∀ a b c d → (a · b) · (c · d) ≡ (a · c) · (b · d)
  inter a b c d = trans (·-assoc a b _) (trans (cong (a ·_) (trans (sym (·-assoc b c d)) (trans (cong (_· d) (·-comm b c)) (·-assoc c b d))))
    (sym (·-assoc a c _)))

^ᵥ-mul : ∀ x p q → x ^ᵥ (p * q) ≡ (x ^ᵥ p) ^ᵥ q
^ᵥ-mul x p zero = cong (x ^ᵥ_) (NP.*-zeroʳ p)
^ᵥ-mul x p (suc q) = trans (cong (x ^ᵥ_) (NP.*-suc p q)) (trans (^ᵥ-add x p (p * q)) (cong (x ^ᵥ p ·_) (^ᵥ-mul x p q)))

-- Scaling the multipliers.
scale : ℕ → Weighted → Weighted
scale j [] = []
scale j ((k , b) ∷ ws) = (k * j , b) ∷ scale j ws

module _ (U : Bound → Set) where
  scale-all : ∀ j {ws : Weighted} → All (λ w → U (proj₂ w)) ws → All (λ w → U (proj₂ w)) (scale j ws)
  scale-all j [] = []
  scale-all j (u ∷ us) = u ∷ scale-all j us

  ++-all : ∀ {ws vs : Weighted} → All (λ w → U (proj₂ w)) ws → All (λ w → U (proj₂ w)) vs → All (λ w → U (proj₂ w)) (ws ++ vs)
  ++-all [] vs = vs
  ++-all (u ∷ us) vs = u ∷ ++-all us vs

one-power : ∀ n → (⟨ 1 ⟩ ⊗^ n) ≲ ⟨ 1 ⟩
one-power zero = ≲-refl
one-power (suc n) = ≲-trans (⊠-mono ≲-refl (one-power n)) (⊠-unitʳ _)

tensor-scale : ∀ ws j → (tensorOf ws ⊗^ j) ≲ tensorOf (scale j ws)
tensor-scale [] j = one-power j
tensor-scale ((k , a , x) ∷ ws) j =
  ≲-trans (⊗^-⊠ _ _ j) (⊠-mono (⊗^-mul⁻ a k j) (tensor-scale ws j))

value-scale : ∀ ws j → valueOf (scale j ws) ≡ valueOf ws ^ᵥ j
value-scale [] j = sym (𝟏-power j)
value-scale ((k , a , x) ∷ ws) j =
  trans (cong₂ _·_ (^ᵥ-mul x k j) (value-scale ws j)) (sym (^ᵥ-dist (x ^ᵥ k) (valueOf ws) j))

tensor-append : ∀ ws vs → (tensorOf ws ⊠ tensorOf vs) ≲ tensorOf (ws ++ vs)
tensor-append [] vs = ⊠-unitˡ _
tensor-append ((k , b) ∷ ws) vs = ≲-trans (⊠-assoc _ _ _) (⊠-mono ≲-refl (tensor-append ws vs))

value-append : ∀ ws vs → valueOf (ws ++ vs) ≡ valueOf ws · valueOf vs
value-append [] vs = sym (identityˡ _)
value-append ((k , a , x) ∷ ws) vs = trans (cong ((x ^ᵥ k) ·_) (value-append ws vs)) (sym (·-assoc _ _ _))

module _ (U : Bound → Set) where
  private
    MC = MultiplierCertificate U

  pr : ℕ → ℕ → ℕ
  pr n m = m + n * suc m

  mulMC : ∀ {a b x y} → MC a x → MC b y → MC (a ⊠ b) (x · y)
  mulMC {a} {b} {x} {y} (multipliers n ws us r bd) (multipliers m vs vs′ r′ bd′) =
    multipliers (pr n m) (scale (suc m) ws ++ scale (suc n) vs) (++-all U (scale-all U (suc m) us) (scale-all U (suc n) vs′)) restr bound
    where
    A′ : (a ⊗^ suc (pr n m)) ≲ tensorOf (scale (suc m) ws)
    A′ = ≲-trans (⊗^-mul a (suc n) (suc m)) (≲-trans (⊗^-mono (suc m) r) (tensor-scale ws (suc m)))
    TA = tensorOf (scale (suc m) ws)
    TB = tensorOf (scale (suc n) vs)
    B₀ : (b ⊗^ (suc m * suc n)) ≲ TB
    B₀ = ≲-trans (⊗^-mul b (suc m) (suc n)) (≲-trans (⊗^-mono (suc n) r′) (tensor-scale vs (suc n)))
    B′ : (b ⊗^ suc (pr n m)) ≲ TB
    B′ = subst (λ N → (b ⊗^ N) ≲ TB) (NP.*-comm (suc m) (suc n)) B₀
    restr : ((a ⊠ b) ⊗^ suc (pr n m)) ≲ tensorOf (scale (suc m) ws ++ scale (suc n) vs)
    restr = ≲-trans (⊗^-⊠ a b (suc (pr n m))) (≲-trans (⊠-mono A′ B′) (tensor-append (scale (suc m) ws) (scale (suc n) vs)))
    VA : valueOf (scale (suc m) ws) ≤ᵥ x ^ᵥ suc (pr n m)
    VA = ≤-≡ˡ (value-scale ws (suc m)) (≤-≡ʳ (^ᵥ-mono (suc m) bd) (sym (^ᵥ-mul x (suc n) (suc m))))
    VB₀ : valueOf (scale (suc n) vs) ≤ᵥ y ^ᵥ (suc m * suc n)
    VB₀ = ≤-≡ˡ (value-scale vs (suc n)) (≤-≡ʳ (^ᵥ-mono (suc n) bd′) (sym (^ᵥ-mul y (suc m) (suc n))))
    VB : valueOf (scale (suc n) vs) ≤ᵥ y ^ᵥ suc (pr n m)
    VB = subst (λ N → valueOf (scale (suc n) vs) ≤ᵥ y ^ᵥ N) (NP.*-comm (suc m) (suc n)) VB₀
    bound : valueOf (scale (suc m) ws ++ scale (suc n) vs) ≤ᵥ (x · y) ^ᵥ suc (pr n m)
    bound = ≤-≡ˡ (value-append (scale (suc m) ws) (scale (suc n) vs)) (≤-≡ʳ (·-mono VA VB) (sym (^ᵥ-dist x y (suc (pr n m)))))

  flatten : ∀ {a x} → Certificate U a x → MC a x
  flatten (given u) = multipliers 0 ((1 , _) ∷ []) (u ∷ []) (⊠-unitʳ⁻ _)
    (≤-≡ˡ (identityʳ _) ≤-refl)
  flatten unit = multipliers 0 [] [] (⊠-unitʳ _) (≤-≡ʳ ≤-refl (sym (identityʳ 𝟏)))
  flatten (mul c d) = mulMC (flatten c) (flatten d)
  flatten (weaken {n} a≲b y≤x c) with flatten c
  ... | multipliers n′ ws us r bd = multipliers n′ ws us (≲-trans (⊗^-mono (suc n′) a≲b) r) (≤-trans bd (^ᵥ-mono (suc n′) y≤x))
  flatten (root {a} {x} k c) with flatten c
  ... | multipliers n ws us r bd = multipliers (pr k n) ws us (≲-trans (⊗^-mul a (suc k) (suc n)) r)
        (≤-trans bd (≤-≡ʳ ≤-refl (sym (^ᵥ-mul x (suc k) (suc n)))))
