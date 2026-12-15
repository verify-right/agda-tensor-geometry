{-# OPTIONS --safe --without-K #-}
-- Homogeneous substitution on coefficient vectors, and its multiplicativity.
--
-- Fix two polynomials U, V over a commutative ring. For a polynomial P = Σ Pₖ tᵏ, the substitution
--     H n P = Σ_{k ≤ n} Pₖ · Uⁿ⁻ᵏ · Vᵏ
-- sends the degree-n form Σ Pₖ xⁿ⁻ᵏ yᵏ to its image under x ↦ U, y ↦ V (dehomogenised at t = y/x).
-- It reads only the first n+1 coefficients and satisfies the recursion
--     H 0 P = P₀,     H (n+1) P = P₀ · Uⁿ⁺¹ + V · H n (tail P).
-- Main law (`mult`): if deg P ≤ n and deg Q ≤ m then  H (n+m) (P·Q) = H n P · H m Q.
-- `H-shift-power` is the companion  H (m+k) Q = Uᵏ · H m Q  for deg Q ≤ m.
-- All equalities are equalities of polynomials (`_≈ₚ_`: equal coefficients), so no bivariate polynomial
-- type is needed. Uses the ring laws of `Polynomial.ListRing.Propositional`.
open import Algebra.Structures using (IsCommutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)
module Arithmetic.HomogeneousSubstitution {A : Set} {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isRing : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙) where

open import Polynomial.ListRing.Propositional isRing
open import Algebra.Bundles using (CommutativeRing)
open CommutativeRing Ring using (+-identityʳ)
import Ring.IntegerSolver polyRing as P
open P using (_:=_; _:+_; _:*_)
open import Relation.Binary.Reasoning.Setoid (CommutativeRing.setoid polyRing)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; s≤s; z≤n) renaming (_+_ to _+ₙ_; _<_ to _<ₙ_)
import Data.Nat.Properties as NP
open import Data.List.Base using (List; []; _∷_)

-- Powers of a polynomial.
pw : Poly → ℕ → Poly
pw F zero = const 1#
pw F (suc k) = F *ₚ pw F k

pw-+ : ∀ F i j → pw F (i +ₙ j) ≈ₚ pw F i *ₚ pw F j
pw-+ F zero j = ≈-sym (*-identityˡ (pw F j))
pw-+ F (suc i) j = ≈-trans (*-congʳ F (pw-+ F i j)) (≈-sym (*-assoc F (pw F i) (pw F j)))

-- deg P ≤ n.
Deg : ℕ → Poly → Set
Deg n F = ∀ i → n <ₙ i → coeff F i ≡ 0#

Deg-tl : ∀ {n F} → Deg (suc n) F → Deg n (tl F)
Deg-tl {F = F} d i n<i = trans (coeff-tl F i) (d (suc i) (s≤s n<i))

Deg0-const : ∀ {F} → Deg 0 F → F ≈ₚ const (hd F)
Deg0-const {F} d = coeffs go
  where
  go : ∀ i → coeff F i ≡ coeff (const (hd F)) i
  go zero = refl
  go (suc i) = d (suc i) (s≤s z≤n)

Deg0-tl : ∀ {F} → Deg 0 F → tl F ≈ₚ []
Deg0-tl {F} d = coeffs λ i → trans (coeff-tl F i) (d (suc i) (s≤s z≤n))

----------------------------------------------------------------------
-- Small facts about hd, tl, const.

const-0 : const 0# ≈ₚ []
const-0 = coeffs go
  where
  go : ∀ i → coeff (const 0#) i ≡ coeff [] i
  go zero = refl
  go (suc i) = refl

const-cong : ∀ {a b} → a ≡ b → const a ≈ₚ const b
const-cong e = cons-cong e (≈-refl {[]})

const-* : ∀ a b → const (a * b) ≈ₚ const a *ₚ const b
const-* a b = cons-cong (sym (+-identityʳ (a * b))) ≈-refl

tl-cong : ∀ {F G} → F ≈ₚ G → tl F ≈ₚ tl G
tl-cong {F} {G} e = coeffs λ i → trans (coeff-tl F i) (trans (at e (suc i)) (sym (coeff-tl G i)))

tl-+ : ∀ F G → tl (F +ₚ G) ≈ₚ tl F +ₚ tl G
tl-+ [] G = ≈-refl
tl-+ (a ∷ F) [] = ≈-sym (+-identityʳₚ F)
tl-+ (a ∷ F) (b ∷ G) = ≈-refl

tl-· : ∀ a F → tl (a · F) ≈ₚ a · tl F
tl-· a [] = ≈-refl
tl-· a (x ∷ F) = ≈-refl

----------------------------------------------------------------------
-- The substitution.

module _ (U V : Poly) where

  H : ℕ → Poly → Poly
  H zero F = const (hd F)
  H (suc n) F = const (hd F) *ₚ pw U (suc n) +ₚ V *ₚ H n (tl F)

  H-cong : ∀ n {F G} → F ≈ₚ G → H n F ≈ₚ H n G
  H-cong zero e = const-cong (at e zero)
  H-cong (suc n) e = +-cong (*-congˡ _ (const-cong (at e zero)))
                            (*-congʳ V (H-cong n (tl-cong e)))

  H-nil : ∀ n → H n [] ≈ₚ []
  H-nil zero = const-0
  H-nil (suc n) = +-cong {p′ = []} {q′ = []} (*-congˡ (pw U (suc n)) const-0) (≈-trans (*-congʳ V (H-nil n)) (*-zeroʳ V))

  H-+ : ∀ n F G → H n (F +ₚ G) ≈ₚ H n F +ₚ H n G
  H-+ zero F G = const-cong (coeff-+ F G zero)
  H-+ (suc n) F G = begin
    H (suc n) (F +ₚ G)
      ≈⟨ +-cong (*-congˡ (pw U (suc n)) (const-cong (coeff-+ F G zero)))
                (*-congʳ V (≈-trans (H-cong n (tl-+ F G)) (H-+ n (tl F) (tl G)))) ⟩
    (const (hd F) +ₚ const (hd G)) *ₚ pw U (suc n) +ₚ V *ₚ (H n (tl F) +ₚ H n (tl G))
      ≈⟨ P.solve 6 (λ c d w v f g → (c :+ d) :* w :+ v :* (f :+ g) := (c :* w :+ v :* f) :+ (d :* w :+ v :* g))
           ≈-refl (const (hd F)) (const (hd G)) (pw U (suc n)) V (H n (tl F)) (H n (tl G)) ⟩
    H (suc n) F +ₚ H (suc n) G ∎

  H-· : ∀ n a F → H n (a · F) ≈ₚ const a *ₚ H n F
  H-· zero a F = ≈-trans (const-cong (coeff-· a F zero)) (const-* a (hd F))
  H-· (suc n) a F = begin
    H (suc n) (a · F)
      ≈⟨ +-cong (*-congˡ (pw U (suc n)) (≈-trans (const-cong (coeff-· a F zero)) (const-* a (hd F))))
                (*-congʳ V (≈-trans (H-cong n (tl-· a F)) (H-· n a (tl F)))) ⟩
    (const a *ₚ const (hd F)) *ₚ pw U (suc n) +ₚ V *ₚ (const a *ₚ H n (tl F))
      ≈⟨ P.solve 5 (λ c q w v h → (c :* q) :* w :+ v :* (c :* h) := c :* (q :* w :+ v :* h))
           ≈-refl (const a) (const (hd F)) (pw U (suc n)) V (H n (tl F)) ⟩
    const a *ₚ H (suc n) F ∎

  H-shift : ∀ n R → H (suc n) (0# ∷ R) ≈ₚ V *ₚ H n R
  H-shift n R = +-cong (*-congˡ (pw U (suc n)) const-0) ≈-refl

  H-const : ∀ k a → H k (const a) ≈ₚ pw U k *ₚ const a
  H-const zero a = ≈-sym (*-identityˡ (const a))
  H-const (suc k) a = ≈-trans (+-cong ≈-refl (≈-trans (*-congʳ V (H-nil k)) (*-zeroʳ V)))
                        (≈-trans (+-identityʳₚ _) (*-comm (const a) (pw U (suc k))))

  -- Shifting the degree bound multiplies by a power of U.
  H-shift-power : ∀ m k F → Deg m F → H (m +ₙ k) F ≈ₚ pw U k *ₚ H m F
  H-shift-power zero k F d = ≈-trans (H-cong k {F} {const (hd F)} (Deg0-const d)) (H-const k (hd F))
  H-shift-power (suc m) k F d = begin
    H (suc (m +ₙ k)) F
      ≈⟨ +-cong (*-congʳ (const (hd F)) (pw-+ U (suc m) k)) (*-congʳ V (H-shift-power m k (tl F) (Deg-tl {m} {F} d))) ⟩
    const (hd F) *ₚ (pw U (suc m) *ₚ pw U k) +ₚ V *ₚ (pw U k *ₚ H m (tl F))
      ≈⟨ P.solve 5 (λ c a b v h → c :* (a :* b) :+ v :* (b :* h) := b :* (c :* a :+ v :* h))
           ≈-refl (const (hd F)) (pw U (suc m)) (pw U k) V (H m (tl F)) ⟩
    pw U k *ₚ H (suc m) F ∎

  -- Multiplicativity of the substitution.
  mult : ∀ n m F G → Deg n F → Deg m G → H (n +ₙ m) (F *ₚ G) ≈ₚ H n F *ₚ H m G
  mult zero m F G dF dG = begin
    H m (F *ₚ G)
      ≈⟨ H-cong m (≈-trans (*-congˡ G (Deg0-const {F} dF)) (≈-trans (*-comm (const (hd F)) G) (*-const G (hd F)))) ⟩
    H m (hd F · G)
      ≈⟨ H-· m (hd F) G ⟩
    const (hd F) *ₚ H m G ∎
  mult (suc n) m F G dF dG = begin
    H (suc (n +ₙ m)) (F *ₚ G)
      ≈⟨ H-cong (suc (n +ₙ m)) (*-congˡ G (split F)) ⟩
    H (suc (n +ₙ m)) (hd F · G +ₚ (0# ∷ tl F *ₚ G))
      ≈⟨ H-+ (suc (n +ₙ m)) (hd F · G) (0# ∷ tl F *ₚ G) ⟩
    H (suc (n +ₙ m)) (hd F · G) +ₚ H (suc (n +ₙ m)) (0# ∷ tl F *ₚ G)
      ≈⟨ +-cong (H-· (suc (n +ₙ m)) (hd F) G) (H-shift (n +ₙ m) (tl F *ₚ G)) ⟩
    const (hd F) *ₚ H (suc (n +ₙ m)) G +ₚ V *ₚ H (n +ₙ m) (tl F *ₚ G)
      ≈⟨ +-cong (*-congʳ (const (hd F)) shifted) (*-congʳ V (mult n m (tl F) G (Deg-tl {n} {F} dF) dG)) ⟩
    const (hd F) *ₚ (pw U (suc n) *ₚ H m G) +ₚ V *ₚ (H n (tl F) *ₚ H m G)
      ≈⟨ P.solve 5 (λ c w g v h → c :* (w :* g) :+ v :* (h :* g) := (c :* w :+ v :* h) :* g)
           ≈-refl (const (hd F)) (pw U (suc n)) (H m G) V (H n (tl F)) ⟩
    H (suc n) F *ₚ H m G ∎
    where
    shifted : H (suc (n +ₙ m)) G ≈ₚ pw U (suc n) *ₚ H m G
    shifted = ≈-trans (subst′ (NP.+-comm (suc n) m)) (H-shift-power m (suc n) G dG)
      where
      subst′ : ∀ {i j} → i ≡ j → H i G ≈ₚ H j G
      subst′ refl = ≈-refl
