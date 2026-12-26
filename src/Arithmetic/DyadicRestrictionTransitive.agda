{-# OPTIONS --safe --without-K #-}
-- Transitivity of the dyadic comparison ⪯M (`Arithmetic.DyadicRestriction`).
--   Approx-trans   one level n: copies m₁ (copies m₂ Zⁿ) → copies m₁ P₂ → P, errors act As(copies m₁ G₂) + G₁, act As(copies m₁ L₂) + L₁
--   ⪯[]-trans      explicit composite budget `budget₃`, rate `rate₂` for the outer comparison, ε = 1/(2k+2) in both
--   ⪯M-trans       the composite budget is linear
-- Uses the maps of the inner comparison on the errors of the outer one (`Err-act`), `Small-copies`, `Div2-copies`.
module Arithmetic.DyadicRestrictionTransitive where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; _^_) renaming (_+_ to _+ₙ_; _*_ to _×ₙ_)
import Data.Nat.Properties as NP
open import Data.Nat.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:+_; _:*_; _:=_; con)
open import Data.Integer.Base as ℤ using (ℤ)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.List.Base using (List; []; _∷_; map; length)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Properties as LP
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; 1ℚ)
import Data.Rational.Properties as QP
open import Relation.Binary.PropositionalEquality as ≡ using (_≡_; refl; sym; trans; cong; cong₂; subst; subst₂)
open import Arithmetic.HeightBoundedRestrictionEntry
open import Arithmetic.IntegerRational using (ι; +-homo)
open import Arithmetic.HeightBoundedRestriction
open import Arithmetic.DyadicRestriction using (copies; zipSuc; Div2; Small; Approx; _⪯[_]_; Linear; _⪯M_)
open import Arithmetic.DyadicRestrictionTrans using (act-+; Div2-weaken; Div2-+; Err-act; act-split)
open import Arithmetic.DyadicRestrictionCopies using (HtRestricts-copies; copies-cong; copies-bound-half)
open import Arithmetic.DyadicRestrictionCopiesOfCopies using (HtRestricts-copies-copies; Dims-copies)
open import Arithmetic.DyadicRestrictionCopiesDiv2 using (Div2-copies)
open import Tensor.Restriction CS using (Restricts; restricts)
open import Algebra.Bundles using (CommutativeRing)
open import Tensor.Finite CS
open import Tensor.Legwise using (module Ops)
open Ops CS using (direct; left; right; power)
import Algebra.Solver.CommutativeMonoid (CommutativeRing.+-commutativeMonoid QP.+-*-commutativeRing) as AddS
open import Arithmetic.DyadicRestrictionSmallCopies using (ι-mono; mulMono; 0≤P; P-pos; cancelPos; Small-copies)

------------------------------------------------------------------------
-- Additivity of copies

copies-+ : ∀ {ds} m (S T : Tensor ds) → copies m (λ i → S i ℚ.+ T i) ≈ᵗ (λ x → copies m S x ℚ.+ copies m T x)
copies-+ zero    S T x = sym (QP.+-identityˡ 0ℚ)
copies-+ {ds} (suc m) S T x =
  trans (cong₂ ℚ._+_ (act-+ (left (zipSuc ds m)) S T x)
          (trans (act-cong {As = right (zipSuc ds m)} ≋ᵐ-refl (copies-+ m S T) x)
                 (act-+ (right (zipSuc ds m)) (copies m S) (copies m T) x)))
        (AddS.solve 4 (λ a b c d → ((a AddS.⊕ b) AddS.⊕ (c AddS.⊕ d)) , ((a AddS.⊕ c) AddS.⊕ (b AddS.⊕ d)))
           refl (act (left (zipSuc ds m)) S x) (act (left (zipSuc ds m)) T x)
                (act (right (zipSuc ds m)) (copies m S) x) (act (right (zipSuc ds m)) (copies m T) x))

------------------------------------------------------------------------
-- Weakening of the error classes

Div2-mono : ∀ {a b y} → a ≤ b → Div2 b y → Div2 a y
Div2-mono {a} {b} le d = Div2-weaken {a} {b ℕ.∸ a} (subst (λ t → Div2 t _) (sym (NP.m+[n∸m]≡n le)) d)

P-mono : ∀ {a b} → a ≤ b → P a ℚ.≤ P b
P-mono {a} {b} le = subst₂ ℚ._≤_ (ι-P a) (ι-P b) (ι-mono (NP.^-monoʳ-≤ 2 le))

Small-mono : ∀ {a b y} → a ≤ b → Small b y → Small a y
Small-mono le s = QP.≤-trans (mulMonoʳ′ (QP.0≤∣p∣ _) (P-mono le)) s
  where mulMonoʳ′ : ∀ {r p q} → 0ℚ ℚ.≤ r → p ℚ.≤ q → p ℚ.* r ℚ.≤ q ℚ.* r
        mulMonoʳ′ {r} 0≤r le′ = QP.*-monoʳ-≤-nonNeg r {{ℚ.nonNegative 0≤r}} le′

-- The sum of two entries that are 2^-(k+1)-small is 2^-k-small.
Small-+ : ∀ {k a b} → Small (suc k) a → Small (suc k) b → Small k (a ℚ.+ b)
Small-+ {k} {a} {b} sa sb = cancelPos (P-pos 1)
  (QP.≤-trans (mulMono (0≤P 1) (mulMono (0≤P k) (QP.∣p+q∣≤∣p∣+∣q∣ a b)))
  (QP.≤-trans (QP.≤-reflexive (trans (cong (P 1 ℚ.*_) (QP.*-distribˡ-+ (P k) ℚ.∣ a ∣ ℚ.∣ b ∣))
                                      (QP.*-distribˡ-+ (P 1) _ _)))
  (QP.≤-trans (QP.+-mono-≤ (QP.≤-trans (QP.≤-reflexive (shift a)) sa) (QP.≤-trans (QP.≤-reflexive (shift b)) sb))
  (QP.≤-reflexive (trans (sym (+-homo (ℤ.+ 1) (ℤ.+ 1))) (trans (ι-P 1) (sym (QP.*-identityʳ (P 1)))))))))
  where
  shift : ∀ q → P 1 ℚ.* (P k ℚ.* ℚ.∣ q ∣) ≡ P (suc k) ℚ.* ℚ.∣ q ∣
  shift q = trans (sym (QP.*-assoc (P 1) (P k) ℚ.∣ q ∣)) (cong (ℚ._* ℚ.∣ q ∣) (sym (P-+ 1 k)))

------------------------------------------------------------------------
-- Dimension bookkeeping

Dims-power : ∀ {σ ds} n → Dims σ ds → Dims (σ ×ₙ n) (map (_^ n) ds)
Dims-power n []         = []
Dims-power {σ} n (_∷_ {x = e} le les) =
  NP.≤-trans (NP.^-monoˡ-≤ n {e} {2 ^ σ} le) (NP.≤-reflexive (NP.^-*-assoc 2 σ n)) ∷ Dims-power {σ} n les

-- The number of copies is at most 2^n.
copies-le : ∀ {k m n} → m ^ suc k ≤ 2 ^ n → m ≤ 2 ^ n
copies-le {k} {zero}  le = ℕ.z≤n
copies-le {k} {suc m} le = NP.≤-trans (NP.m≤m*n (suc m) (suc m ^ k) {{NP.m^n≢0 (suc m) k}}) le

length-map² : ∀ (f g : ℕ → ℕ) (ds : List ℕ) → length (map f (map g ds)) ≡ length ds
length-map² f g ds = trans (LP.length-map f (map g ds)) (LP.length-map g ds)

------------------------------------------------------------------------
-- Transitivity at one level n

Approx-trans : ∀ {ds} {h₁ h₂ k c c₁ c₂ n σ} {X Y Z : Tensor ds} → Dims σ ds →
  suc (c ×ₙ n) ≤ c₁ ×ₙ n →
  n +ₙ (length ds ×ₙ ((n +ₙ σ ×ₙ n) +ₙ h₁) +ₙ suc (c ×ₙ n)) ≤ c₂ ×ₙ n →
  Approx h₁ (k +ₙ suc k) c₁ n X Y → Approx h₂ (k +ₙ suc k) c₂ n Y Z →
  Approx ((h₁ +ₙ ((h₂ +ₙ 0) +ₙ (n +ₙ (n +ₙ σ ×ₙ n)))) +ₙ (n +ₙ σ ×ₙ n)) k c n X Z
Approx-trans {ds} {h₁} {h₂} {k} {c} {c₁} {c₂} {n} {σ} {X} {Y} {Z} dσ hc₁ hc₂ a₁ a₂ = record
  { m = m₁ ×ₙ m₂
  ; m-bound = copies-bound-half k m₁ m₂ n A₁.m-bound A₂.m-bound
  ; Pₙ = Pn
  ; Gₙ = λ x → act As (copies m₁ A₂.Gₙ) x ℚ.+ A₁.Gₙ x
  ; Lₙ = λ x → act As (copies m₁ A₂.Lₙ) x ℚ.+ A₁.Lₙ x
  ; restr = HtRestricts-trans dMid₁ (HtRestricts-trans dMid₀ (HtRestricts-copies-copies m₁ m₂ (power Z n)) (HtRestricts-copies m₁ A₂.restr))
                                    (restricts As (λ _ → refl) , hAs)
  ; high = λ x → Div2-+ {c ×ₙ n} (Div2-mono (NP.n≤1+n _) (proj₁ (err x))) (Div2-mono (NP.<⇒≤ hc₁) (A₁.high x))
  ; low = λ x → Small-+ {c ×ₙ n} (proj₂ (err x)) (Small-mono hc₁ (A₁.low x))
  ; split = splitEq
  }
  where
  module A₁ = Approx a₁
  module A₂ = Approx a₂
  m₁ m₂ : ℕ
  m₁ = A₁.m
  m₂ = A₂.m
  le₁ : m₁ ≤ 2 ^ n
  le₁ = copies-le {k +ₙ suc k} {m₁} {n} A₁.m-bound
  le₂ : m₂ ≤ 2 ^ n
  le₂ = copies-le {k +ₙ suc k} {m₂} {n} A₂.m-bound
  dMid₀ : Dims (n +ₙ (n +ₙ σ ×ₙ n)) (map (m₁ ×ₙ_) (map (m₂ ×ₙ_) (map (_^ n) ds)))
  dMid₀ = Dims-copies {n} {n +ₙ σ ×ₙ n} le₁ (Dims-copies {n} {σ ×ₙ n} le₂ (Dims-power {σ} n dσ))
  dMid₁ : Dims (n +ₙ σ ×ₙ n) (map (m₁ ×ₙ_) (map (_^ n) ds))
  dMid₁ = Dims-copies {n} {σ ×ₙ n} le₁ (Dims-power {σ} n dσ)
  As : Maps (map (_^ n) ds) (map (m₁ ×ₙ_) (map (_^ n) ds))
  As = Restricts.maps (proj₁ A₁.restr)
  hAs : HtMaps h₁ As
  hAs = proj₂ A₁.restr
  Pn : Tensor (map (_^ n) ds)
  Pn = act As (copies m₁ A₂.Pₙ)
  E : ℕ
  E = length (map (m₁ ×ₙ_) (map (_^ n) ds)) ×ₙ ((n +ₙ σ ×ₙ n) +ₙ h₁) +ₙ suc (c ×ₙ n)
  hc₂′ : n +ₙ E ≤ c₂ ×ₙ n
  hc₂′ = subst (λ r → n +ₙ (r ×ₙ ((n +ₙ σ ×ₙ n) +ₙ h₁) +ₙ suc (c ×ₙ n)) ≤ c₂ ×ₙ n) (sym (length-map² (m₁ ×ₙ_) (_^ n) ds)) hc₂
  dG : ∀ is → Div2 E (copies m₁ A₂.Gₙ is)
  dG = Div2-copies m₁ (λ is → Div2-mono (NP.≤-trans (NP.m≤n+m E n) hc₂′) (A₂.high is))
  dL : ∀ is → Small E (copies m₁ A₂.Lₙ is)
  dL = Small-copies {n} {E} m₁ le₁ (λ is → Small-mono hc₂′ (A₂.low is))
  err : ∀ x → Div2 (suc (c ×ₙ n)) (act As (copies m₁ A₂.Gₙ) x) × Small (suc (c ×ₙ n)) (act As (copies m₁ A₂.Lₙ) x)
  err = Err-act {j = suc (c ×ₙ n)} hAs dMid₁ {copies m₁ A₂.Gₙ} {copies m₁ A₂.Lₙ} dG dL
  splitCopies : ∀ is → copies m₁ (power Y n) is ≡ copies m₁ A₂.Pₙ is ℚ.+ (copies m₁ A₂.Gₙ is ℚ.+ copies m₁ A₂.Lₙ is)
  splitCopies is = trans (copies-cong m₁ A₂.split is)
    (trans (copies-+ m₁ A₂.Pₙ (λ i → A₂.Gₙ i ℚ.+ A₂.Lₙ i) is)
           (cong (copies m₁ A₂.Pₙ is ℚ.+_) (copies-+ m₁ A₂.Gₙ A₂.Lₙ is)))
  splitEq : ∀ x → power X n x ≡ Pn x ℚ.+ ((act As (copies m₁ A₂.Gₙ) x ℚ.+ A₁.Gₙ x) ℚ.+ (act As (copies m₁ A₂.Lₙ) x ℚ.+ A₁.Lₙ x))
  splitEq x = trans (A₁.split x)
    (trans (cong (ℚ._+ (A₁.Gₙ x ℚ.+ A₁.Lₙ x)) (trans (sym (Restricts.witness (proj₁ A₁.restr) x)) (act-split As splitCopies x)))
           (AddS.solve 5 (λ p g l g′ l′ → ((p AddS.⊕ (g AddS.⊕ l)) AddS.⊕ (g′ AddS.⊕ l′)) , (p AddS.⊕ ((g AddS.⊕ g′) AddS.⊕ (l AddS.⊕ l′))))
              refl (Pn x) (act As (copies m₁ A₂.Gₙ) x) (act As (copies m₁ A₂.Lₙ) x) (A₁.Gₙ x) (A₁.Lₙ x)))

------------------------------------------------------------------------
-- Transitivity of ⪯[ B ]

-- Some power of two bounds every leg dimension.
Dims-mono : ∀ {a b ds} → a ≤ b → Dims a ds → Dims b ds
Dims-mono le []         = []
Dims-mono {a} {b} le (_∷_ {x = e} p ps) = NP.≤-trans p (NP.^-monoʳ-≤ 2 le) ∷ Dims-mono le ps

≤2^ : ∀ d → d ≤ 2 ^ d
≤2^ zero    = ℕ.z≤n
≤2^ (suc d) = NP.≤-trans (NP.+-mono-≤ (NP.m^n>0 2 d) (≤2^ d))
                (NP.≤-reflexive (cong (2 ^ d +ₙ_) (sym (NP.+-identityʳ (2 ^ d)))))

dims-exist : ∀ ds → Σ ℕ λ σ → Dims σ ds
dims-exist []       = 0 , []
dims-exist (d ∷ ds) with dims-exist ds
... | σ , dσ = (d +ₙ σ) , NP.≤-trans (≤2^ d) (NP.^-monoʳ-≤ 2 (NP.m≤m+n d σ))
                          ∷ Dims-mono (NP.m≤n+m σ d) dσ

-- The explicit rate and budget of the composite. σ bounds the leg dimensions (`Dims σ ds`),
-- r = length ds, and K k c is a linear coefficient for the inner budget: B₁ k c n ≤ K k c · n.
rate₂ : ℕ → ℕ → (ℕ → ℕ → ℕ) → ℕ → ℕ → ℕ
rate₂ r σ K k c = r ×ₙ (suc σ +ₙ K (k +ₙ suc k) (suc c)) +ₙ c +ₙ 2

budget₃ : (B₁ B₂ : ℕ → ℕ → ℕ → ℕ) → ℕ → ℕ → (ℕ → ℕ → ℕ) → ℕ → ℕ → ℕ → ℕ
budget₃ B₁ B₂ r σ K k c n =
  (B₁ (k +ₙ suc k) (suc c) n +ₙ ((B₂ (k +ₙ suc k) (rate₂ r σ K k c) n +ₙ 0) +ₙ (n +ₙ (n +ₙ σ ×ₙ n)))) +ₙ (n +ₙ σ ×ₙ n)

private
  suc≤ : ∀ {n t} → 1 ≤ n → suc t ≤ n +ₙ t
  suc≤ {n} {t} p = NP.+-monoˡ-≤ t p

  rate-ineq : ∀ r σ K c n h₁ → 1 ≤ n → h₁ ≤ K ×ₙ n →
    n +ₙ (r ×ₙ ((n +ₙ σ ×ₙ n) +ₙ h₁) +ₙ suc (suc c ×ₙ n)) ≤ suc (r ×ₙ (suc σ +ₙ K) +ₙ c +ₙ 2) ×ₙ n
  rate-ineq r σ K c n h₁ 1≤n hK =
    NP.≤-trans (NP.+-monoʳ-≤ n (NP.+-mono-≤ (NP.*-monoʳ-≤ r (NP.+-monoʳ-≤ (n +ₙ σ ×ₙ n) hK)) (suc≤ {n} {suc c ×ₙ n} 1≤n)))
      (NP.≤-reflexive (solve 5 (λ r σ K c n → n :+ (r :* ((n :+ σ :* n) :+ K :* n) :+ (n :+ (con 1 :+ c) :* n))
                                              := (con 1 :+ (r :* (con 1 :+ σ :+ K) :+ c :+ con 2)) :* n) refl r σ K c n))

-- Transitivity with explicit budgets. Every leg dimension is ≤ 2^σ and the inner budget satisfies B₁ k c n ≤ K k c · n.
-- Inner comparison at rate suc c and outer at rate₂, both with ε = 1/(2k+2); the composite has ε = 1/(k+1).
⪯[]-trans : ∀ {ds} {B₁ B₂} {X Y Z : Tensor ds} σ → Dims σ ds → (K : ℕ → ℕ → ℕ) →
  (∀ k c n → B₁ k c n ≤ K k c ×ₙ n) → X ⪯[ B₁ ] Y → Y ⪯[ B₂ ] Z → X ⪯[ budget₃ B₁ B₂ (length ds) σ K ] Z
⪯[]-trans {ds} {B₁} {B₂} σ dσ K hK r₁ r₂ k c =
  suc (N₁ +ₙ N₂) , λ n N≤n →
    Approx-trans {c = suc c} {c₁ = suc (suc c)} {c₂ = suc (rate₂ (length ds) σ K k c)} {σ = σ} dσ
      (suc≤ {n} {suc c ×ₙ n} (1≤n n N≤n))
      (rate-ineq (length ds) σ (K (k +ₙ suc k) (suc c)) c n (B₁ (k +ₙ suc k) (suc c) n) (1≤n n N≤n) (hK _ _ n))
      (proj₂ (r₁ (k +ₙ suc k) (suc c)) n (NP.≤-trans (NP.≤-trans (NP.m≤m+n N₁ N₂) (NP.n≤1+n _)) N≤n))
      (proj₂ (r₂ (k +ₙ suc k) (rate₂ (length ds) σ K k c)) n (NP.≤-trans (NP.≤-trans (NP.m≤n+m N₂ N₁) (NP.n≤1+n _)) N≤n))
  where
  N₁ N₂ : ℕ
  N₁ = proj₁ (r₁ (k +ₙ suc k) (suc c))
  N₂ = proj₁ (r₂ (k +ₙ suc k) (rate₂ (length ds) σ K k c))
  1≤n : ∀ n → suc (N₁ +ₙ N₂) ≤ n → 1 ≤ n
  1≤n n p = NP.≤-trans (ℕ.s≤s ℕ.z≤n) p

-- Transitivity of ⪯M (Definition 5.1): the composite budget is again linear in n.
⪯M-trans : ∀ {ds} {X Y Z : Tensor ds} → X ⪯M Y → Y ⪯M Z → X ⪯M Z
⪯M-trans {ds} {X} {Y} {Z} (B₁ , lin₁ , r₁) (B₂ , lin₂ , r₂) = budget₃ B₁ B₂ (length ds) σ K , lin , ⪯[]-trans σ dσ K hK r₁ r₂
  where
  σ : ℕ
  σ = proj₁ (dims-exist ds)
  dσ : Dims σ ds
  dσ = proj₂ (dims-exist ds)
  K : ℕ → ℕ → ℕ
  K k c = proj₁ (lin₁ k c)
  hK : ∀ k c n → B₁ k c n ≤ K k c ×ₙ n
  hK k c = proj₂ (lin₁ k c)
  lin : Linear (budget₃ B₁ B₂ (length ds) σ K)
  lin k c = (K₁ +ₙ ((K₂ +ₙ 0) +ₙ (1 +ₙ (1 +ₙ σ)))) +ₙ (1 +ₙ σ) , λ n →
    NP.≤-trans (NP.+-mono-≤ (NP.+-mono-≤ (hK (k +ₙ suc k) (suc c) n)
                               (NP.+-monoˡ-≤ (n +ₙ (n +ₙ σ ×ₙ n)) (NP.+-monoˡ-≤ 0 (proj₂ (lin₂ (k +ₙ suc k) c₂) n))))
                             (NP.≤-refl {n +ₙ σ ×ₙ n}))
      (NP.≤-reflexive (solve 4 (λ K₁ K₂ σ n → (K₁ :* n :+ ((K₂ :* n :+ con 0) :+ (n :+ (n :+ σ :* n)))) :+ (n :+ σ :* n)
                                               := ((K₁ :+ ((K₂ :+ con 0) :+ (con 1 :+ (con 1 :+ σ)))) :+ (con 1 :+ σ)) :* n) refl K₁ K₂ σ n))
    where
    c₂ : ℕ
    c₂ = rate₂ (length ds) σ K k c
    K₁ K₂ : ℕ
    K₁ = K (k +ₙ suc k) (suc c)
    K₂ = proj₁ (lin₂ (k +ₙ suc k) c₂)
