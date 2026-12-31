{-# OPTIONS --safe --without-K #-}
-- Largest-remainder rounding with exact mass.
--
-- Arithmetic.MassRound gives r = K − Σ ⌊Kpᵢ⌋ = Σ fᵢ with 0 ≤ fᵢ < 1.
-- Repeatedly extract a largest fᵢ, breaking ties toward the smaller
-- index. For the selected sum A and the unselected sum r − A, comparing
-- every selected fraction with every unselected one yields
-- (m − r) A ≥ r (r − A), hence m A ≥ r². The absolute error is
-- 2 (r − A), and (m − 2r)² ≥ 0 gives Σ |Kpᵢ − kᵢ| ≤ m / 2.
--
-- p = (0, 1/2, 1/3, 1/6) and K = 5 produce (0, 2, 2, 1).

module Arithmetic.MassRoundSharp where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Integer.Base as ℤ using (+_; +≤+)
open import Data.List.Base using (List; []; _∷_; map; length)
open import Data.List.Relation.Unary.All
  using (All) renaming ([] to []ₐ; _∷_ to _∷ₐ_)
import Data.List.Relation.Unary.All as All
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _∸_)
import Data.Nat.Properties as ℕP
open ℕP using (_≤?_; _≟_; 1+n≰n)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂; Σ; ∃)
open import Data.Rational.Base as ℚ
  using (ℚ; 0ℚ; 1ℚ; ½; _+_; _-_; _*_; _≤_; _<_; ∣_∣; _/_; Positive; positive; nonNegative; NonZero)
import Data.Rational.Properties as QP
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; cong₂; subst; subst₂; module ≡-Reasoning)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no)
open import Relation.Nullary.Negation.Core using (¬_)

open import Algebra.Properties.Group QP.+-0-group using (⁻¹-involutive; ε⁻¹≈ε)
open import Arithmetic.MassRound as MR
  using ( Entry; entries; aOf; fOf; pOf; budgetOf; frac-sum; f-bounds
        ; floors-≤K; sumℚ; sumℕ; errList; errAt; sum-<1; nat-≤-reflect
        ; shift1; f-minus-1; 0<1-f; entries-len; 0<1
        ; err-keep; err-up; entry-spec; cancelʳ; sub-hom; nat-sub; positives; f≡0 )
open import Arithmetic.NatHomo using (nat-add; nat-mul)
open import Arithmetic.NatRational using (natℚ; nat-zero; nat-suc; nat-nonneg)
open import Arithmetic.PositivePartSquare using (sq-nonneg)

open ≡-Reasoning

Ix : Set
Ix = ℕ × ℚ

fsum : List Ix → ℚ
fsum [] = 0ℚ
fsum ((_ , f) ∷ xs) = f + fsum xs

data Any≡ : Ix → List Ix → Set where
  here  : ∀ {e es} → Any≡ e (e ∷ es)
  there : ∀ {e e' es} → Any≡ e es → Any≡ e (e' ∷ es)

prefer : Ix → Ix → Ix
prefer (i , f) (j , g) with QP.<-cmp f g
... | tri< _ _ _ = (j , g)
... | tri> _ _ _ = (i , f)
... | tri≈ _ _ _ with i ≤? j
... | yes _ = (i , f)
... | no  _ = (j , g)

prefer-which : ∀ a b → prefer a b ≡ a ⊎ prefer a b ≡ b
prefer-which (i , f) (j , g) with QP.<-cmp f g
... | tri< _ _ _ = inj₂ refl
... | tri> _ _ _ = inj₁ refl
... | tri≈ _ _ _ with i ≤? j
... | yes _ = inj₁ refl
... | no  _ = inj₂ refl

prefer-≥ : ∀ a b → proj₂ a ≤ proj₂ (prefer a b) × proj₂ b ≤ proj₂ (prefer a b)
prefer-≥ (i , f) (j , g) with QP.<-cmp f g
... | tri< f<g _ _ = QP.<⇒≤ f<g , QP.≤-refl
... | tri> _ _ g<f = QP.≤-refl , QP.<⇒≤ g<f
... | tri≈ _ eq _ with i ≤? j
... | yes _ = QP.≤-refl , subst (_≤ f) eq QP.≤-refl
... | no  _ = subst (_≤ g) (sym eq) QP.≤-refl , QP.≤-refl

best : Ix → List Ix → Ix
best b [] = b
best b (x ∷ xs) = best (prefer b x) xs

best-≥ : ∀ b xs → All (λ e → proj₂ e ≤ proj₂ (best b xs)) (b ∷ xs)
best-≥ b [] = QP.≤-refl ∷ₐ []ₐ
best-≥ b (x ∷ xs) =
  push (prefer-≥ b x) (best-≥ (prefer b x) xs)
  where
  push : ∀ {p xs} →
         proj₂ b ≤ proj₂ p × proj₂ x ≤ proj₂ p →
         All (λ e → proj₂ e ≤ proj₂ (best p xs)) (p ∷ xs) →
         All (λ e → proj₂ e ≤ proj₂ (best p xs)) (b ∷ x ∷ xs)
  push {p} (b≤ , x≤) (p≤ ∷ₐ rest) =
    QP.≤-trans b≤ p≤ ∷ₐ QP.≤-trans x≤ p≤ ∷ₐ rest

best-mem : ∀ b xs → Any≡ (best b xs) (b ∷ xs)
best-mem b [] = here
best-mem b (x ∷ xs) with prefer-which b x
... | inj₁ eq =
  subst (λ p → Any≡ (best p xs) (b ∷ x ∷ xs)) (sym eq) (insert (best-mem b xs))
  where
  insert : ∀ {e ys} → Any≡ e (b ∷ ys) → Any≡ e (b ∷ x ∷ ys)
  insert here = here
  insert (there m) = there (there m)
... | inj₂ eq =
  subst (λ p → Any≡ (best p xs) (b ∷ x ∷ xs)) (sym eq) (there (best-mem x xs))

drop : ∀ {e xs} → Any≡ e xs → List Ix
drop (here {es = es}) = es
drop (there {e' = e'} m) = e' ∷ drop m

-- (a + (b + c)) ≡ b + (a + c)
swapf : ∀ g p D → g + (p + D) ≡ p + (g + D)
swapf g p D = trans (sym (QP.+-assoc g p D))
                (trans (cong (λ t → t + D) (QP.+-comm g p)) (QP.+-assoc p g D))

drop-sum : ∀ {e xs} (m : Any≡ e xs) → fsum xs ≡ proj₂ e + fsum (drop m)
drop-sum here = refl
drop-sum {e} (there {e' = (_ , g)} m) = trans (cong (λ t → g + t) (drop-sum m)) (swapf g (proj₂ e) (fsum (drop m)))

drop-len : ∀ {e} xs (m : Any≡ e xs) → length (drop m) ≡ ℕ.pred (length xs)
drop-len [] ()
drop-len (_ ∷ _) here = refl
drop-len (_ ∷ es) (there m) =
  trans (cong suc (drop-len es m)) (pred-suc es m)
  where
  pred-suc : ∀ es (m : Any≡ _ es) → suc (ℕ.pred (length es)) ≡ length es
  pred-suc [] ()
  pred-suc (_ ∷ _) _ = refl

all-any : ∀ {P : Ix → Set} {e : Ix} {xs : List Ix} → All P xs → Any≡ e xs → P e
all-any (p ∷ₐ _) here = p
all-any (_ ∷ₐ ps) (there m) = all-any ps m

all-drop : ∀ {P : Ix → Set} {e : Ix} {xs : List Ix} (m : Any≡ e xs) → All P xs → All P (drop m)
all-drop here (_ ∷ₐ rest) = rest
all-drop (there m) (p ∷ₐ rest) = p ∷ₐ all-drop m rest

dom : List Ix → List Ix → Set
dom sel uns = All (λ s → All (λ u → proj₂ u ≤ proj₂ s) uns) sel

record Cut (r : ℕ) (xs : List Ix) : Set₁ where
  field
    sel uns : List Ix
    sum≡ : fsum sel + fsum uns ≡ fsum xs
    dominated : dom sel uns
    len≡ : length sel ≡ r
    add≡ : length sel ℕ.+ length uns ≡ length xs
    kept : ∀ {P} → All P xs → All P uns
    taken : ∀ {P} → All P xs → All P sel

open Cut

cut : ∀ r xs → r ℕ.≤ length xs → Cut r xs
cut zero xs _ = record
  { sel = []
  ; uns = xs
  ; sum≡ = QP.+-identityˡ (fsum xs)
  ; dominated = []ₐ
  ; len≡ = refl
  ; add≡ = ℕP.+-identityˡ (length xs)
  ; kept = λ all → all
  ; taken = λ _ → []ₐ
  }
cut (suc r) (x ∷ ys) r≤ =
  let mem = best-mem x ys
      b = best x ys
      rest = drop mem
      r≤r = subst (r ℕ.≤_) (sym (drop-len (x ∷ ys) mem)) (ℕ.s≤s⁻¹ r≤)
      ih = cut r rest r≤r
  in record
  { sel = b ∷ sel ih
  ; uns = uns ih
  ; sum≡ = begin
      proj₂ b + fsum (sel ih) + fsum (uns ih)
        ≡⟨ QP.+-assoc (proj₂ b) (fsum (sel ih)) (fsum (uns ih)) ⟩
      proj₂ b + (fsum (sel ih) + fsum (uns ih))
        ≡⟨ cong (λ z → proj₂ b + z) (sum≡ ih) ⟩
      proj₂ b + fsum rest
        ≡⟨ sym (drop-sum mem) ⟩
      fsum (x ∷ ys) ∎
  ; dominated = kept ih (all-drop mem (best-≥ x ys)) ∷ₐ dominated ih
  ; len≡ = cong suc (len≡ ih)
  ; add≡ = begin
      suc (length (sel ih)) ℕ.+ length (uns ih)
        ≡⟨ cong suc (add≡ ih) ⟩
      suc (length rest)
        ≡⟨ cong suc (drop-len (x ∷ ys) mem) ⟩
      suc (ℕ.pred (length (x ∷ ys)))
        ≡⟨⟩
      length (x ∷ ys) ∎
  ; kept = λ all → kept ih (all-drop mem all)
  ; taken = λ all → all-any all mem ∷ₐ taken ih (all-drop mem all)
  }
cut (suc _) [] ()

enum : ℕ → List ℚ → List Ix
enum i [] = []
enum i (f ∷ fs) = (i , f) ∷ enum (suc i) fs

enum-len : ∀ i fs → length (enum i fs) ≡ length fs
enum-len i [] = refl
enum-len i (_ ∷ fs) = cong suc (enum-len (suc i) fs)

enum-sum : ∀ i fs → fsum (enum i fs) ≡ sumℚ fs
enum-sum i [] = refl
enum-sum i (f ∷ fs) = cong (λ z → f + z) (enum-sum (suc i) fs)

-- s + s n = s (n + 1) for the cast n of a length.
step-row : ∀ s n → s * natℚ (suc n) ≡ s + s * natℚ n
step-row s n = begin
  s * natℚ (suc n)                ≡⟨ cong (s *_) (nat-suc n) ⟩
  s * (natℚ n + 1ℚ)               ≡⟨ QP.*-distribˡ-+ s (natℚ n) 1ℚ ⟩
  s * natℚ n + s * 1ℚ             ≡⟨ cong (λ t → s * natℚ n + t) (QP.*-identityʳ s) ⟩
  s * natℚ n + s                  ≡⟨ QP.+-comm (s * natℚ n) s ⟩
  s + s * natℚ n                  ∎

-- Sum of selected fractions against the unselected ones.
-- Each unselected value is at most the selected value s, so the sum is
-- at most s times the count.
≤-rows : ∀ s us → All (λ u → proj₂ u ≤ s) us → fsum us ≤ s * natℚ (length us)
≤-rows s [] _ = QP.≤-reflexive (trans (sym (QP.*-zeroʳ s)) (cong (λ z → s * z) (sym nat-zero)))
≤-rows s ((_ , f) ∷ us) (f≤ ∷ₐ rest) =
  QP.≤-trans (QP.+-mono-≤ f≤ (≤-rows s us rest))
    (QP.≤-reflexive (sym (step-row s (length us))))

suc-mul : ∀ n x → natℚ (suc n) * x ≡ natℚ n * x + x
suc-mul n x = begin
  natℚ (suc n) * x         ≡⟨ cong (_* x) (nat-suc n) ⟩
  (natℚ n + 1ℚ) * x        ≡⟨ QP.*-distribʳ-+ x (natℚ n) 1ℚ ⟩
  natℚ n * x + 1ℚ * x      ≡⟨ cong (λ t → natℚ n * x + t) (QP.*-identityˡ x) ⟩
  natℚ n * x + x           ∎

rhs-eq : ∀ l a s → l * a + s * l ≡ l * (s + a)
rhs-eq l a s = begin
  l * a + s * l           ≡⟨ cong (λ t → l * a + t) (QP.*-comm s l) ⟩
  l * a + l * s           ≡⟨ QP.+-comm (l * a) (l * s) ⟩
  l * s + l * a           ≡⟨ sym (QP.*-distribˡ-+ l s a) ⟩
  l * (s + a)             ∎

pair-≤ : ∀ sel uns → dom sel uns →
         natℚ (length sel) * fsum uns ≤ natℚ (length uns) * fsum sel
pair-≤ [] uns _ =
  QP.≤-reflexive (trans (QP.*-zeroˡ (fsum uns)) (sym (QP.*-zeroʳ (natℚ (length uns)))))
pair-≤ ((_ , s) ∷ sel) uns (s≥ ∷ₐ rest) =
  QP.≤-trans (QP.≤-reflexive (suc-mul (length sel) (fsum uns)))
    (QP.≤-trans (QP.+-mono-≤ (pair-≤ sel uns rest) (≤-rows s uns s≥))
      (QP.≤-reflexive (rhs-eq (natℚ (length uns)) (fsum sel) s)))

two : ℚ
two = 1ℚ + 1ℚ

two≡ : natℚ 2 ≡ two
two≡ = begin
  natℚ 2 ≡⟨ nat-suc 1 ⟩
  natℚ 1 + 1ℚ ≡⟨ cong (_+ 1ℚ) (nat-suc 0) ⟩
  (natℚ 0 + 1ℚ) + 1ℚ ≡⟨ cong (_+ 1ℚ) (cong (_+ 1ℚ) nat-zero) ⟩
  (0ℚ + 1ℚ) + 1ℚ ≡⟨ cong (_+ 1ℚ) (QP.+-identityˡ 1ℚ) ⟩
  two ∎

-- 2U ≤ m/2 from R·U ≤ D·A and A + U = R, with D = m − r.
0≤two : 0ℚ ≤ two
0≤two = subst (0ℚ ≤_) two≡ (nat-nonneg 2)

0<nat : ∀ {n} → 1 ℕ.≤ n → 0ℚ < natℚ n
0<nat {suc n} _ =
  QP.<-≤-trans 0<1 (subst (1ℚ ≤_) eq one≤)
  where
  eq : 1ℚ + natℚ n ≡ natℚ (suc n)
  eq = trans (QP.+-comm 1ℚ (natℚ n)) (sym (nat-suc n))
  one≤ : 1ℚ ≤ 1ℚ + natℚ n
  one≤ = QP.≤-trans (QP.≤-reflexive (sym (QP.+-identityʳ 1ℚ)))
           (QP.+-monoʳ-≤ 1ℚ (nat-nonneg n))
0<nat {zero} ()

-0≡0 : ℚ.- 0ℚ ≡ 0ℚ
-0≡0 = ε⁻¹≈ε

neg-sq : ∀ p → (ℚ.- p) * (ℚ.- p) ≡ p * p
neg-sq p = begin
  (ℚ.- p) * (ℚ.- p) ≡⟨ sym (QP.neg-distribˡ-* p (ℚ.- p)) ⟩
  ℚ.- (p * (ℚ.- p)) ≡⟨ cong ℚ.-_ (sym (QP.neg-distribʳ-* p p)) ⟩
  ℚ.- (ℚ.- (p * p)) ≡⟨ ⁻¹-involutive (p * p) ⟩
  p * p ∎

add-sub : ∀ p X Y → p + (X - Y) ≡ (X + p) - Y
add-sub p X Y = begin
  p + (X - Y) ≡⟨ QP.+-comm p (X - Y) ⟩
  (X - Y) + p ≡⟨ cong (λ z → (X - Y) + z) p≡p-0 ⟩
  (X - Y) + (p - 0ℚ) ≡⟨ sub-hom X Y p 0ℚ ⟩
  (X + p) - (Y + 0ℚ) ≡⟨ cong ((X + p) -_) (QP.+-identityʳ Y) ⟩
  (X + p) - Y ∎
  where
  p≡p-0 : p ≡ p - 0ℚ
  p≡p-0 = begin
    p ≡⟨ sym (QP.+-identityʳ p) ⟩
    p + 0ℚ ≡⟨ cong (λ z → p + z) (sym -0≡0) ⟩
    p + (ℚ.- 0ℚ) ∎

cancel-q : ∀ X Y p q → (X + (p + q)) - (Y + q) ≡ (X + p) - Y
cancel-q X Y p q = begin
  (X + (p + q)) - (Y + q)  ≡⟨ cong (λ t → t - (Y + q)) (sym (QP.+-assoc X p q)) ⟩
  ((X + p) + q) - (Y + q)  ≡⟨ sym (sub-hom (X + p) Y q q) ⟩
  ((X + p) - Y) + (q - q)  ≡⟨ cong (λ t → ((X + p) - Y) + t) (QP.+-inverseʳ q) ⟩
  ((X + p) - Y) + 0ℚ       ≡⟨ QP.+-identityʳ ((X + p) - Y) ⟩
  (X + p) - Y              ∎

-- (m − 2r)² ≥ 0 rearranges to 2·R·D ≤ m²/2.
square : ∀ m r → r ℕ.≤ m →
         two * (natℚ r * natℚ (m ∸ r)) ≤ natℚ m * (natℚ m * ½)
square m r r≤ = QP.≤-trans (QP.≤-reflexive (sym scaled))
                  (QP.≤-trans (QP.*-monoʳ-≤-nonNeg ½ {{nonNegative 0≤½}} four≤)
                              (QP.≤-reflexive (QP.*-assoc (natℚ m) (natℚ m) ½)))
  where
  M = natℚ m
  R = natℚ r
  D = natℚ (m ∸ r)
  b = natℚ (2 ℕ.* r)
  ab = M * b + M * b
  0≤½ : 0ℚ ≤ ½
  0≤½ = ℚ.*≤* (ℤ.+≤+ ℕ.z≤n)
  twice : ∀ {m' n'} → m' ℕ.≤ n' → 2 ℕ.* m' ℕ.≤ 2 ℕ.* n'
  twice = ℕP.*-monoʳ-≤ 2
  b≡ : b ≡ two * R
  b≡ = trans (nat-mul 2 r) (cong (_* R) two≡)
  twoM : natℚ (2 ℕ.* m) ≡ two * M
  twoM = trans (nat-mul 2 m) (cong (_* M) two≡)
  twoD : two * M - b ≡ two * D
  twoD = begin
    two * M - b ≡⟨ cong₂ _-_ (sym twoM) refl ⟩
    natℚ (2 ℕ.* m) - natℚ (2 ℕ.* r) ≡⟨ nat-sub (2 ℕ.* m) (2 ℕ.* r) (twice r≤) ⟩
    natℚ (2 ℕ.* m ∸ 2 ℕ.* r) ≡⟨ cong natℚ (sym (ℕP.*-distribˡ-∸ 2 m r)) ⟩
    natℚ (2 ℕ.* (m ∸ r)) ≡⟨ nat-mul 2 (m ∸ r) ⟩
    natℚ 2 * D ≡⟨ cong (_* D) two≡ ⟩
    two * D ∎
  expand : (M - b) * (M - b) ≡ (M * M + b * b) - ab
  expand = begin
    (M - b) * (M - b) ≡⟨ QP.*-distribˡ-+ (M - b) M (ℚ.- b) ⟩
    (M - b) * M + (M - b) * (ℚ.- b)
      ≡⟨ cong₂ _+_ (QP.*-distribʳ-+ M M (ℚ.- b))
                    (QP.*-distribʳ-+ (ℚ.- b) M (ℚ.- b)) ⟩
    (M * M + (ℚ.- b) * M) + (M * (ℚ.- b) + (ℚ.- b) * (ℚ.- b))
      ≡⟨ cong₂ _+_
           (cong (λ z → M * M + z) (trans (sym (QP.neg-distribˡ-* b M))
                              (cong ℚ.-_ (QP.*-comm b M))))
           (cong₂ _+_ (sym (QP.neg-distribʳ-* M b)) (neg-sq b)) ⟩
    (M * M + ℚ.- (M * b)) + (ℚ.- (M * b) + b * b) ≡⟨ gather ⟩
    (M * M + b * b) - ab ∎
    where
    gather : (M * M + ℚ.- (M * b)) + (ℚ.- (M * b) + b * b) ≡
             (M * M + b * b) - ab
    gather = begin
      (M * M + ℚ.- (M * b)) + (ℚ.- (M * b) + b * b)
        ≡⟨ QP.+-assoc (M * M) _ _ ⟩
      M * M + (ℚ.- (M * b) + (ℚ.- (M * b) + b * b))
        ≡⟨ cong (λ z → M * M + z) (sym (QP.+-assoc (ℚ.- (M * b)) _ _)) ⟩
      M * M + ((ℚ.- (M * b) + ℚ.- (M * b)) + b * b)
        ≡⟨ cong (λ t → M * M + (t + b * b))
             (sym (QP.neg-distrib-+ (M * b) (M * b))) ⟩
      M * M + (ℚ.- ab + b * b)
        ≡⟨ cong (λ z → M * M + z) (QP.+-comm (ℚ.- ab) (b * b)) ⟩
      M * M + (b * b + ℚ.- ab)
        ≡⟨ sym (QP.+-assoc (M * M) (b * b) _) ⟩
      (M * M + b * b) - ab ∎
  from-sub : ∀ x y → 0ℚ ≤ y - x → x ≤ y
  from-sub x y 0≤yx =
    QP.≤-trans (QP.≤-reflexive (sym (QP.+-identityʳ x)))
      (QP.≤-trans (QP.+-monoʳ-≤ x 0≤yx) (QP.≤-reflexive (move x y)))
    where
    move : ∀ x y → x + (y - x) ≡ y
    move x y = begin
      x + (y - x) ≡⟨ cong (λ z → x + z) (QP.+-comm y (ℚ.- x)) ⟩
      x + (ℚ.- x + y) ≡⟨ sym (QP.+-assoc x (ℚ.- x) y) ⟩
      (x - x) + y ≡⟨ cong (_+ y) (QP.+-inverseʳ x) ⟩
      0ℚ + y ≡⟨ QP.+-identityˡ y ⟩
      y ∎
  ttm : ∀ a c → a * (two * c) ≡ (c * a) + (c * a)
  ttm a c = begin
    a * (two * c)   ≡⟨ sym (QP.*-assoc a two c) ⟩
    (a * two) * c   ≡⟨ cong (λ t → t * c) (QP.*-comm a two) ⟩
    (two * a) * c   ≡⟨ QP.*-assoc two a c ⟩
    two * (a * c)   ≡⟨ trans (QP.*-distribʳ-+ (a * c) 1ℚ 1ℚ) (cong₂ _+_ (QP.*-identityˡ (a * c)) (QP.*-identityˡ (a * c))) ⟩
    (a * c) + (a * c) ≡⟨ cong₂ _+_ (QP.*-comm a c) (QP.*-comm a c) ⟩
    (c * a) + (c * a) ∎
  ab2≤ : ab ≤ M * M + b * b
  ab2≤ = from-sub ab (M * M + b * b) (subst (0ℚ ≤_) expand (sq-nonneg (M - b)))
  restore : (ab - b * b) + b * b ≡ ab
  restore = begin
    (ab - b * b) + b * b ≡⟨ QP.+-assoc ab (ℚ.- (b * b)) (b * b) ⟩
    ab + (ℚ.- (b * b) + b * b) ≡⟨ cong (λ z → ab + z) (QP.+-inverseˡ (b * b)) ⟩
    ab + 0ℚ ≡⟨ QP.+-identityʳ ab ⟩
    ab ∎
  sub-le : ab - b * b ≤ M * M
  sub-le = QP.≤-trans (QP.+-mono-≤ ab2≤ (QP.≤-refl {x = ℚ.- (b * b)}))
             (QP.≤-reflexive (trans (QP.+-assoc (M * M) (b * b) (ℚ.- (b * b)))
               (trans (cong (λ t → M * M + t) (QP.+-inverseʳ (b * b)))
                      (QP.+-identityʳ (M * M)))))
  b-split : b * (two * M - b) ≡ ab - b * b
  b-split = trans (QP.*-distribˡ-+ b (two * M) (ℚ.- b))
                  (cong₂ _+_ (ttm b M) (sym (QP.neg-distribʳ-* b b)))
  four≡ : natℚ 4 * (R * D) ≡ b * (two * D)
  four≡ = begin
    natℚ 4 * (R * D) ≡⟨ cong (_* (R * D)) (nat-mul 2 2) ⟩
    (natℚ 2 * natℚ 2) * (R * D) ≡⟨ cong (λ t → (t * t) * (R * D)) two≡ ⟩
    (two * two) * (R * D) ≡⟨ QP.*-assoc two two (R * D) ⟩
    two * (two * (R * D)) ≡⟨ cong (λ z → two * z) (sym (QP.*-assoc two R D)) ⟩
    two * ((two * R) * D) ≡⟨ cong (λ t → two * (t * D)) (sym b≡) ⟩
    two * (b * D) ≡⟨ QP.*-comm two (b * D) ⟩
    (b * D) * two ≡⟨ QP.*-assoc b D two ⟩
    b * (D * two) ≡⟨ cong (λ z → b * z) (QP.*-comm D two) ⟩
    b * (two * D) ∎
  four≤ : natℚ 4 * (R * D) ≤ M * M
  four≤ = subst (_≤ M * M) (sym (trans four≡ (cong (λ z → b * z) (sym twoD))))
            (subst (_≤ M * M) (sym b-split) sub-le)
  two-half : two * ½ ≡ 1ℚ
  two-half = refl
  scaled : (natℚ 4 * (R * D)) * ½ ≡ two * (R * D)
  scaled = begin
    (natℚ 4 * (R * D)) * ½ ≡⟨ QP.*-assoc (natℚ 4) (R * D) ½ ⟩
    natℚ 4 * ((R * D) * ½) ≡⟨ cong (λ z → natℚ 4 * z) (QP.*-comm (R * D) ½) ⟩
    natℚ 4 * (½ * (R * D)) ≡⟨ sym (QP.*-assoc (natℚ 4) ½ (R * D)) ⟩
    (natℚ 4 * ½) * (R * D) ≡⟨ cong (_* (R * D)) four-half ⟩
    two * (R * D) ∎
    where
    four-half : natℚ 4 * ½ ≡ two
    four-half = begin
      natℚ 4 * ½ ≡⟨ cong (_* ½) (nat-mul 2 2) ⟩
      (natℚ 2 * natℚ 2) * ½ ≡⟨ cong (λ t → (t * t) * ½) two≡ ⟩
      (two * two) * ½ ≡⟨ QP.*-assoc two two ½ ⟩
      two * (two * ½) ≡⟨ cong (λ z → two * z) two-half ⟩
      two * 1ℚ ≡⟨ QP.*-identityʳ two ⟩
      two ∎

half : ∀ m r A U → 1 ℕ.≤ m → r ℕ.≤ m →
       A + U ≡ natℚ r →
       natℚ r * U ≤ natℚ (m ∸ r) * A →
       two * U ≤ natℚ m * ½
half m r A U m≥ r≤ AU pair =
  QP.*-cancelˡ-≤-pos M {{positive (0<nat m≥)}}
    (QP.≤-trans (QP.≤-reflexive ring1)
      (QP.≤-trans (QP.*-monoˡ-≤-nonNeg two {{nonNegative 0≤two}} MU≤)
                  (square m r r≤)))
  where
  M = natℚ m
  R = natℚ r
  D = natℚ (m ∸ r)
  RD : R + D ≡ M
  RD = begin
    R + D ≡⟨ sym (nat-add r (m ∸ r)) ⟩
    natℚ (r ℕ.+ (m ∸ r))
      ≡⟨ cong natℚ (trans (ℕP.+-comm r (m ∸ r)) (ℕP.m∸n+n≡m r≤)) ⟩
    M ∎
  ring1 : M * (two * U) ≡ two * (M * U)
  ring1 = trans (sym (QP.*-assoc M two U))
            (trans (cong (λ t → t * U) (QP.*-comm M two)) (QP.*-assoc two M U))
  eM : M * U ≡ R * U + D * U
  eM = trans (cong (λ t → t * U) (sym RD)) (QP.*-distribʳ-+ U R D)
  eR : D * A + D * U ≡ R * D
  eR = trans (sym (QP.*-distribˡ-+ D A U))
         (trans (cong (λ z → D * z) AU) (QP.*-comm D R))
  MU≤ : M * U ≤ R * D
  MU≤ = QP.≤-trans (QP.≤-reflexive eM)
          (QP.≤-trans (QP.+-monoˡ-≤ (D * U) pair) (QP.≤-reflexive eR))
data Diff : List Ix → Set where
  d[] : Diff []
  d∷  : ∀ {i f xs} → All (λ e → ¬ i ≡ proj₁ e) xs → Diff xs → Diff ((i , f) ∷ xs)

loIx : ∀ i fs → All (λ e → i ℕ.≤ proj₁ e) (enum i fs)
loIx i [] = []ₐ
loIx i (f ∷ fs) = ℕP.≤-refl ∷ₐ All.map (λ p → ℕP.≤-trans (ℕP.n≤1+n i) p) (loIx (suc i) fs)
  where open import Data.List.Relation.Unary.All using (map)

enum-diff : ∀ i fs → Diff (enum i fs)
enum-diff i [] = d[]
enum-diff i (f ∷ fs) = d∷ (apart (loIx (suc i) fs)) (enum-diff (suc i) fs)
  where
  apart : ∀ {xs} → All (λ e → suc i ℕ.≤ proj₁ e) xs → All (λ e → ¬ i ≡ proj₁ e) xs
  apart []ₐ = []ₐ
  apart (p ∷ₐ ps) = (λ eq → 1+n≰n (subst (λ t → suc i ℕ.≤ t) (sym eq) p)) ∷ₐ apart ps

sym¬ : ∀ {i j : ℕ} → ¬ i ≡ j → ¬ j ≡ i
sym¬ ¬eq eq = ¬eq (sym eq)

diff-drop : ∀ {e xs} → Diff xs → (m : Any≡ e xs) →
            All (λ e' → ¬ proj₁ e ≡ proj₁ e') (drop m) × Diff (drop m)
diff-drop (d∷ ne d) here = ne , d
diff-drop (d∷ ne d) (there m) =
  let ne' , d' = diff-drop d m
  in (sym¬ (all-any ne m) ∷ₐ ne') , d∷ (all-drop m ne) d'

sel-diff : ∀ r xs le → Diff xs → Diff (Cut.sel (cut r xs le))
sel-diff zero xs le d = d[]
sel-diff (suc r) (x ∷ ys) le d =
  let mem = best-mem x ys
      ne , drest = diff-drop d mem
      r≤r = subst (r ℕ.≤_) (sym (drop-len (x ∷ ys) mem)) (ℕ.s≤s⁻¹ le)
      ih = cut r (drop mem) r≤r
  in d∷ (Cut.taken ih ne) (sel-diff r (drop mem) r≤r drest)
sel-diff (suc _) [] () _

lookupF : ∀ fs i → i ℕ.< length fs → ℚ
lookupF (f ∷ _) zero _ = f
lookupF (_ ∷ fs) (suc i) (ℕ.s≤s lt) = lookupF fs i lt
lookupF [] _ ()

Match : List ℚ → Ix → Set
Match fs (i , f) = Σ (i ℕ.< length fs) (λ lt → lookupF fs i lt ≡ f)

enum-suc : ∀ i fs → enum (suc i) fs ≡ map (λ (j , g) → (suc j , g)) (enum i fs)
enum-suc i [] = refl
enum-suc i (f ∷ fs) = cong ((suc i , f) ∷_) (enum-suc (suc i) fs)

liftM : ∀ {f fs i g} → Match fs (i , g) → Match (f ∷ fs) (suc i , g)
liftM {f} {fs} {i} {g} (lt , eq) = ℕ.s≤s lt , eq

map-lift : ∀ {f fs} {is : List Ix} → All (Match fs) is →
           All (Match (f ∷ fs)) (map (λ (j , g) → (suc j , g)) is)
map-lift []ₐ = []ₐ
map-lift ((lt , eq) ∷ₐ rest) = liftM (lt , eq) ∷ₐ map-lift rest

all-match : ∀ fs → All (Match fs) (enum 0 fs)
all-match [] = []ₐ
all-match (f ∷ fs) =
  (ℕ.s≤s ℕ.z≤n , refl) ∷ₐ
  subst (All (Match (f ∷ fs))) (sym (enum-suc 0 fs)) (map-lift (all-match fs))

find0 : ∀ is → Dec (∃ λ f → Any≡ (zero , f) is)
find0 [] = no (λ ())
find0 ((zero , f) ∷ _) = yes (f , here)
find0 ((suc _ , _) ∷ xs) with find0 xs
... | yes (g , m) = yes (g , there m)
... | no ¬p = no (λ { (g , there m) → ¬p (g , m) })

shift : List Ix → List Ix
shift [] = []
shift ((zero , _) ∷ xs) = shift xs
shift ((suc i , f) ∷ xs) = (i , f) ∷ shift xs

go : List Entry → List Ix → List ℕ
go [] _ = []
go ((a , _ , _) ∷ es) is with find0 is
... | yes _ = suc a ∷ go es (shift is)
... | no  _ = a ∷ go es (shift is)

nil-is : ∀ {is} → All (Match []) is → is ≡ []
nil-is []ₐ = refl
nil-is ((lt , _) ∷ₐ _) = ⊥-elim (bad lt)
  where
  bad : ∀ {n} → n ℕ.< 0 → ⊥
  bad ()

shift-match : ∀ {f fs} is → All (Match (f ∷ fs)) is → All (Match fs) (shift is)
shift-match [] []ₐ = []ₐ
shift-match ((zero , _) ∷ xs) (_ ∷ₐ rest) = shift-match xs rest
shift-match ((suc i , g) ∷ xs) ((ℕ.s≤s lt , eq) ∷ₐ rest) =
  (lt , eq) ∷ₐ shift-match xs rest

agree : ∀ {f fs g} is → Any≡ (zero , g) is → All (Match (f ∷ fs)) is → g ≡ f
agree ((zero , _) ∷ _) here (( _ , eq) ∷ₐ _) = sym eq
agree (_ ∷ xs) (there m) (_ ∷ₐ rest) = agree xs m rest

no-there : ∀ {i f xs g} → (∀ h → ¬ Any≡ (zero , h) xs) →
           ¬ Any≡ (zero , g) ((suc i , f) ∷ xs)
no-there ¬p (there m) = ¬p _ m

map¬ : ∀ {i} xs → All (λ e → ¬ suc i ≡ proj₁ e) xs →
       All (λ e → ¬ i ≡ proj₁ e) (shift xs)
map¬ [] []ₐ = []ₐ
map¬ ((zero , _) ∷ xs) (_ ∷ₐ rest) = map¬ xs rest
map¬ ((suc j , _) ∷ xs) (¬eq ∷ₐ rest) = (λ eq → ¬eq (cong suc eq)) ∷ₐ map¬ xs rest

shift-diff : ∀ is → Diff is → Diff (shift is)
shift-diff [] d[] = d[]
shift-diff ((zero , _) ∷ xs) (d∷ _ d) = shift-diff xs d
shift-diff ((suc i , _) ∷ xs) (d∷ ne d) = d∷ (map¬ xs ne) (shift-diff xs d)

zeros : List Ix → ℕ
zeros [] = 0
zeros ((zero , _) ∷ xs) = suc (zeros xs)
zeros ((suc _ , _) ∷ xs) = zeros xs

zeros-none : ∀ xs → All (λ e → ¬ zero ≡ proj₁ e) xs → zeros xs ≡ 0
zeros-none [] []ₐ = refl
zeros-none ((suc _ , _) ∷ xs) (_ ∷ₐ rest) = zeros-none xs rest
zeros-none ((zero , _) ∷ _) (¬eq ∷ₐ _) = ⊥-elim (¬eq refl)

zeros-yes : ∀ {f} is → Diff is → Any≡ (zero , f) is → zeros is ≡ 1
zeros-yes ((zero , _) ∷ xs) (d∷ ne d) here =
  cong suc (zeros-none xs ne)
zeros-yes ((suc _ , _) ∷ xs) (d∷ _ d) (there m) = zeros-yes xs d m
zeros-yes ((zero , _) ∷ _) (d∷ ne _) (there m) = ⊥-elim (all-any ne m refl)

shift-len : ∀ is → Diff is → length (shift is) ℕ.+ zeros is ≡ length is
shift-len [] d[] = refl
shift-len ((zero , _) ∷ xs) (d∷ ne d) = begin
  length (shift xs) ℕ.+ suc (zeros xs)
    ≡⟨ ℕP.+-suc (length (shift xs)) (zeros xs) ⟩
  suc (length (shift xs) ℕ.+ zeros xs)
    ≡⟨ cong suc (shift-len xs d) ⟩
  suc (length xs) ∎
shift-len ((suc _ , _) ∷ xs) (d∷ _ d) =
  cong suc (shift-len xs d)

sum0 : List Ix → ℚ
sum0 [] = 0ℚ
sum0 ((zero , f) ∷ xs) = f + sum0 xs
sum0 ((suc _ , _) ∷ xs) = sum0 xs

sum0-none : ∀ is → (∀ f → ¬ Any≡ (zero , f) is) → sum0 is ≡ 0ℚ
sum0-none [] _ = refl
sum0-none ((suc _ , _) ∷ xs) ¬p = sum0-none xs (λ f m → ¬p f (there m))
sum0-none ((zero , _) ∷ _) ¬p = ⊥-elim (¬p _ here)

sum0-yes : ∀ {f} is → Diff is → Any≡ (zero , f) is → sum0 is ≡ f
sum0-yes {f} ((zero , _) ∷ xs) (d∷ ne _) here =
  trans (cong (λ z → f + z) (sum0-none xs (λ g m → all-any ne m refl)))
        (QP.+-identityʳ f)
sum0-yes ((suc _ , _) ∷ xs) (d∷ _ d) (there m) = sum0-yes xs d m
sum0-yes ((zero , _) ∷ _) (d∷ ne _) (there m) = ⊥-elim (all-any ne m refl)

shift-sum : ∀ is → fsum is ≡ sum0 is + fsum (shift is)
shift-sum [] = sym (QP.+-identityˡ 0ℚ)
shift-sum ((zero , f) ∷ xs) = begin
  f + fsum xs ≡⟨ cong (λ z → f + z) (shift-sum xs) ⟩
  f + (sum0 xs + fsum (shift xs)) ≡⟨ sym (QP.+-assoc f _ _) ⟩
  (f + sum0 xs) + fsum (shift xs) ∎
shift-sum ((suc i , f) ∷ xs) = begin
  f + fsum xs ≡⟨ cong (λ z → f + z) (shift-sum xs) ⟩
  f + (sum0 xs + fsum (shift xs)) ≡⟨ sym (QP.+-assoc f _ _) ⟩
  (f + sum0 xs) + fsum (shift xs) ≡⟨ cong (λ z → z + fsum (shift xs)) (QP.+-comm f (sum0 xs)) ⟩
  (sum0 xs + f) + fsum (shift xs) ≡⟨ QP.+-assoc (sum0 xs) f (fsum (shift xs)) ⟩
  sum0 xs + (f + fsum (shift xs)) ∎

zeros-no : ∀ is → (∀ f → ¬ Any≡ (zero , f) is) → zeros is ≡ 0
zeros-no [] _ = refl
zeros-no ((suc _ , _) ∷ xs) ¬p = zeros-no xs (λ f m → ¬p f (there m))
zeros-no ((zero , _) ∷ _) ¬p = ⊥-elim (¬p _ here)

len-yes : ∀ {f} is → Diff is → Any≡ (zero , f) is →
          suc (length (shift is)) ≡ length is
len-yes is d mem = begin
  suc (length (shift is)) ≡⟨ cong suc (sym (ℕP.+-identityʳ (length (shift is)))) ⟩
  suc (length (shift is) ℕ.+ 0) ≡⟨ sym (ℕP.+-suc (length (shift is)) 0) ⟩
  length (shift is) ℕ.+ suc 0 ≡⟨ cong (λ z → length (shift is) ℕ.+ z) (sym (zeros-yes is d mem)) ⟩
  length (shift is) ℕ.+ zeros is ≡⟨ shift-len is d ⟩
  length is ∎

len-no : ∀ is → Diff is → (∀ f → ¬ Any≡ (zero , f) is) →
         length (shift is) ≡ length is
len-no is d ¬p = begin
  length (shift is) ≡⟨ sym (ℕP.+-identityʳ _) ⟩
  length (shift is) ℕ.+ 0 ≡⟨ cong (λ z → length (shift is) ℕ.+ z) (sym (zeros-no is ¬p)) ⟩
  length (shift is) ℕ.+ zeros is ≡⟨ shift-len is d ⟩
  length is ∎

go-sum : ∀ es is → Diff is → All (Match (map fOf es)) is →
         sumℕ (go es is) ≡ sumℕ (map aOf es) ℕ.+ length is
go-sum [] is _ m rewrite nil-is m = refl
go-sum ((a , p , f) ∷ es) is d mt with find0 is
... | yes (g , mem) = begin
  suc a ℕ.+ sumℕ (go es (shift is))
    ≡⟨ cong (λ z → suc a ℕ.+ z) (go-sum es (shift is) (shift-diff is d) (shift-match is mt)) ⟩
  suc a ℕ.+ (sf ℕ.+ length (shift is))
    ≡⟨ sym (ℕP.+-assoc (suc a) sf (length (shift is))) ⟩
  (suc a ℕ.+ sf) ℕ.+ length (shift is)
    ≡⟨⟩
  suc ((a ℕ.+ sf) ℕ.+ length (shift is))
    ≡⟨ sym (ℕP.+-suc (a ℕ.+ sf) (length (shift is))) ⟩
  (a ℕ.+ sf) ℕ.+ suc (length (shift is))
    ≡⟨ cong (λ z → (a ℕ.+ sf) ℕ.+ z) (len-yes is d mem) ⟩
  (a ℕ.+ sf) ℕ.+ length is ∎
  where sf = sumℕ (map aOf es)
... | no ¬p = begin
  a ℕ.+ sumℕ (go es (shift is))
    ≡⟨ cong (λ z → a ℕ.+ z) (go-sum es (shift is) (shift-diff is d) (shift-match is mt)) ⟩
  a ℕ.+ (sf ℕ.+ length (shift is))
    ≡⟨ sym (ℕP.+-assoc a sf _) ⟩
  (a ℕ.+ sf) ℕ.+ length (shift is)
    ≡⟨ cong (λ z → (a ℕ.+ sf) ℕ.+ z) (len-no is d (λ f m → ¬p (f , m))) ⟩
  (a ℕ.+ sf) ℕ.+ length is ∎
  where sf = sumℕ (map aOf es)

length-map : ∀ {a} {A : Set a} {b} {B : Set b} (h : A → B) xs →
             length (map h xs) ≡ length xs
length-map h [] = refl
length-map h (_ ∷ xs) = cong suc (length-map h xs)

decide≤ : ∀ m n → m ℕ.≤ n → m ℕ.≤ n
decide≤ m n le with m ≤? n
... | yes p = p
... | no ¬p = ⊥-elim (¬p le)

bounds< : ∀ {xs} → All (λ f → 0ℚ ≤ f × f < 1ℚ) xs → All (_< 1ℚ) xs
bounds< []ₐ = []ₐ
bounds< ((_ , f<) ∷ₐ rest) = f< ∷ₐ bounds< rest

budget≤len : ∀ K ps nn Σp →
             budgetOf K ps nn ℕ.≤ length (enum 0 (map fOf (entries K ps nn)))
budget≤len K ps nn Σp =
  decide≤ _ _ (subst (budgetOf K ps nn ℕ.≤_) (sym (enum-len 0 fs))
    (ℕP.≤-trans (nat-≤-reflect _ _ frac≤)
      (ℕP.≤-reflexive (sym (trans (length-map fOf es) (entries-len K ps nn))))))
  where
  es = entries K ps nn
  fs = map fOf es
  frac≤ : natℚ (budgetOf K ps nn) ≤ natℚ (length ps)
  frac≤ =
    QP.≤-trans (QP.≤-reflexive (sym (frac-sum K ps nn Σp)))
      (QP.≤-trans (sum-<1 fs (bounds< (f-bounds K ps nn)))
        (QP.≤-reflexive (cong natℚ
          (trans (length-map fOf es) (entries-len K ps nn)))))

sharp : ∀ K ps nn → sumℚ ps ≡ 1ℚ → List ℕ
sharp K ps nn Σp =
  go (entries K ps nn) (Cut.sel (cut (budgetOf K ps nn) (enum 0 (map fOf (entries K ps nn)))
                                     (budget≤len K ps nn Σp)))

sharp-sum : ∀ K ps nn Σp → sumℕ (sharp K ps nn Σp) ≡ K
sharp-sum K ps nn Σp = begin
  sumℕ (go es (Cut.sel c))
    ≡⟨ go-sum es (Cut.sel c) (sel-diff r (enum 0 fs) le (enum-diff 0 fs))
              (Cut.taken c (all-match fs)) ⟩
  sumℕ (map aOf es) ℕ.+ length (Cut.sel c)
    ≡⟨ cong (λ z → sumℕ (map aOf es) ℕ.+ z) (Cut.len≡ c) ⟩
  sumℕ (map aOf es) ℕ.+ r
    ≡⟨ trans (ℕP.+-comm (sumℕ (map aOf es)) r) (ℕP.m∸n+n≡m (floors-≤K K ps nn Σp)) ⟩
  K ∎
  where
  es = entries K ps nn
  fs = map fOf es
  r = budgetOf K ps nn
  le = budget≤len K ps nn Σp
  c = cut r (enum 0 fs) le

ex-ps : List ℚ
ex-ps = 0ℚ ∷ ½ ∷ ((+ 1) / 3) ∷ ((+ 1) / 6) ∷ []

ex-nn : All (0ℚ ≤_) ex-ps
ex-nn = ℚ.*≤* (ℤ.+≤+ ℕ.z≤n) ∷ₐ ℚ.*≤* (ℤ.+≤+ ℕ.z≤n) ∷ₐ ℚ.*≤* (ℤ.+≤+ ℕ.z≤n) ∷ₐ ℚ.*≤* (ℤ.+≤+ ℕ.z≤n) ∷ₐ []ₐ

ex-Σ : sumℚ ex-ps ≡ 1ℚ
ex-Σ = refl

ex : sharp 5 ex-ps ex-nn ex-Σ ≡ 0 ∷ 2 ∷ 2 ∷ 1 ∷ []
ex = refl

sumF : List Entry → ℚ
sumF [] = 0ℚ
sumF (e ∷ es) = fOf e + sumF es

sumF≡ : ∀ es → sumF es ≡ sumℚ (map fOf es)
sumF≡ [] = refl
sumF≡ (e ∷ es) = cong (λ z → fOf e + z) (sumF≡ es)

abs-keep : ∀ K a p f → f ≡ natℚ K * p - natℚ a → 0ℚ ≤ f →
           errAt (natℚ K * p) a ≡ f
abs-keep K a p f eq 0≤f = begin
  ∣ natℚ K * p - natℚ a ∣ ≡⟨ cong ∣_∣ (sym eq) ⟩
  ∣ f ∣ ≡⟨ QP.0≤p⇒∣p∣≡p 0≤f ⟩
  f ∎

abs-up : ∀ K a p f → f ≡ natℚ K * p - natℚ a → f < 1ℚ →
         errAt (natℚ K * p) (suc a) ≡ 1ℚ - f
abs-up K a p f eq f<1 = begin
  ∣ natℚ K * p - natℚ (suc a) ∣
    ≡⟨ cong ∣_∣ (shift1 a (natℚ K * p)) ⟩
  ∣ (natℚ K * p - natℚ a) - 1ℚ ∣
    ≡⟨ cong (λ t → ∣ t - 1ℚ ∣) (sym eq) ⟩
  ∣ f - 1ℚ ∣
    ≡⟨ cong ∣_∣ (f-minus-1 f) ⟩
  ∣ ℚ.- (1ℚ - f) ∣
    ≡⟨ QP.∣-p∣≡∣p∣ (1ℚ - f) ⟩
  ∣ 1ℚ - f ∣
    ≡⟨ QP.0≤p⇒∣p∣≡p (QP.<⇒≤ (0<1-f f<1)) ⟩
  1ℚ - f ∎

-- (a + b) + (c + d) = (a + c) + (b + d).
swap4 : ∀ a b c d → (a + b) + (c + d) ≡ (a + c) + (b + d)
swap4 a b c d = begin
  (a + b) + (c + d)  ≡⟨ QP.+-assoc a b (c + d) ⟩
  a + (b + (c + d))  ≡⟨ cong (λ t → a + t) (sym (QP.+-assoc b c d)) ⟩
  a + ((b + c) + d)  ≡⟨ cong (λ t → a + (t + d)) (QP.+-comm b c) ⟩
  a + ((c + b) + d)  ≡⟨ cong (λ t → a + t) (QP.+-assoc c b d) ⟩
  a + (c + (b + d))  ≡⟨ sym (QP.+-assoc a c (b + d)) ⟩
  (a + c) + (b + d)  ∎

-- Bumping replaces f by 1 − f and moves one unit from the selected sum.
bump : ∀ f X n A →
       (1ℚ - f) + ((X + natℚ n) - (A + A)) ≡
       ((f + X) + (natℚ n + 1ℚ)) - ((f + A) + (f + A))
bump f X n A = begin
  (1ℚ - f) + ((X + natℚ n) - (A + A))
    ≡⟨ add-sub (1ℚ - f) (X + natℚ n) (A + A) ⟩
  ((X + natℚ n) + (1ℚ - f)) - (A + A)
    ≡⟨ cong (λ t → t - (A + A)) (plus-one-f (X + natℚ n)) ⟩
  ((X + natℚ n + 1ℚ) - f) - (A + A)
    ≡⟨ sym (move (X + natℚ n + 1ℚ)) ⟩
  ((X + natℚ n + 1ℚ) + f) - ((f + f) + (A + A))
    ≡⟨ cong₂ _-_ (trans (QP.+-comm (X + natℚ n + 1ℚ) f) reassoc) (swap4 f f A A) ⟩
  ((f + X) + (natℚ n + 1ℚ)) - ((f + A) + (f + A)) ∎
  where
  plus-one-f : ∀ a → a + (1ℚ - f) ≡ (a + 1ℚ) - f
  plus-one-f a = begin
    a + (1ℚ + ℚ.- f) ≡⟨ sym (QP.+-assoc a 1ℚ (ℚ.- f)) ⟩
    (a + 1ℚ) - f ∎
  move : ∀ Z → (Z + f) - ((f + f) + (A + A)) ≡ (Z - f) - (A + A)
  move Z = begin
    (Z + f) - ((f + f) + (A + A))
      ≡⟨ cong (λ t → t - ((f + f) + (A + A))) (sym (join Z)) ⟩
    ((Z - f) + (f + f)) - ((f + f) + (A + A))
      ≡⟨ cong (λ t → ((Z - f) + t) - ((f + f) + (A + A)))
            (sym (QP.+-identityˡ (f + f))) ⟩
    ((Z - f) + (0ℚ + (f + f))) - ((f + f) + (A + A))
      ≡⟨ cong (λ t → ((Z - f) + (0ℚ + (f + f))) - t)
            (QP.+-comm (f + f) (A + A)) ⟩
    ((Z - f) + (0ℚ + (f + f))) - ((A + A) + (f + f))
      ≡⟨ cancel-q (Z - f) (A + A) 0ℚ (f + f) ⟩
    ((Z - f) + 0ℚ) - (A + A)
      ≡⟨ cong (λ t → t - (A + A)) (QP.+-identityʳ (Z - f)) ⟩
    (Z - f) - (A + A) ∎
    where
    join : ∀ Z → (Z - f) + (f + f) ≡ Z + f
    join Z = begin
      (Z + ℚ.- f) + (f + f) ≡⟨ QP.+-assoc Z (ℚ.- f) (f + f) ⟩
      Z + (ℚ.- f + (f + f)) ≡⟨ cong (λ t → Z + t) (sym (QP.+-assoc (ℚ.- f) f f)) ⟩
      Z + ((ℚ.- f + f) + f) ≡⟨ cong (λ t → Z + (t + f)) (QP.+-inverseˡ f) ⟩
      Z + (0ℚ + f) ≡⟨ cong (λ t → Z + t) (QP.+-identityˡ f) ⟩
      Z + f ∎
  reassoc : f + (X + natℚ n + 1ℚ) ≡ (f + X) + (natℚ n + 1ℚ)
  reassoc = begin
    f + (X + natℚ n + 1ℚ)
      ≡⟨ cong (λ t → f + t) (QP.+-assoc X (natℚ n) 1ℚ) ⟩
    f + (X + (natℚ n + 1ℚ))
      ≡⟨ sym (QP.+-assoc f X (natℚ n + 1ℚ)) ⟩
    (f + X) + (natℚ n + 1ℚ) ∎

stay : ∀ f X n A →
       f + ((X + natℚ n) - (A + A)) ≡
       ((f + X) + natℚ n) - (A + A)
stay f X n A = begin
  f + ((X + natℚ n) - (A + A))
    ≡⟨ add-sub f (X + natℚ n) (A + A) ⟩
  ((X + natℚ n) + f) - (A + A)
    ≡⟨ cong (λ t → t - (A + A)) (QP.+-comm (X + natℚ n) f) ⟩
  (f + (X + natℚ n)) - (A + A)
    ≡⟨ cong (λ t → t - (A + A)) (sym (QP.+-assoc f X (natℚ n))) ⟩
  ((f + X) + natℚ n) - (A + A) ∎

go-abs : ∀ K es is → Diff is → All (Match (map fOf es)) is →
         All (λ e → fOf e ≡ natℚ K * pOf e - natℚ (aOf e)
                  × 0ℚ ≤ fOf e × fOf e < 1ℚ) es →
         sumℚ (errList K (go es is) es) ≡
         (sumF es + natℚ (length is)) - (fsum is + fsum is)
go-abs K [] is d mt _ rewrite nil-is mt = begin
  0ℚ ≡⟨ sym (QP.+-inverseʳ 0ℚ) ⟩
  0ℚ - 0ℚ ≡⟨ cong (λ t → t - (0ℚ + 0ℚ)) (sym (QP.+-identityˡ (natℚ 0))) ⟩
  (0ℚ + natℚ 0) - (0ℚ + 0ℚ) ∎
go-abs K ((a , p , f) ∷ es) is d mt ((eq , 0≤f , f<1) ∷ₐ rest) with find0 is
... | yes (g , mem) =
  let A = fsum (shift is)
      L = length (shift is)
      g≡f = agree is mem mt
      sel≡ = begin
        fsum is ≡⟨ shift-sum is ⟩
        sum0 is + A ≡⟨ cong (λ t → t + A) (sum0-yes is d mem) ⟩
        g + A ≡⟨ cong (λ t → t + A) g≡f ⟩
        f + A ∎
      len≡ = begin
        natℚ L + 1ℚ ≡⟨ sym (nat-suc L) ⟩
        natℚ (suc L) ≡⟨ cong natℚ (len-yes is d mem) ⟩
        natℚ (length is) ∎
  in begin
    errAt (natℚ K * p) (suc a) + sumℚ (errList K (go es (shift is)) es)
      ≡⟨ cong₂ _+_ (abs-up K a p f eq f<1)
           (go-abs K es (shift is) (shift-diff is d) (shift-match is mt) rest) ⟩
    (1ℚ - f) + ((sumF es + natℚ L) - (A + A))
      ≡⟨ bump f (sumF es) L A ⟩
    ((f + sumF es) + (natℚ L + 1ℚ)) - ((f + A) + (f + A))
      ≡⟨ cong₂ _-_ (cong (λ t → (f + sumF es) + t) len≡)
            (cong₂ _+_ (sym sel≡) (sym sel≡)) ⟩
    (sumF ((a , p , f) ∷ es) + natℚ (length is)) - (fsum is + fsum is) ∎
... | no ¬p =
  let A = fsum (shift is)
      L = length (shift is)
      sel≡ = begin
        fsum is ≡⟨ shift-sum is ⟩
        sum0 is + A ≡⟨ cong (λ t → t + A) (sum0-none is (λ f m → ¬p (f , m))) ⟩
        0ℚ + A ≡⟨ QP.+-identityˡ A ⟩
        A ∎
      len≡ = cong natℚ (len-no is d (λ f m → ¬p (f , m)))
  in begin
    errAt (natℚ K * p) a + sumℚ (errList K (go es (shift is)) es)
      ≡⟨ cong₂ _+_ (abs-keep K a p f eq 0≤f)
           (go-abs K es (shift is) (shift-diff is d) (shift-match is mt) rest) ⟩
    f + ((sumF es + natℚ L) - (A + A))
      ≡⟨ stay f (sumF es) L A ⟩
    ((f + sumF es) + natℚ L) - (A + A)
      ≡⟨ cong₂ _-_ (cong (λ t → (f + sumF es) + t) len≡) (cong₂ _+_ (sym sel≡) (sym sel≡)) ⟩
    (sumF ((a , p , f) ∷ es) + natℚ (length is)) - (fsum is + fsum is) ∎

two* : ∀ q → two * q ≡ q + q
two* q = begin
  (1ℚ + 1ℚ) * q ≡⟨ QP.*-distribʳ-+ q 1ℚ 1ℚ ⟩
  1ℚ * q + 1ℚ * q ≡⟨ cong₂ _+_ (QP.*-identityˡ q) (QP.*-identityˡ q) ⟩
  q + q ∎

sub-right : ∀ a u r → a + u ≡ r → u ≡ r - a
sub-right a u r eq = begin
  u ≡⟨ sym (QP.+-identityˡ u) ⟩
  0ℚ + u ≡⟨ cong (λ t → t + u) (sym (QP.+-inverseʳ a)) ⟩
  (a - a) + u ≡⟨ QP.+-assoc a (ℚ.- a) u ⟩
  a + (ℚ.- a + u) ≡⟨ cong (λ t → a + t) (QP.+-comm (ℚ.- a) u) ⟩
  a + (u + ℚ.- a) ≡⟨ sym (QP.+-assoc a u (ℚ.- a)) ⟩
  (a + u) - a ≡⟨ cong (λ t → t - a) eq ⟩
  r - a ∎

len≥1 : ∀ {ps} → sumℚ ps ≡ 1ℚ → 1 ℕ.≤ length ps
len≥1 {[]} eq = ⊥-elim (QP.1≢0 (sym eq))
len≥1 {_ ∷ _} _ = ℕ.s≤s ℕ.z≤n

-- Σ |Kpᵢ − kᵢ| = 2 (r − A), and (m − r) A ≥ r (r − A) gives ≤ m / 2.
sharp-err : ∀ K ps nn Σp →
            let ks = sharp K ps nn Σp
                r  = budgetOf K ps nn
                c  = cut r (enum 0 (map fOf (entries K ps nn)))
                         (budget≤len K ps nn Σp)
                A  = fsum (Cut.sel c)
            in sumℚ (errList K ks (entries K ps nn)) ≡ two * (natℚ r - A)
             × sumℚ (errList K ks (entries K ps nn)) ≤ natℚ (length ps) * ½
sharp-err K ps nn Σp = eq , bound
  where
  es = entries K ps nn
  fs = map fOf es
  r = budgetOf K ps nn
  le = budget≤len K ps nn Σp
  c = cut r (enum 0 fs) le
  A = fsum (Cut.sel c)
  U = fsum (Cut.uns c)
  m = length ps
  open Cut
  sumAU : A + U ≡ natℚ r
  sumAU = begin
    A + U ≡⟨ sum≡ c ⟩
    fsum (enum 0 fs) ≡⟨ enum-sum 0 fs ⟩
    sumℚ fs ≡⟨ frac-sum K ps nn Σp ⟩
    natℚ r ∎
  U≡ : U ≡ natℚ r - A
  U≡ = sub-right A U (natℚ r) sumAU
  err≡ : sumℚ (errList K (go es (sel c)) es) ≡
         (sumF es + natℚ (length (sel c))) - (A + A)
  err≡ = go-abs K es (sel c)
           (sel-diff r (enum 0 fs) le (enum-diff 0 fs))
           (taken c (all-match fs))
           (entry-spec K ps nn)
  both : (natℚ r + natℚ r) - (A + A) ≡ two * (natℚ r - A)
  both = begin
    (natℚ r + natℚ r) - (A + A)
      ≡⟨ sym (sub-hom (natℚ r) A (natℚ r) A) ⟩
    (natℚ r - A) + (natℚ r - A)
      ≡⟨ sym (two* (natℚ r - A)) ⟩
    two * (natℚ r - A) ∎
  len-sel : length (sel c) ≡ r
  len-sel = len≡ c
  sumF-r : sumF es ≡ natℚ r
  sumF-r = trans (sumF≡ es) (trans (sym (enum-sum 0 fs)) (trans (sym (sum≡ c)) sumAU))
  eq : sumℚ (errList K (sharp K ps nn Σp) es) ≡ two * (natℚ r - A)
  eq = begin
    sumℚ (errList K (go es (sel c)) es)
      ≡⟨ err≡ ⟩
    (sumF es + natℚ (length (sel c))) - (A + A)
      ≡⟨ cong₂ _-_ (cong₂ _+_ sumF-r (cong natℚ len-sel)) refl ⟩
    (natℚ r + natℚ r) - (A + A)
      ≡⟨ both ⟩
    two * (natℚ r - A) ∎
  m≡ : length (enum 0 fs) ≡ m
  m≡ = trans (enum-len 0 fs) (trans (length-map fOf es) (entries-len K ps nn))
  lu≡ : length (uns c) ≡ m ∸ r
  lu≡ = begin
    length (uns c) ≡⟨ sym (ℕP.m+n∸m≡n r (length (uns c))) ⟩
    r ℕ.+ length (uns c) ∸ r
      ≡⟨ cong (λ t → t ∸ r) (trans (cong (λ t → t ℕ.+ length (uns c)) (sym len-sel)) (add≡ c)) ⟩
    length (enum 0 fs) ∸ r
      ≡⟨ cong (λ t → t ∸ r) m≡ ⟩
    m ∸ r ∎
  r≤m : r ℕ.≤ m
  r≤m = subst (r ℕ.≤_) m≡ le
  pair : natℚ r * U ≤ natℚ (m ∸ r) * A
  pair = subst₂ _≤_
           (cong (λ t → natℚ t * U) len-sel)
           (cong (λ t → natℚ t * A) lu≡)
           (pair-≤ (sel c) (uns c) (dominated c))
  bound : sumℚ (errList K (sharp K ps nn Σp) es) ≤ natℚ m * ½
  bound = subst (_≤ natℚ m * ½) (sym (trans eq (cong (two *_) (sym U≡))))
            (half m r A U (len≥1 {ps} Σp) r≤m sumAU pair)
