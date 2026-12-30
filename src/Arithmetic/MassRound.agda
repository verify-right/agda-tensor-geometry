{-# OPTIONS --safe --without-K #-}
-- Exact-mass rounding by a single left-to-right scan.
--
-- For a natural scale K and rationals pᵢ ≥ 0 with Σ pᵢ = 1, write
-- qᵢ = natℚ K * pᵢ, aᵢ = ⌊qᵢ⌋ and fᵢ = qᵢ − aᵢ. Then 0 ≤ fᵢ < 1,
-- Σ aᵢ ≤ K and the budget r = K − Σ aᵢ equals Σ fᵢ. Scanning from the
-- left and adding one at a positive fraction while the budget remains
-- positive spends that budget on exactly r positive places. The result
-- k satisfies Σ kᵢ = K, each kᵢ is ⌊qᵢ⌋ or ⌊qᵢ⌋ + 1, and |qᵢ − kᵢ| < 1,
-- so the total absolute error is at most the length. The zero scale
-- returns zeros.
--
-- Fractional parts are Arithmetic.FloorScale.scale-rem-nonneg and
-- scale-rem-lt1. A negative floor of a nonnegative rational contradicts
-- Arithmetic.FloorBound.floor-gap. The cast ι (+ n) = natℚ n uses
-- Arithmetic.IntegerRational.+-homo with Arithmetic.NatRational.nat-zero
-- and nat-suc. Σ aᵢ ≤ K is reflected by
-- Arithmetic.IntegerRational.reflect-≤, and the sum of the casts is
-- Arithmetic.NatList.sum-hom.
--
-- Largest remainders are Arithmetic.MassRoundSharp. The length bound
-- is the scan budget E of Arithmetic.PositiveAverage.

module Arithmetic.MassRound where

open import Data.Empty using (⊥-elim)
open import Function.Base using (_∘_)
open import Data.Integer.Base as ℤ using (+_; -[1+_])
import Data.Integer.Properties as ℤP
open import Data.List.Base using (List; []; _∷_; map; length; foldr)
open import Data.List.Relation.Unary.All
  using (All) renaming ([] to []ₐ; _∷_ to _∷ₐ_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _∸_)
import Data.Nat.Properties as ℕP
open ℕP using (_≟_; _<?_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂; Σ)
open import Data.Rational.Base as ℚ
  using (ℚ; 0ℚ; 1ℚ; _+_; _-_; _*_; _≤_; _<_; ∣_∣; floor; nonNegative)
import Data.Rational.Properties as QP
open import Algebra.Properties.Group QP.+-0-group
  using (ε⁻¹≈ε; ⁻¹-involutive)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst; subst₂; module ≡-Reasoning)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Nullary.Negation.Core using (¬_)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no)

open import Arithmetic.FloorBound using (floor-below; floor-gap)
open import Arithmetic.FloorScale using (scale-rem-nonneg; scale-rem-lt1)
open import Arithmetic.IntegerRational using (ι; +-homo; -‿homo; reflect-≤)
open import Arithmetic.NatHomo using (nat-add)
open import Arithmetic.NatList using (sum-hom)
open import Arithmetic.NatRational using (natℚ; nat-zero; nat-suc; nat-nonneg)

open ≡-Reasoning

sumℚ : List ℚ → ℚ
sumℚ = foldr _+_ 0ℚ

sumℕ : List ℕ → ℕ
sumℕ = foldr ℕ._+_ 0

sum-scale : ∀ c xs → sumℚ (map (c *_) xs) ≡ c * sumℚ xs
sum-scale c [] = sym (QP.*-zeroʳ c)
sum-scale c (x ∷ xs) = begin
  c * x + sumℚ (map (c *_) xs) ≡⟨ cong (λ z → c * x + z) (sum-scale c xs) ⟩
  c * x + c * sumℚ xs          ≡⟨ sym (QP.*-distribˡ-+ c x (sumℚ xs)) ⟩
  c * (x + sumℚ xs)            ∎

ι-nat : ∀ n → ι (+ n) ≡ natℚ n
ι-nat zero = refl
ι-nat (suc n) = begin
  ι (+ suc n)        ≡⟨ +-homo (+ 1) (+ n) ⟩
  ι (+ 1) + ι (+ n)  ≡⟨ cong (λ z → 1ℚ + z) (ι-nat n) ⟩
  1ℚ + natℚ n        ≡⟨ QP.+-comm 1ℚ (natℚ n) ⟩
  natℚ n + 1ℚ        ≡⟨ sym (nat-suc n) ⟩
  natℚ (suc n)       ∎

nat-mono-≤ : ∀ {m n} → m ℕ.≤ n → natℚ m ≤ natℚ n
nat-mono-≤ {m} {n} m≤n =
  QP.≤-trans (QP.≤-reflexive (sym (QP.+-identityʳ (natℚ m))))
    (QP.≤-trans (QP.+-monoʳ-≤ (natℚ m) (nat-nonneg (n ∸ m)))
      (QP.≤-reflexive
        (trans (sym (nat-add m (n ∸ m)))
          (cong natℚ (trans (ℕP.+-comm m (n ∸ m)) (ℕP.m∸n+n≡m m≤n))))))

nat-≤-reflect : ∀ m n → natℚ m ≤ natℚ n → m ℕ.≤ n
nat-≤-reflect m n le =
  ℤP.drop‿+≤+ (reflect-≤ (subst₂ ℚ._≤_ (sym (ι-nat m)) (sym (ι-nat n)) le))

nat-<-reflect : ∀ m n → natℚ m < natℚ n → m ℕ.< n
nat-<-reflect m n lt with m <? n
... | yes p = p
... | no ¬p = ⊥-elim (QP.<-irrefl refl
                (QP.≤-<-trans (nat-mono-≤ (ℕP.≮⇒≥ ¬p)) lt))

0<1 : 0ℚ < 1ℚ
0<1 = ℚ.*<* (ℤ.+<+ (ℕ.s≤s ℕ.z≤n))

-0≡0 : ℚ.- 0ℚ ≡ 0ℚ
-0≡0 = ε⁻¹≈ε

neg-inv : ∀ q → ℚ.- (ℚ.- q) ≡ q
neg-inv = ⁻¹-involutive

neg-floor+1 : ∀ n → ι (-[1+ n ]) + 1ℚ ≡ ℚ.- natℚ n
neg-floor+1 n = begin
  ι (-[1+ n ]) + 1ℚ
    ≡⟨ cong (_+ 1ℚ) (-‿homo (+ suc n)) ⟩
  ℚ.- ι (+ suc n) + 1ℚ
    ≡⟨ cong (λ t → ℚ.- t + 1ℚ) (ι-nat (suc n)) ⟩
  ℚ.- natℚ (suc n) + 1ℚ
    ≡⟨ cong (λ t → ℚ.- t + 1ℚ) (nat-suc n) ⟩
  ℚ.- (natℚ n + 1ℚ) + 1ℚ
    ≡⟨ cong (_+ 1ℚ) (QP.neg-distrib-+ (natℚ n) 1ℚ) ⟩
  (ℚ.- natℚ n + ℚ.- 1ℚ) + 1ℚ
    ≡⟨ QP.+-assoc (ℚ.- natℚ n) (ℚ.- 1ℚ) 1ℚ ⟩
  ℚ.- natℚ n + (ℚ.- 1ℚ + 1ℚ)
    ≡⟨ cong (λ z → ℚ.- natℚ n + z) (QP.+-inverseˡ 1ℚ) ⟩
  ℚ.- natℚ n + 0ℚ
    ≡⟨ QP.+-identityʳ (ℚ.- natℚ n) ⟩
  ℚ.- natℚ n ∎

neg-nat≤0 : ∀ n → ℚ.- natℚ n ≤ 0ℚ
neg-nat≤0 n = subst (ℚ.- natℚ n ≤_) -0≡0 (QP.neg-antimono-≤ (nat-nonneg n))

-- A negative floor contradicts floor-gap at a nonnegative argument.
floor-nat : ∀ q → 0ℚ ≤ q → Σ ℕ (λ n → floor q ≡ + n × ι (floor q) ≡ natℚ n)
floor-nat q 0≤q with floor q | floor-gap q 0≤q
... | + n | _ = n , refl , ι-nat n
... | -[1+ n ] | gap = ⊥-elim (QP.<-irrefl refl
  (QP.≤-<-trans 0≤q
    (QP.<-≤-trans (subst (q <_) (neg-floor+1 n) gap) (neg-nat≤0 n))))

floorℕ : ∀ q → 0ℚ ≤ q → ℕ
floorℕ q 0≤q = proj₁ (floor-nat q 0≤q)

floor-ι : ∀ q (0≤q : 0ℚ ≤ q) → ι (floor q) ≡ natℚ (floorℕ q 0≤q)
floor-ι q 0≤q = proj₂ (proj₂ (floor-nat q 0≤q))

prod≥ : ∀ K p → 0ℚ ≤ p → 0ℚ ≤ natℚ K * p
prod≥ K p 0≤p =
  QP.≤-trans (QP.≤-reflexive (sym (QP.*-zeroʳ (natℚ K))))
    (QP.*-monoˡ-≤-nonNeg (natℚ K) {{nonNegative (nat-nonneg K)}} 0≤p)

-- Floor, probability and fractional part. The third field is q − natℚ a.
Entry : Set
Entry = ℕ × ℚ × ℚ

aOf : Entry → ℕ
aOf (a , _ , _) = a

pOf : Entry → ℚ
pOf (_ , p , _) = p

fOf : Entry → ℚ
fOf (_ , _ , f) = f

entries : ∀ K → (ps : List ℚ) → All (0ℚ ≤_) ps → List Entry
entries K [] _ = []
entries K (p ∷ ps) (0≤p ∷ₐ nn) =
  let q = natℚ K * p
      a = floorℕ q (prod≥ K p 0≤p)
  in (a , p , q - natℚ a) ∷ entries K ps nn

entries-len : ∀ K ps nn → length (entries K ps nn) ≡ length ps
entries-len K [] _ = refl
entries-len K (_ ∷ ps) (_ ∷ₐ nn) = cong suc (entries-len K ps nn)

f-spec : ∀ K p (0≤p : 0ℚ ≤ p) →
         let q = natℚ K * p
             a = floorℕ q (prod≥ K p 0≤p)
         in (0ℚ ≤ q - natℚ a) × (q - natℚ a < 1ℚ)
f-spec K p 0≤p =
  subst (0ℚ ≤_) (cong (q -_) (floor-ι q 0≤q)) (scale-rem-nonneg K p 0≤p)
  , subst (_< 1ℚ) (cong (q -_) (floor-ι q 0≤q)) (scale-rem-lt1 K p 0≤p)
  where
  q = natℚ K * p
  0≤q = prod≥ K p 0≤p

private
  map-nat-a : ∀ xs → map natℚ (map aOf xs) ≡ map (natℚ ∘ aOf) xs
  map-nat-a [] = refl
  map-nat-a (e ∷ xs) = cong (natℚ (aOf e) ∷_) (map-nat-a xs)

  map-q : ∀ K ps nn →
          map (λ e → natℚ K * pOf e) (entries K ps nn) ≡ map (natℚ K *_) ps
  map-q K [] _ = refl
  map-q K (p ∷ ps) (_ ∷ₐ nn) = cong (natℚ K * p ∷_) (map-q K ps nn)

floors-≤q : ∀ K ps nn →
            sumℚ (map (natℚ ∘ aOf) (entries K ps nn))
              ≤ sumℚ (map (λ e → natℚ K * pOf e) (entries K ps nn))
floors-≤q K [] _ = QP.≤-refl
floors-≤q K (p ∷ ps) (0≤p ∷ₐ nn) =
  QP.+-mono-≤ (subst (_≤ q) (floor-ι q 0≤q) (floor-below q 0≤q))
              (floors-≤q K ps nn)
  where
  q = natℚ K * p
  0≤q = prod≥ K p 0≤p

floors-≤K : ∀ K ps nn → sumℚ ps ≡ 1ℚ →
            sumℕ (map aOf (entries K ps nn)) ℕ.≤ K
floors-≤K K ps nn Σp =
  nat-≤-reflect _ K
    (QP.≤-trans
      (QP.≤-reflexive
        (trans (sym (sum-hom (map aOf es))) (cong sumℚ (map-nat-a es))))
      (QP.≤-trans (floors-≤q K ps nn)
        (QP.≤-reflexive (trans (cong sumℚ (map-q K ps nn))
          (trans (sum-scale (natℚ K) ps)
            (trans (cong (natℚ K *_) Σp) (QP.*-identityʳ (natℚ K))))))))
  where
  es = entries K ps nn

budgetOf : ∀ K ps nn → ℕ
budgetOf K ps nn = K ∸ sumℕ (map aOf (entries K ps nn))

cancelʳ : ∀ a b → (a + b) - b ≡ a
cancelʳ a b = begin
  (a + b) - b  ≡⟨ QP.+-assoc a b (ℚ.- b) ⟩
  a + (b - b)  ≡⟨ cong (λ z → a + z) (QP.+-inverseʳ b) ⟩
  a + 0ℚ       ≡⟨ QP.+-identityʳ a ⟩
  a            ∎

nat-sub : ∀ m n → n ℕ.≤ m → natℚ m - natℚ n ≡ natℚ (m ∸ n)
nat-sub m n n≤m = begin
  natℚ m - natℚ n
    ≡⟨ cong (λ t → t - natℚ n)
         (trans (sym (cong natℚ (ℕP.m∸n+n≡m n≤m))) (nat-add (m ∸ n) n)) ⟩
  (natℚ (m ∸ n) + natℚ n) - natℚ n
    ≡⟨ cancelʳ (natℚ (m ∸ n)) (natℚ n) ⟩
  natℚ (m ∸ n) ∎

sub-hom : ∀ a b c d → (a - b) + (c - d) ≡ (a + c) - (b + d)
sub-hom a b c d = begin
  (a - b) + (c - d)
    ≡⟨ QP.+-assoc a (ℚ.- b) (c - d) ⟩
  a + ((ℚ.- b) + (c - d))
    ≡⟨ cong (λ z → a + z) (sym (QP.+-assoc (ℚ.- b) c (ℚ.- d))) ⟩
  a + (((ℚ.- b) + c) - d)
    ≡⟨ cong (λ t → a + (t - d)) (QP.+-comm (ℚ.- b) c) ⟩
  a + ((c - b) - d)
    ≡⟨ cong (λ z → a + z) (QP.+-assoc c (ℚ.- b) (ℚ.- d)) ⟩
  a + (c + (ℚ.- b + ℚ.- d))
    ≡⟨ sym (QP.+-assoc a c (ℚ.- b + ℚ.- d)) ⟩
  (a + c) + (ℚ.- b + ℚ.- d)
    ≡⟨ cong (λ z → (a + c) + z) (sym (QP.neg-distrib-+ b d)) ⟩
  (a + c) - (b + d) ∎

frac-sum : ∀ K ps nn → sumℚ ps ≡ 1ℚ →
           sumℚ (map fOf (entries K ps nn)) ≡ natℚ (budgetOf K ps nn)
frac-sum K ps nn Σp = begin
  sumℚ (map fOf es)
    ≡⟨ raw K ps nn ⟩
  sumQ - sumA
    ≡⟨ cong₂ _-_
         (trans (cong sumℚ (map-q K ps nn))
           (trans (sum-scale (natℚ K) ps)
             (trans (cong (natℚ K *_) Σp) (QP.*-identityʳ (natℚ K)))))
         (trans (cong sumℚ (sym (map-nat-a es))) (sum-hom (map aOf es))) ⟩
  natℚ K - natℚ (sumℕ (map aOf es))
    ≡⟨ nat-sub K (sumℕ (map aOf es)) (floors-≤K K ps nn Σp) ⟩
  natℚ (budgetOf K ps nn) ∎
  where
  es = entries K ps nn
  sumQ = sumℚ (map (λ e → natℚ K * pOf e) es)
  sumA = sumℚ (map (natℚ ∘ aOf) es)
  raw : ∀ K ps nn →
        sumℚ (map fOf (entries K ps nn)) ≡
        sumℚ (map (λ e → natℚ K * pOf e) (entries K ps nn))
          - sumℚ (map (natℚ ∘ aOf) (entries K ps nn))
  raw K [] _ = sym (QP.+-inverseʳ 0ℚ)
  raw K (p ∷ ps) (0≤p ∷ₐ nn) = begin
    f + sumℚ (map fOf es′)
      ≡⟨ cong (λ z → f + z) (raw K ps nn) ⟩
    (q - natℚ a) + (sumℚ (map (λ e → natℚ K * pOf e) es′)
                    - sumℚ (map (natℚ ∘ aOf) es′))
      ≡⟨ sub-hom q (natℚ a) _ _ ⟩
    (q + sumℚ (map (λ e → natℚ K * pOf e) es′))
      - (natℚ a + sumℚ (map (natℚ ∘ aOf) es′)) ∎
    where
    es′ = entries K ps nn
    q = natℚ K * p
    a = floorℕ q (prod≥ K p 0≤p)
    f = q - natℚ a

positives : List ℚ → ℕ
positives [] = 0
positives (f ∷ fs) = pos-on f (0ℚ QP.<? f) fs
  where
  pos-on : ∀ f → Dec (0ℚ < f) → List ℚ → ℕ
  pos-on _ (yes _) fs = suc (positives fs)
  pos-on _ (no _) fs = positives fs

f≡0 : ∀ {f} → 0ℚ ≤ f → ¬ (0ℚ < f) → f ≡ 0ℚ
f≡0 {f} 0≤f ¬< with QP.<-cmp 0ℚ f
... | tri< p _ _ = ⊥-elim (¬< p)
... | tri≈ _ eq _ = sym eq
... | tri> _ _ p = ⊥-elim (QP.<-irrefl refl (QP.≤-<-trans 0≤f p))

sum-under : ∀ fs → All (λ f → 0ℚ ≤ f × f < 1ℚ) fs →
            sumℚ fs < natℚ (suc (positives fs))
sum-under [] _ = 0<1
sum-under (f ∷ fs) ((0≤f , f<1) ∷ₐ all) with 0ℚ QP.<? f
... | yes _ =
  subst (λ t → f + sumℚ fs < t)
    (trans (QP.+-comm 1ℚ (natℚ (suc (positives fs))))
           (sym (nat-suc (suc (positives fs)))))
    (QP.+-mono-< f<1 (sum-under fs all))
... | no ¬< =
  subst (λ t → t < natℚ (suc (positives fs)))
    (sym (trans (cong (λ z → z + sumℚ fs) (f≡0 0≤f ¬<))
           (QP.+-identityˡ (sumℚ fs))))
    (sum-under fs all)

f-bounds : ∀ K ps nn → All (λ f → 0ℚ ≤ f × f < 1ℚ) (map fOf (entries K ps nn))
f-bounds K [] _ = []ₐ
f-bounds K (p ∷ ps) (0≤p ∷ₐ nn) = f-spec K p 0≤p ∷ₐ f-bounds K ps nn

budget-≤pos : ∀ K ps nn → sumℚ ps ≡ 1ℚ →
              budgetOf K ps nn ℕ.≤ positives (map fOf (entries K ps nn))
budget-≤pos K ps nn Σp =
  ℕ.s≤s⁻¹ (nat-<-reflect (budgetOf K ps nn)
              (suc (positives fs))
              (subst (_< natℚ (suc (positives fs))) (frac-sum K ps nn Σp)
                 (sum-under fs (f-bounds K ps nn))))
  where fs = map fOf (entries K ps nn)

-- Add one only when the budget and the fractional part are both positive.
scan : ℕ → List Entry → List ℕ
scan b [] = []
scan b ((a , p , f) ∷ es) with b ≟ 0 | 0ℚ QP.<? f
... | yes _ | _     = a ∷ scan b es
... | no _  | no _  = a ∷ scan b es
... | no _  | yes _ = suc a ∷ scan (ℕ.pred b) es

scan-len : ∀ b es → length (scan b es) ≡ length es
scan-len b [] = refl
scan-len b ((a , p , f) ∷ es) with b ≟ 0 | 0ℚ QP.<? f
... | yes _ | _     = cong suc (scan-len b es)
... | no _  | no _  = cong suc (scan-len b es)
... | no _  | yes _ = cong suc (scan-len (ℕ.pred b) es)

as-suc : ∀ b → b ≢ 0 → Σ ℕ (λ b′ → b ≡ suc b′)
as-suc zero ne = ⊥-elim (ne refl)
as-suc (suc b) _ = b , refl

scan-acc : ∀ b es → b ℕ.≤ positives (map fOf es) →
           sumℕ (scan b es) ≡ sumℕ (map aOf es) ℕ.+ b
scan-acc b [] b≤ with ℕP.n≤0⇒n≡0 b≤
... | refl = refl
scan-acc b ((a , p , f) ∷ es) b≤ with b ≟ 0 | 0ℚ QP.<? f
... | yes refl | _ = begin
  a ℕ.+ sumℕ (scan 0 es)
    ≡⟨ cong (λ z → a ℕ.+ z) (scan-acc 0 es ℕ.z≤n) ⟩
  a ℕ.+ (sumℕ (map aOf es) ℕ.+ 0)
    ≡⟨ cong (λ z → a ℕ.+ z) (ℕP.+-identityʳ _) ⟩
  a ℕ.+ sumℕ (map aOf es)
    ≡⟨ sym (ℕP.+-identityʳ _) ⟩
  (a ℕ.+ sumℕ (map aOf es)) ℕ.+ 0 ∎
... | no ¬0 | no _ = begin
  a ℕ.+ sumℕ (scan b es)
    ≡⟨ cong (λ z → a ℕ.+ z) (scan-acc b es b≤) ⟩
  a ℕ.+ (sumℕ (map aOf es) ℕ.+ b)
    ≡⟨ sym (ℕP.+-assoc a _ b) ⟩
  (a ℕ.+ sumℕ (map aOf es)) ℕ.+ b ∎
... | no ¬0 | yes _ with as-suc b ¬0
... | b′ , refl = begin
  suc a ℕ.+ sumℕ (scan b′ es)
    ≡⟨ cong (λ z → suc a ℕ.+ z) (scan-acc b′ es (ℕ.s≤s⁻¹ b≤)) ⟩
  suc a ℕ.+ (sumℕ (map aOf es) ℕ.+ b′)
    ≡⟨ sym (ℕP.+-assoc (suc a) _ b′) ⟩
  (suc a ℕ.+ sumℕ (map aOf es)) ℕ.+ b′
    ≡⟨ cong (λ t → (t ℕ.+ sumℕ (map aOf es)) ℕ.+ b′) (ℕP.+-comm 1 a) ⟩
  ((a ℕ.+ 1) ℕ.+ sumℕ (map aOf es)) ℕ.+ b′
    ≡⟨ cong (λ t → t ℕ.+ b′) (ℕP.+-assoc a 1 _) ⟩
  (a ℕ.+ (1 ℕ.+ sumℕ (map aOf es))) ℕ.+ b′
    ≡⟨ cong (λ t → (a ℕ.+ t) ℕ.+ b′) (ℕP.+-comm 1 _) ⟩
  (a ℕ.+ (sumℕ (map aOf es) ℕ.+ 1)) ℕ.+ b′
    ≡⟨ cong (λ t → t ℕ.+ b′) (sym (ℕP.+-assoc a _ 1)) ⟩
  ((a ℕ.+ sumℕ (map aOf es)) ℕ.+ 1) ℕ.+ b′
    ≡⟨ ℕP.+-assoc _ 1 b′ ⟩
  (a ℕ.+ sumℕ (map aOf es)) ℕ.+ suc b′ ∎

roundScan : ∀ K ps nn → sumℚ ps ≡ 1ℚ → List ℕ
roundScan K ps nn _ = scan (budgetOf K ps nn) (entries K ps nn)

roundScan-len : ∀ K ps nn Σp → length (roundScan K ps nn Σp) ≡ length ps
roundScan-len K ps nn Σp =
  trans (scan-len (budgetOf K ps nn) (entries K ps nn)) (entries-len K ps nn)

roundScan-sum : ∀ K ps nn Σp → sumℕ (roundScan K ps nn Σp) ≡ K
roundScan-sum K ps nn Σp = begin
  sumℕ (scan b es)
    ≡⟨ scan-acc b es (budget-≤pos K ps nn Σp) ⟩
  sumℕ (map aOf es) ℕ.+ b
    ≡⟨ trans (ℕP.+-comm (sumℕ (map aOf es)) b) (ℕP.m∸n+n≡m (floors-≤K K ps nn Σp)) ⟩
  K ∎
  where
  es = entries K ps nn
  b = budgetOf K ps nn

errAt : ℚ → ℕ → ℚ
errAt q k = ∣ q - natℚ k ∣

errList : ℕ → List ℕ → List Entry → List ℚ
errList K [] _ = []
errList K (_ ∷ _) [] = []
errList K (k ∷ ks) ((a , p , f) ∷ es) = errAt (natℚ K * p) k ∷ errList K ks es

shift1 : ∀ a q → q - natℚ (suc a) ≡ (q - natℚ a) - 1ℚ
shift1 a q = begin
  q - natℚ (suc a)       ≡⟨ cong (q -_) (nat-suc a) ⟩
  q - (natℚ a + 1ℚ)      ≡⟨ cong (λ z → q + z) (QP.neg-distrib-+ (natℚ a) 1ℚ) ⟩
  q + (ℚ.- natℚ a + ℚ.- 1ℚ) ≡⟨ sym (QP.+-assoc q (ℚ.- natℚ a) (ℚ.- 1ℚ)) ⟩
  (q - natℚ a) - 1ℚ      ∎

f-minus-1 : ∀ f → f - 1ℚ ≡ ℚ.- (1ℚ - f)
f-minus-1 f = begin
  f - 1ℚ
    ≡⟨ QP.+-comm f (ℚ.- 1ℚ) ⟩
  ℚ.- 1ℚ + f
    ≡⟨ cong (λ z → ℚ.- 1ℚ + z) (sym (neg-inv f)) ⟩
  ℚ.- 1ℚ + ℚ.- (ℚ.- f)
    ≡⟨ sym (QP.neg-distrib-+ 1ℚ (ℚ.- f)) ⟩
  ℚ.- (1ℚ - f) ∎

0<1-f : ∀ {f} → f < 1ℚ → 0ℚ < 1ℚ - f
0<1-f {f} f<1 =
  subst₂ ℚ._<_ (QP.+-inverseʳ f) refl (QP.+-monoˡ-< (ℚ.- f) f<1)

1-f<1 : ∀ {f} → 0ℚ < f → 1ℚ - f < 1ℚ
1-f<1 {f} 0<f =
  subst₂ ℚ._<_ (QP.+-identityʳ (1ℚ - f)) (plus-f f)
    (QP.+-monoʳ-< (1ℚ - f) 0<f)
  where
  plus-f : ∀ f → (1ℚ - f) + f ≡ 1ℚ
  plus-f f = begin
    (1ℚ + ℚ.- f) + f ≡⟨ QP.+-assoc 1ℚ (ℚ.- f) f ⟩
    1ℚ + (ℚ.- f + f) ≡⟨ cong (λ z → 1ℚ + z) (QP.+-inverseˡ f) ⟩
    1ℚ + 0ℚ ≡⟨ QP.+-identityʳ 1ℚ ⟩
    1ℚ ∎

err-keep : ∀ K a p f → f ≡ natℚ K * p - natℚ a → 0ℚ ≤ f → f < 1ℚ →
           errAt (natℚ K * p) a < 1ℚ
err-keep K a p f eq 0≤f f<1 =
  subst (_< 1ℚ) (sym absf) f<1
  where
  absf : errAt (natℚ K * p) a ≡ f
  absf = begin
    ∣ natℚ K * p - natℚ a ∣ ≡⟨ cong ∣_∣ (sym eq) ⟩
    ∣ f ∣                   ≡⟨ QP.0≤p⇒∣p∣≡p 0≤f ⟩
    f ∎

err-up : ∀ K a p f → f ≡ natℚ K * p - natℚ a → f < 1ℚ → 0ℚ < f →
         errAt (natℚ K * p) (suc a) < 1ℚ
err-up K a p f eq f<1 0<f =
  subst (_< 1ℚ) (sym abs1) (1-f<1 0<f)
  where
  abs1 : errAt (natℚ K * p) (suc a) ≡ 1ℚ - f
  abs1 = begin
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

scan-errs : ∀ K b es →
            All (λ e → fOf e ≡ natℚ K * pOf e - natℚ (aOf e)
                     × 0ℚ ≤ fOf e × fOf e < 1ℚ) es →
            b ℕ.≤ positives (map fOf es) →
            All (_< 1ℚ) (errList K (scan b es) es)
scan-errs K b [] _ _ = []ₐ
scan-errs K b ((a , p , f) ∷ es) ((eq , 0≤f , f<1) ∷ₐ rest) b≤
  with b ≟ 0 | 0ℚ QP.<? f
... | yes refl | _ =
  err-keep K a p f eq 0≤f f<1 ∷ₐ scan-errs K 0 es rest ℕ.z≤n
... | no _ | no _ =
  err-keep K a p f eq 0≤f f<1 ∷ₐ scan-errs K b es rest b≤
... | no ¬0 | yes 0<f with as-suc b ¬0
... | b′ , refl =
  err-up K a p f eq f<1 0<f ∷ₐ scan-errs K b′ es rest (ℕ.s≤s⁻¹ b≤)

entry-spec : ∀ K ps nn →
  All (λ e → fOf e ≡ natℚ K * pOf e - natℚ (aOf e) × 0ℚ ≤ fOf e × fOf e < 1ℚ)
      (entries K ps nn)
entry-spec K [] _ = []ₐ
entry-spec K (p ∷ ps) (0≤p ∷ₐ nn) = (refl , f-spec K p 0≤p) ∷ₐ entry-spec K ps nn

roundScan-each : ∀ K ps nn Σp →
  All (_< 1ℚ) (errList K (roundScan K ps nn Σp) (entries K ps nn))
roundScan-each K ps nn Σp =
  scan-errs K (budgetOf K ps nn) (entries K ps nn)
    (entry-spec K ps nn) (budget-≤pos K ps nn Σp)

sum-<1 : ∀ xs → All (_< 1ℚ) xs → sumℚ xs ≤ natℚ (length xs)
sum-<1 [] _ = QP.≤-reflexive (sym nat-zero)
sum-<1 (x ∷ xs) (x< ∷ₐ all) =
  QP.<⇒≤ (subst (x + sumℚ xs <_)
            (trans (QP.+-comm 1ℚ (natℚ (length xs))) (sym (nat-suc (length xs))))
            (QP.+-mono-<-≤ x< (sum-<1 xs all)))

err-len : ∀ K ks es → length ks ≡ length es → length (errList K ks es) ≡ length es
err-len K [] [] eq = refl
err-len K (k ∷ ks) ((_ , _ , _) ∷ es) eq =
  cong suc (err-len K ks es (ℕP.suc-injective eq))
err-len K [] ((_ , _ , _) ∷ _) ()
err-len K (_ ∷ _) [] ()

roundScan-err : ∀ K ps nn Σp →
  sumℚ (errList K (roundScan K ps nn Σp) (entries K ps nn)) ≤ natℚ (length ps)
roundScan-err K ps nn Σp =
  QP.≤-trans
    (sum-<1 (errList K ks es) (roundScan-each K ps nn Σp))
    (QP.≤-reflexive (cong natℚ
       (trans (err-len K ks es (scan-len b es)) (entries-len K ps nn))))
  where
  es = entries K ps nn
  b = budgetOf K ps nn
  ks = roundScan K ps nn Σp
