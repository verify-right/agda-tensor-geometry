{-# OPTIONS --safe --without-K #-}
-- The zonal kernel property for the length functional L z = Σ qᵢ ⊙ ℓ(eᵢ):
-- if two weighted edge lists have the same zonal function
-- W z u = Σ qᵢ |⟨u,eᵢ⟩|, then they have the same length.
--
-- Hypotheses: ℓ is homogeneous, ℓ(c·e) = |c| ⊙ ℓ(e), and the scaling is
-- additive and multiplicative.
--
-- Vanishing lemma (W z = 0 implies L z = 0): pick an edge e of z. Split the
-- others into those parallel to e and the rest. On test points
-- s·e⊥ ± e, the second difference of |·| vanishes on the non-parallel
-- edges when s is large (abs-sum), so only the parallel edges, which all
module Arithmetic.ZonalKernel where

-- contribute a multiple of |⟨u,e⟩|, survive; their total coefficient is 0.

open import Arithmetic.AbsSecondDifference using (abs-sum)
open import Arithmetic.CircleIntegral using (ScaleMul)
import Arithmetic.CircleIntegralRad as Rad
open import Arithmetic.CircleIntegralRad using (Zon; W; scaleZ; W-++; W-scaleZ)
open import Arithmetic.Halving using (DistribOverSum)
open import Arithmetic.OrderedGroup using (OrderedAbelianGroup; Scaling)
open import Arithmetic.PolygonWidthIdentity using (½)
open import Arithmetic.ProjectionChain using (Vec; dot; cross)
open import Data.List.Base using (List; []; _∷_; _++_; length)
import Data.List.Relation.Unary.All as All
open import Data.Nat.Base using (ℕ; zero; suc; z≤n; s≤s) renaming (_≤_ to _≤ℕ_)
import Data.Nat.Properties as N
open import Data.Product.Base using (_×_; _,_; Σ; proj₁; proj₂)
open import Data.Rational.Base as R using (ℚ; ∣_∣)
open import Data.Rational.Tactic.RingSolver using (solve-∀)
import Data.Rational.Properties as Q
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Level using () renaming (zero to lzero)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂)
open import Relation.Nullary using (Dec; yes; no)
open R using (_+_; _*_; _-_; 0ℚ; 1ℚ)
open R using () renaming (_≤_ to _≤ℚ_)

------------------------------------------------------------------------
-- Rational arithmetic

inverse : ∀ p → p ≢ 0ℚ → Σ ℚ (λ i → i * p ≡ 1ℚ)
inverse p p≢0 = let instance nz = R.≢-nonZero p≢0 in R.1/ p , Q.*-inverseˡ p

0≤*-nn : ∀ a c → 0ℚ ≤ℚ a → 0ℚ ≤ℚ c → 0ℚ ≤ℚ a * c
0≤*-nn a c ha hc =
  let instance _ = R.nonNegative ha
      instance _ = R.nonNegative hc
  in Q.nonNegative⁻¹ (a * c) {{Q.nonNeg*nonNeg⇒nonNeg a c}}

sq-abs : ∀ p → p * p ≡ ∣ p ∣ * ∣ p ∣
sq-abs p with Q.∣p∣≡p∨∣p∣≡-p p
... | inj₁ eq = sym (cong₂ _*_ eq eq)
... | inj₂ eq = trans (neg2 p) (sym (cong₂ _*_ eq eq))
  where
    neg2 : ∀ p → p * p ≡ (R.- p) * (R.- p)
    neg2 = solve-∀

0≤sq : ∀ p → 0ℚ ≤ℚ p * p
0≤sq p = Q.≤-trans (0≤*-nn _ _ (Q.0≤∣p∣ p) (Q.0≤∣p∣ p)) (Q.≤-reflexive (sym (sq-abs p)))

sq-zero : ∀ p → p * p ≡ 0ℚ → p ≡ 0ℚ
sq-zero p eq with p Q.≟ 0ℚ
... | yes p0 = p0
... | no p≢0 with inverse p p≢0
...   | i , ip =
  trans (sym (Q.*-identityˡ p))
   (trans (cong (_* p) (sym ip))
    (trans (Q.*-assoc i p p)
     (trans (cong (i *_) eq) (Q.*-zeroʳ i))))

sq-sum-zero : ∀ a b → a * a + b * b ≡ 0ℚ → (a * a ≡ 0ℚ) × (b * b ≡ 0ℚ)
sq-sum-zero a b eq = Q.≤-antisym la (0≤sq a) , Q.≤-antisym lb (0≤sq b)
  where
    la : a * a ≤ℚ 0ℚ
    la = Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityʳ (a * a))))
         (Q.≤-trans (Q.+-monoʳ-≤ (a * a) (0≤sq b)) (Q.≤-reflexive eq))
    lb : b * b ≤ℚ 0ℚ
    lb = Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityˡ (b * b))))
         (Q.≤-trans (Q.+-monoˡ-≤ (b * b) (0≤sq a)) (Q.≤-reflexive eq))

half-x : ∀ x → ½ * (x + x) ≡ x
half-x = solve-∀

-- From x + a = 0, x + b = 0, a + b = 0 conclude x = 0.
two-x : ∀ x a b → x + a ≡ 0ℚ → x + b ≡ 0ℚ → a + b ≡ 0ℚ → x ≡ 0ℚ
two-x x a b ha hb hab = trans (sym (half-x x)) (trans (cong (½ *_) xx) (Q.*-zeroʳ ½))
  where
    ring : ∀ x a b → (x + x) + (a + b) ≡ (x + a) + (x + b)
    ring = solve-∀
    xx : x + x ≡ 0ℚ
    xx = trans (sym (Q.+-identityʳ (x + x)))
          (trans (cong ((x + x) +_) (sym hab))
           (trans (ring x a b) (trans (cong₂ _+_ ha hb) (Q.+-identityˡ 0ℚ))))

------------------------------------------------------------------------
-- Test points s·e⊥ + σ·e

tp : ℚ → ℚ → Vec → Vec
tp s σ (e₁ , e₂) = (s * (R.- e₂) + σ * e₁ , s * e₁ + σ * e₂)

tpP : ∀ s e₁ e₂ f₁ f₂ →
  (s * (R.- e₂) + 1ℚ * e₁) * f₁ + (s * e₁ + 1ℚ * e₂) * f₂
  ≡ s * (e₁ * f₂ - e₂ * f₁) + (e₁ * f₁ + e₂ * f₂)
tpP = solve-∀

tpM : ∀ s e₁ e₂ f₁ f₂ →
  (s * (R.- e₂) + (R.- 1ℚ) * e₁) * f₁ + (s * e₁ + (R.- 1ℚ) * e₂) * f₂
  ≡ s * (e₁ * f₂ - e₂ * f₁) + (R.- (e₁ * f₁ + e₂ * f₂))
tpM = solve-∀

tpZ : ∀ s e₁ e₂ f₁ f₂ →
  (s * (R.- e₂) + 0ℚ * e₁) * f₁ + (s * e₁ + 0ℚ * e₂) * f₂
  ≡ s * (e₁ * f₂ - e₂ * f₁)
tpZ = solve-∀

comb : ∀ q a b z A B C → a + b ≡ z + z → A + B ≡ C + C →
  (q * a + A) + (q * b + B) ≡ (q * z + C) + (q * z + C)
comb q a b z A B C h1 h2 =
  trans (r1 q a b A B) (trans (cong₂ (λ x y → q * x + y) h1 h2) (r2 q z C))
  where
    r1 : ∀ q a b A B → (q * a + A) + (q * b + B) ≡ q * (a + b) + (A + B)
    r1 = solve-∀
    r2 : ∀ q z C → q * (z + z) + (C + C) ≡ (q * z + C) + (q * z + C)
    r2 = solve-∀

abs-mul : ∀ s c → 0ℚ ≤ℚ s → ∣ s * c ∣ ≡ s * ∣ c ∣
abs-mul s c 0≤s = trans (Q.∣p*q∣≡∣p∣*∣q∣ s c) (cong (_* ∣ c ∣) (Q.0≤p⇒∣p∣≡p 0≤s))

abs-step : ∀ s e₁ e₂ f₁ f₂ → 0ℚ ≤ℚ s →
  ∣ dot (e₁ , e₂) (f₁ , f₂) ∣ ≤ℚ s * ∣ cross (e₁ , e₂) (f₁ , f₂) ∣ →
  ∣ dot (tp s 1ℚ (e₁ , e₂)) (f₁ , f₂) ∣ + ∣ dot (tp s (R.- 1ℚ) (e₁ , e₂)) (f₁ , f₂) ∣
  ≡ ∣ dot (tp s 0ℚ (e₁ , e₂)) (f₁ , f₂) ∣ + ∣ dot (tp s 0ℚ (e₁ , e₂)) (f₁ , f₂) ∣
abs-step s e₁ e₂ f₁ f₂ 0≤s bd =
  trans (cong₂ _+_ (cong ∣_∣ (tpP s e₁ e₂ f₁ f₂)) (cong ∣_∣ (tpM s e₁ e₂ f₁ f₂)))
   (trans (abs-sum (s * cross (e₁ , e₂) (f₁ , f₂)) (dot (e₁ , e₂) (f₁ , f₂))
             (Q.≤-trans bd (Q.≤-reflexive (sym (abs-mul s _ 0≤s)))))
    (cong₂ _+_ (sym (cong ∣_∣ (tpZ s e₁ e₂ f₁ f₂))) (sym (cong ∣_∣ (tpZ s e₁ e₂ f₁ f₂)))))

NP : ℚ → ℚ → Zon → Set
NP e₁ e₂ R = All.All (λ p → cross (e₁ , e₂) (proj₂ p) ≢ 0ℚ) R

Bd : ℚ → ℚ → ℚ → Zon → Set
Bd e₁ e₂ s R = All.All (λ p → ∣ dot (e₁ , e₂) (proj₂ p) ∣ ≤ℚ s * ∣ cross (e₁ , e₂) (proj₂ p) ∣) R

sums : ∀ e₁ e₂ s → 0ℚ ≤ℚ s → ∀ R → Bd e₁ e₂ s R →
  W R (tp s 1ℚ (e₁ , e₂)) + W R (tp s (R.- 1ℚ) (e₁ , e₂))
  ≡ W R (tp s 0ℚ (e₁ , e₂)) + W R (tp s 0ℚ (e₁ , e₂))
sums e₁ e₂ s 0≤s [] All.[] = refl
sums e₁ e₂ s 0≤s ((q , (f₁ , f₂)) ∷ R) (bd All.∷ bds) =
  comb q _ _ _ _ _ _ (abs-step s e₁ e₂ f₁ f₂ 0≤s bd) (sums e₁ e₂ s 0≤s R bds)

grow : ∀ s b x → 0ℚ ≤ℚ b → 0ℚ ≤ℚ x → s * x ≤ℚ (s + b) * x
grow s b x 0≤b 0≤x =
  Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityʳ (s * x))))
   (Q.≤-trans (Q.+-monoʳ-≤ (s * x) (0≤*-nn b x 0≤b 0≤x))
     (Q.≤-reflexive (sym (Q.*-distribʳ-+ x s b))))

bound : ∀ e₁ e₂ R → NP e₁ e₂ R → Σ ℚ (λ s → 0ℚ ≤ℚ s × Bd e₁ e₂ s R)
bound e₁ e₂ [] All.[] = 0ℚ , Q.≤-refl , All.[]
bound e₁ e₂ ((q , f) ∷ R) (c≢0 All.∷ np) = step (bound e₁ e₂ R np) (inverse _ c≢0)
  where
    c = cross (e₁ , e₂) f
    d = dot (e₁ , e₂) f
    step : Σ ℚ (λ s → 0ℚ ≤ℚ s × Bd e₁ e₂ s R) → Σ ℚ (λ i → i * c ≡ 1ℚ) →
           Σ ℚ (λ s → 0ℚ ≤ℚ s × Bd e₁ e₂ s ((q , f) ∷ R))
    step (s , 0≤s , bds) (i , ic) = (b + s) , 0≤bs , (head All.∷ All.map (λ {p} h → tailfix p h) bds)
      where
        b = ∣ d ∣ * ∣ i ∣
        0≤b : 0ℚ ≤ℚ b
        0≤b = 0≤*-nn _ _ (Q.0≤∣p∣ d) (Q.0≤∣p∣ i)
        bc : b * ∣ c ∣ ≡ ∣ d ∣
        bc = trans (Q.*-assoc (∣ d ∣) (∣ i ∣) (∣ c ∣))
              (trans (cong (∣ d ∣ *_) (sym (Q.∣p*q∣≡∣p∣*∣q∣ i c)))
               (trans (cong (λ z → ∣ d ∣ * ∣ z ∣) ic) (Q.*-identityʳ ∣ d ∣)))
        0≤bs : 0ℚ ≤ℚ b + s
        0≤bs = Q.≤-trans 0≤s (Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityˡ s)))
                 (Q.+-monoˡ-≤ s 0≤b))
        head : ∣ d ∣ ≤ℚ (b + s) * ∣ c ∣
        head = Q.≤-trans (Q.≤-reflexive (sym bc)) (grow b s ∣ c ∣ 0≤s (Q.0≤∣p∣ c))
        tailfix : ∀ (p : ℚ × Vec) → ∣ dot (e₁ , e₂) (proj₂ p) ∣ ≤ℚ s * ∣ cross (e₁ , e₂) (proj₂ p) ∣ →
                  ∣ dot (e₁ , e₂) (proj₂ p) ∣ ≤ℚ (b + s) * ∣ cross (e₁ , e₂) (proj₂ p) ∣
        tailfix p h = Q.≤-trans h (Q.≤-trans (grow s b _ 0≤b (Q.0≤∣p∣ _))
                          (Q.≤-reflexive (cong (_* ∣ cross (e₁ , e₂) (proj₂ p) ∣) (Q.+-comm s b))))

------------------------------------------------------------------------
-- Norm, projection onto a line, and ring identities

nrm : ℚ → ℚ → ℚ
nrm e₁ e₂ = e₁ * e₁ + e₂ * e₂

tpeP : ∀ s e₁ e₂ → (s * (R.- e₂) + 1ℚ * e₁) * e₁ + (s * e₁ + 1ℚ * e₂) * e₂ ≡ e₁ * e₁ + e₂ * e₂
tpeP = solve-∀

tpeM : ∀ s e₁ e₂ → (s * (R.- e₂) + (R.- 1ℚ) * e₁) * e₁ + (s * e₁ + (R.- 1ℚ) * e₂) * e₂ ≡ R.- (e₁ * e₁ + e₂ * e₂)
tpeM = solve-∀

tpeZ : ∀ s e₁ e₂ → (s * (R.- e₂) + 0ℚ * e₁) * e₁ + (s * e₁ + 0ℚ * e₂) * e₂ ≡ 0ℚ
tpeZ = solve-∀

par₁ : ∀ e₁ e₂ f₁ f₂ ι → ((e₁ * f₁ + e₂ * f₂) * ι) * e₁
  ≡ (ι * (e₁ * e₁ + e₂ * e₂)) * f₁ + (ι * e₂) * (e₁ * f₂ - e₂ * f₁)
par₁ = solve-∀

par₂ : ∀ e₁ e₂ f₁ f₂ ι → ((e₁ * f₁ + e₂ * f₂) * ι) * e₂
  ≡ (ι * (e₁ * e₁ + e₂ * e₂)) * f₂ - (ι * e₁) * (e₁ * f₂ - e₂ * f₁)
par₂ = solve-∀

par-f : ∀ e₁ e₂ f₁ f₂ ι → e₁ * f₂ - e₂ * f₁ ≡ 0ℚ → ι * nrm e₁ e₂ ≡ 1ℚ →
  (((e₁ * f₁ + e₂ * f₂) * ι) * e₁ ≡ f₁) × (((e₁ * f₁ + e₂ * f₂) * ι) * e₂ ≡ f₂)
par-f e₁ e₂ f₁ f₂ ι cr ιN =
  trans (par₁ e₁ e₂ f₁ f₂ ι) (trans (cong₂ (λ a b → a * f₁ + b) ιN (cong ((ι * e₂) *_) cr)) (c₁ f₁ (ι * e₂)))
  , trans (par₂ e₁ e₂ f₁ f₂ ι) (trans (cong₂ (λ a b → a * f₂ - b) ιN (cong ((ι * e₁) *_) cr)) (c₂ f₂ (ι * e₁)))
  where
    c₁ : ∀ a b → 1ℚ * a + b * 0ℚ ≡ a
    c₁ = solve-∀
    c₂ : ∀ a b → 1ℚ * a - b * 0ℚ ≡ a
    c₂ = solve-∀

dotk : ∀ u₁ u₂ k e₁ e₂ → u₁ * (k * e₁) + u₂ * (k * e₂) ≡ k * (u₁ * e₁ + u₂ * e₂)
dotk = solve-∀

∣0∣ : ∣ 0ℚ ∣ ≡ 0ℚ
∣0∣ = Q.0≤p⇒∣p∣≡p Q.≤-refl

dot0 : ∀ u₁ u₂ e₁ e₂ → e₁ ≡ 0ℚ → e₂ ≡ 0ℚ → ∣ u₁ * e₁ + u₂ * e₂ ∣ ≡ 0ℚ
dot0 u₁ u₂ e₁ e₂ h₁ h₂ =
  trans (cong ∣_∣ (trans (cong₂ (λ a b → u₁ * a + u₂ * b) h₁ h₂) (z u₁ u₂))) ∣0∣
  where
    z : ∀ a b → a * 0ℚ + b * 0ℚ ≡ 0ℚ
    z = solve-∀

0≤nrm : ∀ e₁ e₂ → 0ℚ ≤ℚ nrm e₁ e₂
0≤nrm e₁ e₂ = Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityʳ 0ℚ)))
  (Q.≤-trans (Q.+-monoˡ-≤ 0ℚ (0≤sq e₁)) (Q.+-monoʳ-≤ (e₁ * e₁) (0≤sq e₂)))

absN : ∀ e₁ e₂ → ∣ nrm e₁ e₂ ∣ ≡ nrm e₁ e₂
absN e₁ e₂ = Q.0≤p⇒∣p∣≡p (0≤nrm e₁ e₂)

absNeg : ∀ e₁ e₂ → ∣ R.- (nrm e₁ e₂) ∣ ≡ nrm e₁ e₂
absNeg e₁ e₂ = trans (Q.∣-p∣≡∣p∣ (nrm e₁ e₂)) (absN e₁ e₂)

r-nil : ∀ x → 0ℚ ≡ x * 0ℚ + 0ℚ
r-nil = solve-∀

r-par : ∀ q K d c w → q * (K * d) + (d * c + w) ≡ d * (q * K + c) + w
r-par = solve-∀

r-np : ∀ q x c w → q * x + (x * c + w) ≡ x * (q + c) + w
r-np = solve-∀

r-swap : ∀ x y z → x + (y + z) ≡ y + (x + z)
r-swap = solve-∀

r-cancel : ∀ x → x + (R.- 1ℚ) * x ≡ 0ℚ
r-cancel = solve-∀

r-zero : ∀ x w → w ≡ x * 0ℚ + w
r-zero = solve-∀

r-q0 : ∀ q w → q * 0ℚ + w ≡ w
r-q0 = solve-∀

r-inv : ∀ ι n s → ι * n ≡ 1ℚ → n * s ≡ 0ℚ → s ≡ 0ℚ
r-inv ι n s ιn ns =
  trans (sym (Q.*-identityˡ s))
   (trans (cong (_* s) (sym ιn)) (trans (Q.*-assoc ι n s) (trans (cong (ι *_) ns) (Q.*-zeroʳ ι))))

module _ (G : OrderedAbelianGroup lzero lzero) (S : Scaling G)
         (ℓ : Vec → OrderedAbelianGroup.Carrier G)
         (ℓ-scale : ∀ c e₁ e₂ → ℓ (c * e₁ , c * e₂) ≡ Scaling._⊙_ S ∣ c ∣ (ℓ (e₁ , e₂)))
         (D : DistribOverSum G S) (M : ScaleMul G S) where

  open OrderedAbelianGroup G using (Carrier; 0#; +-assoc; +-identityˡ; +-identityʳ; +-inverseʳ)
    renaming (_+_ to _⊹_; -_ to -G_)
  open Scaling S using (_⊙_; ⊙-+; ⊙-one)

  L : Zon → Carrier
  L = Rad.L G S ℓ

  idem⇒0 : ∀ {x} → x ⊹ x ≡ x → x ≡ 0#
  idem⇒0 {x} eq = sym (trans (sym (+-inverseʳ x)) (trans (cong (_⊹ -G x) (sym eq)) (trans (+-assoc x x (-G x)) (trans (cong (x ⊹_) (+-inverseʳ x)) (+-identityʳ x)))))

  ⊙-zero : ∀ a → a ⊙ 0# ≡ 0#
  ⊙-zero a = idem⇒0 (trans (sym (D a 0# 0#)) (cong (a ⊙_) (+-identityˡ 0#)))

  ⊙-zeroˡ : ∀ x → 0ℚ ⊙ x ≡ 0#
  ⊙-zeroˡ x = idem⇒0 (trans (sym (⊙-+ 0ℚ 0ℚ x)) (cong (_⊙ x) (Q.+-identityˡ 0ℚ)))

  L-++ : ∀ z w → L (z ++ w) ≡ L z ⊹ L w
  L-++ []            w = sym (+-identityˡ (L w))
  L-++ ((q , e) ∷ z) w = trans (cong ((q ⊙ ℓ e) ⊹_) (L-++ z w)) (sym (+-assoc (q ⊙ ℓ e) (L z) (L w)))

  L-scaleZ : ∀ a z → L (scaleZ a z) ≡ a ⊙ L z
  L-scaleZ a []            = sym (⊙-zero a)
  L-scaleZ a ((q , e) ∷ z) = trans (cong₂ _⊹_ (sym (M a q (ℓ e))) (L-scaleZ a z)) (sym (D a (q ⊙ ℓ e) (L z)))

  swapG : ∀ a b c → a ⊹ (b ⊹ c) ≡ b ⊹ (a ⊹ c)
  swapG a b c = trans (sym (+-assoc a b c)) (trans (cong (_⊹ c) (comm a b)) (+-assoc b a c))
    where comm = OrderedAbelianGroup.+-comm G

  cancelR : ∀ a b m → a ⊹ m ≡ b ⊹ m → a ≡ b
  cancelR a b m h =
    trans (sym (+-identityʳ a)) (trans (cong (a ⊹_) (sym (+-inverseʳ m)))
      (trans (sym (+-assoc a m (-G m))) (trans (cong (_⊹ -G m) h)
        (trans (+-assoc b m (-G m)) (trans (cong (b ⊹_) (+-inverseʳ m)) (+-identityʳ b))))))

  ℓ-zero : ∀ e₁ e₂ → e₁ ≡ 0ℚ → e₂ ≡ 0ℚ → ℓ (e₁ , e₂) ≡ 0#
  ℓ-zero e₁ e₂ h₁ h₂ =
    trans (cong₂ (λ a b → ℓ (a , b)) (sym (trans (Q.*-zeroˡ e₁) (sym h₁))) (sym (trans (Q.*-zeroˡ e₂) (sym h₂))))
      (trans (ℓ-scale 0ℚ e₁ e₂) (trans (cong (_⊙ ℓ (e₁ , e₂)) ∣0∣) (⊙-zeroˡ _)))

  Dcmp : ℚ → ℚ → Zon → Set
  Dcmp e₁ e₂ t = Σ ℚ λ c → Σ Zon λ T →
      (∀ u → W t u ≡ ∣ dot u (e₁ , e₂) ∣ * c + W T u)
    × (L t ≡ (c ⊙ ℓ (e₁ , e₂)) ⊹ L T)
    × (length T ≤ℕ length t) × NP e₁ e₂ T

  decomp-step : ∀ e₁ e₂ ι → ι * nrm e₁ e₂ ≡ 1ℚ → ∀ q f₁ f₂ t →
    Dcmp e₁ e₂ t → Dec (e₁ * f₂ - e₂ * f₁ ≡ 0ℚ) → Dcmp e₁ e₂ ((q , (f₁ , f₂)) ∷ t)
  decomp-step e₁ e₂ ι ιN q f₁ f₂ t (c , T , hW , hL , hlen , np) (yes par) =
    q * ∣ k ∣ + c , T , W' , L' , N.m≤n⇒m≤1+n hlen , np
    where
      k = (e₁ * f₁ + e₂ * f₂) * ι
      pf = par-f e₁ e₂ f₁ f₂ ι par ιN
      pa = proj₁ pf
      pb = proj₂ pf
      W' : ∀ u → q * ∣ dot u (f₁ , f₂) ∣ + W t u ≡ ∣ dot u (e₁ , e₂) ∣ * (q * ∣ k ∣ + c) + W T u
      W' (u₁ , u₂) = trans (cong₂ (λ a b → q * a + b) hf (hW (u₁ , u₂)))
                           (r-par q ∣ k ∣ ∣ dot (u₁ , u₂) (e₁ , e₂) ∣ c (W T (u₁ , u₂)))
        where
          hf : ∣ dot (u₁ , u₂) (f₁ , f₂) ∣ ≡ ∣ k ∣ * ∣ dot (u₁ , u₂) (e₁ , e₂) ∣
          hf = trans (cong ∣_∣ (trans (cong₂ (λ a b → u₁ * a + u₂ * b) (sym pa) (sym pb)) (dotk u₁ u₂ k e₁ e₂)))
                     (Q.∣p*q∣≡∣p∣*∣q∣ k _)
      hl : ℓ (f₁ , f₂) ≡ ∣ k ∣ ⊙ ℓ (e₁ , e₂)
      hl = trans (cong₂ (λ a b → ℓ (a , b)) (sym pa) (sym pb)) (ℓ-scale k e₁ e₂)
      L' : L ((q , (f₁ , f₂)) ∷ t) ≡ ((q * ∣ k ∣ + c) ⊙ ℓ (e₁ , e₂)) ⊹ L T
      L' = trans (cong₂ _⊹_ (cong (q ⊙_) hl) hL)
             (trans (sym (+-assoc _ _ _))
               (cong (_⊹ L T) (sym (trans (⊙-+ (q * ∣ k ∣) c (ℓ (e₁ , e₂)))
                 (cong (_⊹ (c ⊙ ℓ (e₁ , e₂))) (sym (M q ∣ k ∣ (ℓ (e₁ , e₂)))))))))
  decomp-step e₁ e₂ ι ιN q f₁ f₂ t (c , T , hW , hL , hlen , np) (no cr) =
    c , (q , (f₁ , f₂)) ∷ T
      , (λ u → trans (cong (q * ∣ dot u (f₁ , f₂) ∣ +_) (hW u))
            (r-swap (q * ∣ dot u (f₁ , f₂) ∣) (∣ dot u (e₁ , e₂) ∣ * c) (W T u)))
      , trans (cong ((q ⊙ ℓ (f₁ , f₂)) ⊹_) hL) (swapG _ _ _)
      , s≤s hlen , cr All.∷ np

  decomp : ∀ e₁ e₂ ι → ι * nrm e₁ e₂ ≡ 1ℚ → ∀ t → Dcmp e₁ e₂ t
  decomp e₁ e₂ ι ιN [] =
    0ℚ , [] , (λ { (u₁ , u₂) → r-nil ∣ dot (u₁ , u₂) (e₁ , e₂) ∣ })
      , sym (trans (cong (_⊹ 0#) (⊙-zeroˡ _)) (+-identityˡ 0#)) , z≤n , All.[]
  decomp e₁ e₂ ι ιN ((q , (f₁ , f₂)) ∷ t) =
    decomp-step e₁ e₂ ι ιN q f₁ f₂ t (decomp e₁ e₂ ι ιN t) ((e₁ * f₂ - e₂ * f₁) Q.≟ 0ℚ)

  Vanish : ℕ → Set
  Vanish n = ∀ z → length z ≤ℕ n → (∀ u → W z u ≡ 0ℚ) → L z ≡ 0#

  -- Core of the non-degenerate step: the head edge e with its parallel
  -- coefficient c and the non-parallel remainder T.
  vnz-core : ∀ n q e₁ e₂ ι → ι * nrm e₁ e₂ ≡ 1ℚ → ∀ c T →
    (∀ u → q * ∣ dot u (e₁ , e₂) ∣ + (∣ dot u (e₁ , e₂) ∣ * c + W T u) ≡ 0ℚ) →
    NP e₁ e₂ T → length T ≤ℕ n → Vanish n →
    (q ⊙ ℓ (e₁ , e₂)) ⊹ ((c ⊙ ℓ (e₁ , e₂)) ⊹ L T) ≡ 0#
  vnz-core n q e₁ e₂ ι ιN c T hz np hlen IH = final
    where
      X = ℓ (e₁ , e₂)
      Σc = q + c
      bd = bound e₁ e₂ T np
      s = proj₁ bd
      0≤s = proj₁ (proj₂ bd)
      bds = proj₂ (proj₂ bd)

      eqAt : ∀ u x → ∣ dot u (e₁ , e₂) ∣ ≡ x → x * Σc + W T u ≡ 0ℚ
      eqAt u x hx = trans (cong (λ y → y * Σc + W T u) (sym hx))
                          (trans (sym (r-np q ∣ dot u (e₁ , e₂) ∣ c (W T u))) (hz u))

      eP : nrm e₁ e₂ * Σc + W T (tp s 1ℚ (e₁ , e₂)) ≡ 0ℚ
      eP = eqAt (tp s 1ℚ (e₁ , e₂)) (nrm e₁ e₂) (trans (cong ∣_∣ (tpeP s e₁ e₂)) (absN e₁ e₂))
      eM : nrm e₁ e₂ * Σc + W T (tp s (R.- 1ℚ) (e₁ , e₂)) ≡ 0ℚ
      eM = eqAt (tp s (R.- 1ℚ) (e₁ , e₂)) (nrm e₁ e₂)
             (trans (cong ∣_∣ (tpeM s e₁ e₂)) (absNeg e₁ e₂))
      eZ : 0ℚ * Σc + W T (tp s 0ℚ (e₁ , e₂)) ≡ 0ℚ
      eZ = eqAt (tp s 0ℚ (e₁ , e₂)) 0ℚ (trans (cong ∣_∣ (tpeZ s e₁ e₂)) ∣0∣)

      zZ : W T (tp s 0ℚ (e₁ , e₂)) ≡ 0ℚ
      zZ = trans (sym (trans (cong (_+ W T (tp s 0ℚ (e₁ , e₂))) (Q.*-zeroˡ Σc)) (Q.+-identityˡ (W T (tp s 0ℚ (e₁ , e₂)))))) eZ

      PM : W T (tp s 1ℚ (e₁ , e₂)) + W T (tp s (R.- 1ℚ) (e₁ , e₂)) ≡ 0ℚ
      PM = trans (sums e₁ e₂ s 0≤s T bds) (trans (cong₂ _+_ zZ zZ) (Q.+-identityˡ 0ℚ))

      nΣ : nrm e₁ e₂ * Σc ≡ 0ℚ
      nΣ = two-x (nrm e₁ e₂ * Σc) _ _ eP eM PM

      Σ0 : Σc ≡ 0ℚ
      Σ0 = r-inv ι (nrm e₁ e₂) Σc ιN nΣ

      WT0 : ∀ u → W T u ≡ 0ℚ
      WT0 u = trans (sym (r-q0 ∣ dot u (e₁ , e₂) ∣ (W T u)))
                (trans (sym (cong (λ y → ∣ dot u (e₁ , e₂) ∣ * y + W T u) Σ0))
                  (eqAt u _ refl))

      LT0 : L T ≡ 0#
      LT0 = IH T hlen WT0

      final : (q ⊙ X) ⊹ ((c ⊙ X) ⊹ L T) ≡ 0#
      final = trans (sym (+-assoc (q ⊙ X) (c ⊙ X) (L T)))
                (trans (cong (_⊹ L T) (sym (⊙-+ q c X)))
                  (trans (cong (λ y → (y ⊙ X) ⊹ L T) Σ0)
                    (trans (cong (_⊹ L T) (⊙-zeroˡ X))
                      (trans (+-identityˡ (L T)) LT0))))

  vnz : ∀ n q e₁ e₂ t → nrm e₁ e₂ ≢ 0ℚ → length t ≤ℕ n →
    (∀ u → W ((q , (e₁ , e₂)) ∷ t) u ≡ 0ℚ) → Vanish n →
    L ((q , (e₁ , e₂)) ∷ t) ≡ 0#
  vnz n q e₁ e₂ t nz hl hz IH = go (inverse (nrm e₁ e₂) nz) (decomp e₁ e₂ (proj₁ (inverse (nrm e₁ e₂) nz)) (proj₂ (inverse (nrm e₁ e₂) nz)) t)
    where
      go : Σ ℚ (λ i → i * nrm e₁ e₂ ≡ 1ℚ) → Dcmp e₁ e₂ t → L ((q , (e₁ , e₂)) ∷ t) ≡ 0#
      go (ι , ιN) (c , T , hW , hL , hl' , np) =
        trans (cong (λ y → (q ⊙ ℓ (e₁ , e₂)) ⊹ y) hL)
          (vnz-core n q e₁ e₂ ι ιN c T
            (λ u → trans (cong (λ y → q * ∣ dot u (e₁ , e₂) ∣ + y) (sym (hW u))) (hz u))
            np (N.≤-trans hl' hl) IH)

  vstep : ∀ n q e₁ e₂ t → length t ≤ℕ n → (∀ u → W ((q , (e₁ , e₂)) ∷ t) u ≡ 0ℚ) →
    Vanish n → Dec (nrm e₁ e₂ ≡ 0ℚ) → L ((q , (e₁ , e₂)) ∷ t) ≡ 0#
  vstep n q e₁ e₂ t hl hz IH (no nz) = vnz n q e₁ e₂ t nz hl hz IH
  vstep n q e₁ e₂ t hl hz IH (yes n0) =
    trans (cong₂ _⊹_ (trans (cong (q ⊙_) (ℓ-zero e₁ e₂ z1 z2)) (⊙-zero q)) refl)
      (trans (+-identityˡ (L t)) (IH t hl Wt))
    where
      sq = sq-sum-zero e₁ e₂ n0
      z1 = sq-zero e₁ (proj₁ sq)
      z2 = sq-zero e₂ (proj₂ sq)
      Wt : ∀ u → W t u ≡ 0ℚ
      Wt (u₁ , u₂) = trans (sym (r-q0 q _))
        (trans (sym (cong (λ y → q * y + W t (u₁ , u₂)) (dot0 u₁ u₂ e₁ e₂ z1 z2)))
          (hz (u₁ , u₂)))

  vanish : ∀ n → Vanish n
  vanish n [] _ _ = refl
  vanish zero (_ ∷ _) ()
  vanish (suc n) ((q , (e₁ , e₂)) ∷ t) (s≤s hl) hz =
    vstep n q e₁ e₂ t hl hz (vanish n) (nrm e₁ e₂ Q.≟ 0ℚ)

  zonal-kernel : Rad.ZonalKernel G S ℓ
  zonal-kernel z w eq = cancelR (L z) (L w) m (trans A (sym B))
    where
      z' = z ++ scaleZ (R.- 1ℚ) w
      m = (R.- 1ℚ) ⊙ L w
      hz : ∀ u → W z' u ≡ 0ℚ
      hz u = trans (W-++ z _ u) (trans (cong (W z u +_) (W-scaleZ (R.- 1ℚ) w u))
               (trans (cong (λ y → y + (R.- 1ℚ) * W w u) (eq u)) (r-cancel (W w u))))
      v : L z' ≡ 0#
      v = vanish (length z') z' N.≤-refl hz
      A : L z ⊹ m ≡ 0#
      A = trans (sym (trans (L-++ z _) (cong (L z ⊹_) (L-scaleZ (R.- 1ℚ) w)))) v
      B : L w ⊹ m ≡ 0#
      B = trans (cong (_⊹ m) (sym (⊙-one (L w))))
            (trans (sym (cong (_⊹ m) refl)) (trans (sym (⊙-+ 1ℚ (R.- 1ℚ) (L w)))
              (trans (cong (_⊙ L w) (Q.+-inverseʳ 1ℚ)) (⊙-zeroˡ _))))
