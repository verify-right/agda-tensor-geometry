{-# OPTIONS --safe --without-K #-}
-- Rational partition functions of down-sets of the Boolean cube (PF-1).
--
-- For a down-set K ⊆ 2^[n] (a simplicial complex) and σ ≥ 0,
--     Z_K(σ) = Σ_{U∈K} Π_{i∈U} σᵢ ,   lk K T = {U | U∩T = ∅, U∪T ∈ K}.
--   (i)   Z_K(σ+μ) = Σ_{T∈K} σ^T · Z_{lk K T}(μ)       (lk-expansion)
--   (ii)  Z_K(σ+μ) ≤ Z_K(σ)·Z_K(μ)                      (Z-submultiplicative)
--   (iii) 1 ≤ Z_K(σ) ≤ Π(1+σᵢ)                          (Z-bounds)
-- (i) is induction on n splitting the first coordinate.  Logarithms of
-- the source (entropy-style) formulation are not used.
module Arithmetic.CubePartition where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Vec.Base using (Vec; []; _∷_; zipWith; replicate)
open import Data.Bool.Base using (Bool; true; false; not; _∧_; _∨_)
import Data.Bool.Properties as BP
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (⊤; tt)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Product.Base using (∃)
open import Data.Rational.Base as Q using (ℚ; 0ℚ; 1ℚ; _+_; _*_; -_; _-_; _≤_; nonNegative)
import Data.Rational.Properties as QP
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst; subst₂)
open import Arithmetic.CubeBasics using (Cube)
open import Arithmetic.CubeSums
open import Arithmetic.CubeWeighted
open import Arithmetic.CubeCorrelation using (ωσ; NNσ; ωσ-nn; Z; Πσ; Z-⊤)

------------------------------------------------------------------------
-- Links

_∪ᶜ_ : ∀ {n} → Cube n → Cube n → Cube n
_∪ᶜ_ = zipWith _∨_

disj : ∀ {n} → Cube n → Cube n → Bool
disj []       []       = true
disj (u ∷ U) (t ∷ T) = not (u ∧ t) ∧ disj U T

-- lk K T = {U | U ∩ T = ∅, U ∪ T ∈ K}
lkP : ∀ {n} → Pred n → Cube n → Pred n
lkP K T U = disj U T ∧ K (U ∪ᶜ T)

⊆-∪ʳ : ∀ {n} (T U : Cube n) → T ⊆ᶜ (U ∪ᶜ T)
⊆-∪ʳ []       []       = tt
⊆-∪ʳ (false ∷ T) (u ∷ U) = ⊆-∪ʳ T U
⊆-∪ʳ (true ∷ T)  (false ∷ U) = ⊆-∪ʳ T U
⊆-∪ʳ (true ∷ T)  (true ∷ U)  = ⊆-∪ʳ T U

false≢true : false ≡ true → ⊥
false≢true ()

-- A non-face has an empty link.
lk-empty : ∀ {n} {K : Pred n} → DownClosed K → ∀ T → K T ≡ false → ∀ U → lkP K T U ≡ false
lk-empty {K = K} dk T kT U with K (U ∪ᶜ T) in eq
... | false = BP.∧-zeroʳ _
... | true  = ⊥-elim (false≢true (trans (sym kT) (dk T (U ∪ᶜ T) (⊆-∪ʳ T U) eq)))

WS-false : ∀ {n} (P : Pred n) (ω : Wt n) → (∀ U → P U ≡ false) → WS P ω ≡ 0ℚ
WS-false {n} P ω e = trans (sumV-cong {n} (λ U → trans (cong (λ b → ind b * wprod ω U) (e U)) (QP.*-zeroˡ (wprod ω U)))) (sumV-0 {n})

------------------------------------------------------------------------
-- (i) Link expansion

sumV-lin : ∀ m (k : ℚ) (f g : Cube m → ℚ) → sumV (λ x → f x + k * g x) ≡ sumV f + k * sumV g
sumV-lin m k f g = trans (sumV-add m f (λ x → k * g x)) (cong (sumV f +_) (sumV-scale m k g))

private
  ind-eq : ∀ (x y : Bool) (r : ℚ) → (x ≡ true → y ≡ true) → (x ≡ false → r ≡ 0ℚ) → ind y * r ≡ ind x * r
  ind-eq true  true  r f z = refl
  ind-eq true  false r f z = ⊥-elim (false≢true (f refl))
  ind-eq false y     r f z = trans (cong (ind y *_) (z refl)) (trans (QP.*-zeroʳ (ind y)) (sym (QP.*-zeroˡ r)))

  ind-idem : ∀ b → ind b * ind b ≡ ind b
  ind-idem true  = refl
  ind-idem false = refl

  ring₁ : ∀ i w a b m → i * ((1ℚ * w) * (1ℚ * a + m * b)) ≡ (i * (w * a)) + m * (i * (w * b))
  ring₁ = solve-∀
  ring₂ : ∀ i s w g m → i * ((s * w) * (1ℚ * g + m * 0ℚ)) ≡ s * (i * (w * g))
  ring₂ = solve-∀
  ring₃ : ∀ A C s m → (A + m * C) + s * C ≡ 1ℚ * A + (s + m) * C
  ring₃ = solve-∀
  ring₀ : ∀ i → (i * i) * 1ℚ ≡ i * (1ℚ * (i * 1ℚ))
  ring₀ = solve-∀

lk-expansion : ∀ {n} (σ μ : Vec ℚ n) (K : Pred n) → DownClosed K →
  Z K (zipWith _+_ σ μ) ≡ sumV (λ T → ind (K T) * (wprod (ωσ σ) T * Z (lkP K T) μ))
lk-expansion {zero} [] [] K dk = trans (cong (λ x → x * 1ℚ) (sym (ind-idem (K [])))) (ring₀ (ind (K [])))
lk-expansion {suc n} (s ∷ σ) (m ∷ μ) K dk =
  trans (WS-step K 1ℚ (s + m) (ωσ (zipWith _+_ σ μ)))
  (trans (cong₂ _+_ (cong (1ℚ *_) (lk-expansion σ μ K₀ (down₀ dk)))
                    (cong ((s + m) *_) (lk-expansion σ μ K₁ (down₁ dk))))
  (trans (sym (ring₃ A C s m))
         (cong₂ _+_ (sym Xf) (sym Xt))))
  where
  K₀ : Pred n
  K₀ S = K (false ∷ S)
  K₁ : Pred n
  K₁ S = K (true ∷ S)
  w : Cube n → ℚ
  w = wprod (ωσ σ)
  g₀ g₁ : Cube n → ℚ
  g₀ T = Z (lkP K₀ T) μ
  g₁ T = Z (lkP K₁ T) μ
  a b c′ : Cube n → ℚ
  a T  = ind (K₀ T) * (w T * g₀ T)
  b T  = ind (K₀ T) * (w T * g₁ T)
  c′ T = ind (K₁ T) * (w T * g₁ T)
  A C : ℚ
  A = sumV a
  C = sumV c′
  bc : sumV b ≡ C
  bc = sumV-cong {n} (λ T → ind-eq (K₁ T) (K₀ T) (w T * g₁ T) (slice-⊑ dk T)
         (λ k → trans (cong (w T *_) (WS-false (lkP K₁ T) (ωσ μ) (lk-empty (down₁ dk) T k))) (QP.*-zeroʳ (w T))))
  Xf : sumV (λ T → ind (K (false ∷ T)) * (wprod (ωσ (s ∷ σ)) (false ∷ T) * Z (lkP K (false ∷ T)) (m ∷ μ))) ≡ A + m * C
  Xf = trans (sumV-cong {n} (λ T → trans (cong (λ z → ind (K₀ T) * ((1ℚ * w T) * z)) (WS-step (lkP K (false ∷ T)) 1ℚ m (ωσ μ)))
                                          (ring₁ (ind (K₀ T)) (w T) (g₀ T) (g₁ T) m)))
       (trans (sumV-lin n m a b) (cong (λ z → A + m * z) bc))
  Xt : sumV (λ T → ind (K (true ∷ T)) * (wprod (ωσ (s ∷ σ)) (true ∷ T) * Z (lkP K (true ∷ T)) (m ∷ μ))) ≡ s * C
  Xt = trans (sumV-cong {n} (λ T → trans (cong (λ z → ind (K₁ T) * ((s * w T) * z)) (WS-step (lkP K (true ∷ T)) 1ℚ m (ωσ μ)))
                                          (trans (cong (λ z → ind (K₁ T) * ((s * w T) * (1ℚ * g₁ T + m * z))) (WS-false (λ U → lkP K (true ∷ T) (true ∷ U)) (ωσ μ) (λ U → refl)))
                                                 (ring₂ (ind (K₁ T)) s (w T) (g₁ T) m))))
             (sumV-scale n s c′)

------------------------------------------------------------------------
-- (ii) Submultiplicativity and (iii) bounds

private
  diff-nn : ∀ {x y} → x ≤ y → 0ℚ ≤ y - x
  diff-nn {x} {y} le = QP.≤-trans (QP.≤-reflexive (sym (QP.+-inverseʳ x))) (QP.+-monoˡ-≤ (- x) le)

  Z-step : ∀ {n} (K : Pred (suc n)) s (σ : Vec ℚ n) →
    Z K (s ∷ σ) ≡ 1ℚ * Z (λ S → K (false ∷ S)) σ + s * Z (λ S → K (true ∷ S)) σ
  Z-step K s σ = WS-step K 1ℚ s (ωσ σ)

  ii-step : ∀ {s m x₀ x₁ y₀ y₁} → 0ℚ ≤ s → 0ℚ ≤ m → 0ℚ ≤ x₁ → 0ℚ ≤ y₁ → x₁ ≤ x₀ → y₁ ≤ y₀ →
    1ℚ * (x₀ * y₀) + (s + m) * (x₁ * y₁) ≤ (1ℚ * x₀ + s * x₁) * (1ℚ * y₀ + m * y₁)
  ii-step {s} {m} {x₀} {x₁} {y₀} {y₁} 0≤s 0≤m 0≤x₁ 0≤y₁ x₁≤x₀ y₁≤y₀ =
    QP.≤-trans (QP.≤-reflexive (sym (QP.+-identityʳ L)))
      (QP.≤-trans (QP.+-monoʳ-≤ L 0≤D) (QP.≤-reflexive (ident s m x₀ x₁ y₀ y₁)))
    where
    L = 1ℚ * (x₀ * y₀) + (s + m) * (x₁ * y₁)
    D = (m * ((x₀ - x₁) * y₁) + s * (x₁ * (y₀ - y₁))) + (s * m) * (x₁ * y₁)
    0≤D : 0ℚ ≤ D
    0≤D = nn+ (nn+ (nn* 0≤m (nn* (diff-nn x₁≤x₀) 0≤y₁)) (nn* 0≤s (nn* 0≤x₁ (diff-nn y₁≤y₀))))
              (nn* (nn* 0≤s 0≤m) (nn* 0≤x₁ 0≤y₁))
    ident : ∀ s m x₀ x₁ y₀ y₁ →
      (1ℚ * (x₀ * y₀) + (s + m) * (x₁ * y₁)) + ((m * ((x₀ - x₁) * y₁) + s * (x₁ * (y₀ - y₁))) + (s * m) * (x₁ * y₁))
      ≡ (1ℚ * x₀ + s * x₁) * (1ℚ * y₀ + m * y₁)
    ident = solve-∀

-- Z_K(σ+μ) ≤ Z_K(σ)·Z_K(μ)
Z-submultiplicative : ∀ {n} (σ μ : Vec ℚ n) → NNσ σ → NNσ μ → (K : Pred n) → DownClosed K →
  Z K (zipWith _+_ σ μ) ≤ Z K σ * Z K μ
Z-submultiplicative {zero} [] [] _ _ K dk = QP.≤-reflexive (cases (K []))
  where cases : ∀ b → ind b * 1ℚ ≡ (ind b * 1ℚ) * (ind b * 1ℚ)
        cases true  = refl
        cases false = refl
Z-submultiplicative {suc n} (s ∷ σ) (m ∷ μ) (0≤s , nσ) (0≤m , nμ) K dk =
  subst₂ _≤_ (sym (Z-step K (s + m) (zipWith _+_ σ μ)))
             (cong₂ _*_ (sym (Z-step K s σ)) (sym (Z-step K m μ)))
    (QP.≤-trans
      (QP.+-mono-≤ (QP.*-monoˡ-≤-nonNeg 1ℚ {{nonNegative 0≤1}} (Z-submultiplicative σ μ nσ nμ K₀ (down₀ dk)))
                   (QP.*-monoˡ-≤-nonNeg (s + m) {{nonNegative (nn+ 0≤s 0≤m)}} (Z-submultiplicative σ μ nσ nμ K₁ (down₁ dk))))
      (ii-step 0≤s 0≤m (WS-nn K₁ (ωσ σ) (ωσ-nn σ nσ)) (WS-nn K₁ (ωσ μ) (ωσ-nn μ nμ))
         (WS-mono (ωσ σ) (ωσ-nn σ nσ) (slice-⊑ dk)) (WS-mono (ωσ μ) (ωσ-nn μ nμ) (slice-⊑ dk))))
  where
  open import Relation.Binary.PropositionalEquality using (subst₂)
  K₀ : Pred n
  K₀ S = K (false ∷ S)
  K₁ : Pred n
  K₁ S = K (true ∷ S)

-- 1 ≤ Z_K(σ) if ∅ ∈ K.
Z-lower : ∀ {n} (σ : Vec ℚ n) → NNσ σ → (K : Pred n) → K (replicate n false) ≡ true → 1ℚ ≤ Z K σ
Z-lower {zero} [] _ K k∅ = QP.≤-reflexive (cong (λ b → ind b * 1ℚ) (sym k∅))
Z-lower {suc n} (s ∷ σ) (0≤s , nσ) K k∅ =
  subst (1ℚ ≤_) (sym (Z-step K s σ))
    (QP.≤-trans h0 (QP.≤-trans (QP.≤-reflexive (sym (QP.+-identityʳ (1ℚ * Z K₀ σ))))
                               (QP.+-monoʳ-≤ (1ℚ * Z K₀ σ) h1)))
  where
  K₀ : Pred n
  K₀ S = K (false ∷ S)
  K₁ : Pred n
  K₁ S = K (true ∷ S)
  h0 : 1ℚ ≤ 1ℚ * Z K₀ σ
  h0 = QP.≤-trans (Z-lower σ nσ K₀ k∅) (QP.≤-reflexive (sym (QP.*-identityˡ (Z K₀ σ))))
  h1 : 0ℚ ≤ s * Z K₁ σ
  h1 = nn* 0≤s (WS-nn K₁ (ωσ σ) (ωσ-nn σ nσ))

-- Z_K(σ) ≤ Π(1+σᵢ)
Z-upper : ∀ {n} (σ : Vec ℚ n) → NNσ σ → (K : Pred n) → Z K σ ≤ Πσ σ
Z-upper σ nσ K = subst (Z K σ ≤_) (Z-⊤ σ) (WS-mono {P = K} {Q = ⊤ᵖ} (ωσ σ) (ωσ-nn σ nσ) (λ U _ → refl))

------------------------------------------------------------------------
-- (iv) A face of a subcomplex whose link is small

-- Argmin of g over the members of P, or P is empty.
argmin : ∀ n (P : Pred n) (g : Cube n → ℚ) →
  (∃ λ T → P T ≡ true × (∀ U → P U ≡ true → g T ≤ g U)) ⊎ (∀ U → P U ≡ false)
argmin zero P g with P [] in eq
... | true  = inj₁ ([] , eq , λ { [] _ → QP.≤-refl })
... | false = inj₂ (λ { [] → eq })
argmin (suc n) P g with argmin n (λ S → P (false ∷ S)) (λ S → g (false ∷ S))
                      | argmin n (λ S → P (true ∷ S)) (λ S → g (true ∷ S))
... | inj₂ e₀ | inj₂ e₁ = inj₂ (λ { (false ∷ U) → e₀ U ; (true ∷ U) → e₁ U })
... | inj₁ (T , p , m) | inj₂ e₁ = inj₁ (false ∷ T , p , λ { (false ∷ U) h → m U h ; (true ∷ U) h → ⊥-elim (false≢true (trans (sym (e₁ U)) h)) })
... | inj₂ e₀ | inj₁ (T , p , m) = inj₁ (true ∷ T , p , λ { (false ∷ U) h → ⊥-elim (false≢true (trans (sym (e₀ U)) h)) ; (true ∷ U) h → m U h })
... | inj₁ (T₀ , p₀ , m₀) | inj₁ (T₁ , p₁ , m₁) with QP.≤-total (g (false ∷ T₀)) (g (true ∷ T₁))
...   | inj₁ le = inj₁ (false ∷ T₀ , p₀ , λ { (false ∷ U) h → m₀ U h ; (true ∷ U) h → QP.≤-trans le (m₁ U h) })
...   | inj₂ le = inj₁ (true ∷ T₁ , p₁ , λ { (false ∷ U) h → QP.≤-trans le (m₀ U h) ; (true ∷ U) h → m₁ U h })

private
  ind-term : ∀ b w x y → 0ℚ ≤ w → (b ≡ true → x ≤ y) → ind b * (w * x) ≤ ind b * (w * y)
  ind-term true  w x y 0≤w h = QP.*-monoˡ-≤-nonNeg 1ℚ {{nonNegative 0≤1}} (QP.*-monoˡ-≤-nonNeg w {{nonNegative 0≤w}} (h refl))
  ind-term false w x y 0≤w h = QP.≤-reflexive (trans (QP.*-zeroˡ (w * x)) (sym (QP.*-zeroˡ (w * y))))

-- (iv) For a nonvoid subcomplex K′ ⊆ K there is a face T ∈ K′ with
--   Z_{lk K T}(μ)·Z_{K′}(σ) ≤ Z_K(σ+μ).
link-bound : ∀ {n} (σ μ : Vec ℚ n) → NNσ σ → NNσ μ → (K K′ : Pred n) → DownClosed K →
  K′ ⊑ᵖ K → K′ (replicate n false) ≡ true →
  ∃ λ T → K′ T ≡ true × Z (lkP K T) μ * Z K′ σ ≤ Z K (zipWith _+_ σ μ)
link-bound {n} σ μ nσ nμ K K′ dk sub k∅ with argmin n K′ (λ T → Z (lkP K T) μ)
... | inj₂ e = ⊥-elim (false≢true (trans (sym (e (replicate n false))) k∅))
... | inj₁ (T* , pT , min) = T* , pT ,
  QP.≤-trans (QP.≤-reflexive eq₁)
    (QP.≤-trans (sumV-mono n {f = λ T → ind (K′ T) * (w T * g T*)} {g = λ T → ind (K′ T) * (w T * g T)}
                  (λ T → ind-term (K′ T) (w T) (g T*) (g T) (wprod-nn (ωσ σ) (ωσ-nn σ nσ) T) (λ h → min T h)))
    (QP.≤-trans (sumV-mono n (λ T → QP.*-monoʳ-≤-nonNeg (w T * g T) {{nonNegative (nn* (wprod-nn (ωσ σ) (ωσ-nn σ nσ) T) (WS-nn (lkP K T) (ωσ μ) (ωσ-nn μ nμ)))}} (ind-mono _ _ (sub T))))
                (QP.≤-reflexive (sym (lk-expansion σ μ K dk)))))
  where
  w : Cube n → ℚ
  w = wprod (ωσ σ)
  g : Cube n → ℚ
  g T = Z (lkP K T) μ
  eq₁ : g T* * Z K′ σ ≡ sumV (λ T → ind (K′ T) * (w T * g T*))
  eq₁ = trans (sym (sumV-scale n (g T*) (λ T → ind (K′ T) * w T)))
              (sumV-cong {n} (λ T → ring (g T*) (ind (K′ T)) (w T)))
    where ring : ∀ g i w → g * (i * w) ≡ i * (w * g)
          ring = solve-∀
