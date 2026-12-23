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
