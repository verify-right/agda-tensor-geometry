{-# OPTIONS --safe --without-K #-}
-- Modular weights cancel under simultaneous exchange.
--
-- For w : Fin n → ℤ put wt B = Σ_{k∈B} w_k. If i ∈ B₁∖B₂ and j ∈ B₂∖B₁ then
--     wt(B₁−i+j) + wt(B₂−j+i) = wt(B₁) + wt(B₂)         (`wt-swap`)
-- because the multiset B₁ ⊎ B₂ is unchanged. Hence an objective λ·v + wt, λ ≥ 0, inherits the
-- simultaneous exchange inequality from v (`weighted`): the exchange inequality of
-- `Arithmetic.ValuatedMatroidLocal` is stable under adding a modular function and scaling by λ ≥ 0.
module Arithmetic.ValuatedMatroidWeights where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin) renaming (zero to fz; suc to fs)
open import Data.Bool.Base using (Bool; true; false)
open import Data.Integer.Base as ℤ using (ℤ)
import Data.Integer.Properties as ZP
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Function.Base using (_∘_)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality as E using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Arithmetic.ValuatedMatroidLocal

tm : Bool → ℤ → ℤ
tm true x = x
tm false x = ℤ.+ 0

wt : ∀ m → Subset m → (Fin m → ℤ) → ℤ
wt zero B w = ℤ.+ 0
wt (suc m) B w = tm (B fz) (w fz) ℤ.+ wt m (B ∘ fs) (w ∘ fs)

wt-pointwise : ∀ m (A A′ B B′ : Subset m) (w : Fin m → ℤ) →
  (∀ k → tm (A′ k) (w k) ℤ.+ tm (B′ k) (w k) ≡ tm (A k) (w k) ℤ.+ tm (B k) (w k)) →
  wt m A′ w ℤ.+ wt m B′ w ≡ wt m A w ℤ.+ wt m B w
wt-pointwise zero A A′ B B′ w h = refl
wt-pointwise (suc m) A A′ B B′ w h =
  trans (rearr (tm (A′ fz) (w fz)) (wt m (A′ ∘ fs) (w ∘ fs)) (tm (B′ fz) (w fz)) (wt m (B′ ∘ fs) (w ∘ fs)))
   (trans (cong₂ ℤ._+_ (h fz) (wt-pointwise m (A ∘ fs) (A′ ∘ fs) (B ∘ fs) (B′ ∘ fs) (w ∘ fs) (h ∘ fs)))
    (sym (rearr (tm (A fz) (w fz)) (wt m (A ∘ fs) (w ∘ fs)) (tm (B fz) (w fz)) (wt m (B ∘ fs) (w ∘ fs)))))
  where
  rearr : ∀ a r b s → (a ℤ.+ r) ℤ.+ (b ℤ.+ s) ≡ (a ℤ.+ b) ℤ.+ (r ℤ.+ s)
  rearr = solve-∀

i≢j-lemma : ∀ {n} (B₁ : Subset n) i j → B₁ i ≡ true → B₁ j ≡ false → ¬ i ≡ j
i≢j-lemma B₁ i j B₁i B₁j i≡j = t≢f (trans (sym B₁i) (trans (cong B₁ i≡j) B₁j))

pointwise : ∀ {n} (B₁ B₂ : Subset n) i j (w : Fin n → ℤ) → B₁ i ≡ true → B₁ j ≡ false → B₂ j ≡ true → B₂ i ≡ false →
  ∀ k → tm (swap B₁ i j k) (w k) ℤ.+ tm (swap B₂ j i k) (w k) ≡ tm (B₁ k) (w k) ℤ.+ tm (B₂ k) (w k)
pointwise {n} B₁ B₂ i j w B₁i B₁j B₂j B₂i k with swap-cases B₁ i j k | swap-cases B₂ j i k
... | (inj₁ (k≡i , e₁)) | (inj₁ (k≡j , _)) = ⊥-elim (i≢j-lemma B₁ i j B₁i B₁j (trans (sym k≡i) k≡j))
... | (inj₁ (k≡i , e₁)) | (inj₂ (inj₁ (_ , e₂))) =
      trans (cong₂ ℤ._+_ (cong (λ b → tm b (w k)) e₁) (cong (λ b → tm b (w k)) e₂))
        (trans (ZP.+-comm (ℤ.+ 0) (w k))
          (cong₂ ℤ._+_ (sym (cong (λ b → tm b (w k)) (trans (cong B₁ k≡i) B₁i)))
                       (sym (cong (λ b → tm b (w k)) (trans (cong B₂ k≡i) B₂i)))))
... | (inj₁ (k≡i , _)) | (inj₂ (inj₂ ((¬k≡j , ¬k≡i) , _))) = ⊥-elim (¬k≡i k≡i)
... | (inj₂ (inj₁ ((¬k≡i , k≡j) , e₁))) | (inj₁ (_ , e₂)) =
      trans (cong₂ ℤ._+_ (cong (λ b → tm b (w k)) e₁) (cong (λ b → tm b (w k)) e₂))
        (trans (ZP.+-comm (w k) (ℤ.+ 0))
          (cong₂ ℤ._+_ (sym (cong (λ b → tm b (w k)) (trans (cong B₁ k≡j) B₁j)))
                       (sym (cong (λ b → tm b (w k)) (trans (cong B₂ k≡j) B₂j)))))
... | (inj₂ (inj₁ ((_ , k≡j) , _))) | (inj₂ (inj₁ ((¬k≡j , _) , _))) = ⊥-elim (¬k≡j k≡j)
... | (inj₂ (inj₁ ((_ , k≡j) , _))) | (inj₂ (inj₂ ((¬k≡j , _) , _))) = ⊥-elim (¬k≡j k≡j)
... | (inj₂ (inj₂ ((_ , ¬k≡j) , _))) | (inj₁ (k≡j , _)) = ⊥-elim (¬k≡j k≡j)
... | (inj₂ (inj₂ ((¬k≡i , _) , _))) | (inj₂ (inj₁ ((_ , k≡i) , _))) = ⊥-elim (¬k≡i k≡i)
... | (inj₂ (inj₂ (_ , e₁))) | (inj₂ (inj₂ (_ , e₂))) =
      E.cong₂ ℤ._+_ (cong (λ b → tm b (w k)) e₁) (cong (λ b → tm b (w k)) e₂)

wt-swap : ∀ {n} (B₁ B₂ : Subset n) i j (w : Fin n → ℤ) → B₁ i ≡ true → B₁ j ≡ false → B₂ j ≡ true → B₂ i ≡ false →
  wt n (swap B₁ i j) w ℤ.+ wt n (swap B₂ j i) w ≡ wt n B₁ w ℤ.+ wt n B₂ w
wt-swap B₁ B₂ i j w B₁i B₁j B₂j B₂i =
  wt-pointwise _ B₁ (swap B₁ i j) B₂ (swap B₂ j i) w (pointwise B₁ B₂ i j w B₁i B₁j B₂j B₂i)


wt-ext : ∀ m (B C : Subset m) (w : Fin m → ℤ) → (∀ k → B k ≡ C k) → wt m B w ≡ wt m C w
wt-ext zero B C w h = refl
wt-ext (suc m) B C w h = E.cong₂ ℤ._+_ (cong (λ b → tm b (w fz)) (h fz)) (wt-ext m (B ∘ fs) (C ∘ fs) (w ∘ fs) (h ∘ fs))

distrib : ∀ l a x b y → (l ℤ.* a ℤ.+ x) ℤ.+ (l ℤ.* b ℤ.+ y) ≡ l ℤ.* (a ℤ.+ b) ℤ.+ (x ℤ.+ y)
distrib = solve-∀

-- Objective λ·v + wt from a valuation v: scaling by λ ≥ 0 and adding modular weights preserve the exchange axiom.
weighted : ∀ {n} {IsBasis : Subset n → Set} {v : Subset n → ℤ} → Exchange IsBasis v → (λ′ : ℕ) (w : Fin n → ℤ) →
  Exchange IsBasis (λ B → ℤ.+ λ′ ℤ.* v B ℤ.+ wt n B w)
weighted {n} {IsBasis} {v} X λ′ w = record
  { ext = λ {B} {C} h → E.cong₂ ℤ._+_ (cong (ℤ.+ λ′ ℤ.*_) (Exchange.ext X h)) (wt-ext n B C w h)
  ; exchange = ex }
  where
  g : Subset n → ℤ
  g B = ℤ.+ λ′ ℤ.* v B ℤ.+ wt n B w
  lift : ∀ {B₁ B₂ i} → B₁ i ≡ true → B₁ i ≡ B₁ i → B₂ i ≡ false →
    (Σ (Fin n) λ j → B₂ j ≡ true × B₁ j ≡ false × IsBasis (swap B₁ i j) × IsBasis (swap B₂ j i) ×
      v (swap B₁ i j) ℤ.+ v (swap B₂ j i) ℤ.≤ v B₁ ℤ.+ v B₂) →
    Σ (Fin n) λ j → B₂ j ≡ true × B₁ j ≡ false × IsBasis (swap B₁ i j) × IsBasis (swap B₂ j i) ×
      g (swap B₁ i j) ℤ.+ g (swap B₂ j i) ℤ.≤ g B₁ ℤ.+ g B₂
  lift {B₁} {B₂} {i} Bi _ Ci (j , Cj , Bj , b₁ , b₂ , ineq) = j , Cj , Bj , b₁ , b₂ ,
    ZP.≤-trans (ZP.≤-reflexive (distrib (ℤ.+ λ′) (v (swap B₁ i j)) (wt n (swap B₁ i j) w) (v (swap B₂ j i)) (wt n (swap B₂ j i) w)))
      (ZP.≤-trans (ZP.+-mono-≤ (ZP.*-monoˡ-≤-nonNeg (ℤ.+ λ′) ineq) (ZP.≤-reflexive (wt-swap B₁ B₂ i j w Bi Bj Cj Ci)))
        (ZP.≤-reflexive (sym (distrib (ℤ.+ λ′) (v B₁) (wt n B₁ w) (v B₂) (wt n B₂ w)))))
  ex : ∀ {B₁ B₂} → IsBasis B₁ → IsBasis B₂ → ∀ i → B₁ i ≡ true → B₂ i ≡ false →
    Σ (Fin n) λ j → B₂ j ≡ true × B₁ j ≡ false × IsBasis (swap B₁ i j) × IsBasis (swap B₂ j i) ×
      g (swap B₁ i j) ℤ.+ g (swap B₂ j i) ℤ.≤ g B₁ ℤ.+ g B₂
  ex b₁ b₂ i Bi Ci = lift Bi refl Ci (Exchange.exchange X b₁ b₂ i Bi Ci)
