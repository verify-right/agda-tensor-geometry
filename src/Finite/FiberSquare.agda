{-# OPTIONS --safe --without-K #-}
-- Fiberwise aggregation squares for nonnegative integer matrices.
--
-- For f : X → X′, g : Y → Y′ and matrices M : X × Y, N : X′ × Y′ over ℕ, `Square f g M N` says
--     Σ_{y : g y = v} M x y  ≤  N (f x) v          for all x, v:
-- merging the columns of M along g is bounded by N after relabelling the rows along f.
-- `fiber g v F = Σ_y [g y = v] F y` is the sum over the fiber of g above v.
--   `sum-fibers`      Σ_y F y = Σ_v fiber g v F                (regrouping by fibers)
--   `fiber-comp`      the fiber of g′ ∘ g is the sum of the fibers of g over a fiber of g′
--   `regroup`         Σ_y φ (g y) · m y = Σ_v φ v · fiber g v m
--   `square-id`       with f = g = id a square is entrywise ≤
--   `vertical`        squares over (f, g) and (f′, g′) paste to a square over (f′ ∘ f, g′ ∘ g)
--   `horizontal`      squares M ⇒ N over (f, g) and P ⇒ Q over (g, h) paste to M·P ⇒ N·Q over (f, h)
-- `fiber-map` identifies the fiber sum with the pushforward `Probability.Weights.map`, and
-- `square→lax`, `lax→square` identify a square with M·⟨g⟩ ≤ ⟨f⟩·N, where ⟨f⟩ is the 0/1 matrix of f.
-- Both pastings are then `Shape.Category.paste` in the category of matrices.
-- Pasting adds no multiplicity beyond that already certified in the squares. Merging is not free:
-- `const-fiber`, `merge-lower-bound` show a constant column of c merged by a constant map forces
-- N ≥ n · c, so the bound `Square` is sharp for constant positive entries.
-- The regrouping is the elementary identity behind pushforward of finite measures along a map
-- (e.g. the law of total probability); see Mac Lane, Categories for the Working Mathematician, §IX.6
-- for matrices over a semiring composing by Σ of products.
module Finite.FiberSquare where

import Algebra.FinSum as FinSum
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _≤_)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin) renaming (zero to fz; suc to fs)
open import Data.Fin.Properties using (_≟_)
open import Data.Bool.Base using (if_then_else_)
open import Relation.Nullary.Decidable using (does; yes; no)
open import Relation.Binary.PropositionalEquality as PE using (_≡_; refl; cong; sym; trans; subst; cong₂)
open import Function.Base using (_∘_)
open import Matrix.Base NP.+-*-semiring public using (Matrix; _·_)
open import Matrix.Base NP.+-*-semiring using (I)
import Matrix.Category NP.+-*-commutativeSemiring as MC
import Probability.Weights NP.+-*-commutativeSemiring as W
open import Shape.Category using (IsFunctorial; paste)
open import Algebra.Properties.Semiring.Sum NP.+-*-semiring using (sum; sum-cong-≋)

private
  _≗_ : ∀ {n} → (Fin n → ℕ) → (Fin n → ℕ) → Set
  f ≗ g = ∀ i → f i ≡ g i

  sum-cong : ∀ {n} {f g : Fin n → ℕ} → f ≗ g → sum f ≡ sum g
  sum-cong {n} = sum-cong-≋ {n}

  sum-mono : ∀ {n} {f g : Fin n → ℕ} → (∀ i → f i ≤ g i) → sum f ≤ sum g
  sum-mono = FinSum.related _≤_ NP.+-mono-≤ NP.≤-refl

-- Indicator of equality.
ind : ∀ {n} → Fin n → Fin n → ℕ
ind k v = if does (k ≟ v) then 1 else 0

-- Selection: Σ_v [k = v] ψ v = ψ k.
pt : ∀ {n} (k : Fin n) (ψ : Fin n → ℕ) → sum (λ v → ind k v * ψ v) ≡ ψ k
pt {suc n} fz ψ = trans (cong₂ _+_ (NP.*-identityˡ (ψ fz)) (zeros n)) (NP.+-identityʳ _)
  where
  zeros : ∀ k → sum {k} (λ _ → 0) ≡ 0
  zeros zero = refl
  zeros (suc k) = zeros k
pt {suc n} (fs k) ψ = trans (NP.+-identityˡ _) (pt k (ψ ∘ fs))

ind-sym : ∀ {n} (k v : Fin n) → ind k v ≡ ind v k
ind-sym k v with k ≟ v | v ≟ k
... | yes _ | yes _ = refl
... | no _  | no _  = refl
... | yes p | no ¬q = Data.Empty.⊥-elim (¬q (sym p))
  where open import Data.Empty
... | no ¬p | yes q = Data.Empty.⊥-elim (¬p (sym q))
  where open import Data.Empty

-- ind k v · φ v = ind k v · φ k.
ind-φ : ∀ {n} (k v : Fin n) (φ : Fin n → ℕ) → ind k v * φ v ≡ ind k v * φ k
ind-φ k v φ with k ≟ v
... | yes p = cong (λ z → 1 * φ z) (sym p)
... | no _  = refl

------------------------------------------------------------------------
-- Fibers

-- The sum of F over the fiber of g above v.
fiber : ∀ {m n} → (Fin m → Fin n) → Fin n → (Fin m → ℕ) → ℕ
fiber g v F = sum (λ y → ind (g y) v * F y)

-- `fiber g v F` is the pushforward of the weights F along g, at v.
ind-I : ∀ {n} (k v : Fin n) → ind k v ≡ I k v
ind-I fz     fz     = refl
ind-I fz     (fs v) = refl
ind-I (fs k) fz     = refl
ind-I (fs k) (fs v) = ind-I k v

fiber-map : ∀ {m n} (g : Fin m → Fin n) (v : Fin n) (F : Fin m → ℕ) → fiber g v F ≡ W.map g F v
fiber-map g v F = sum-cong (λ y → trans (NP.*-comm (ind (g y) v) (F y)) (cong (F y *_) (ind-I (g y) v)))

regroup : ∀ {m n} (g : Fin m → Fin n) (φ : Fin n → ℕ) (F : Fin m → ℕ) →
  sum (λ y → φ (g y) * F y) ≡ sum (λ v → φ v * fiber g v F)
regroup g φ F = trans (sum-cong (λ y → NP.*-comm (φ (g y)) (F y))) (trans (sym (W.E-map g F φ))
  (sum-cong (λ v → trans (NP.*-comm (W.map g F v) (φ v)) (cong (φ v *_) (sym (fiber-map g v F))))))

sum-fibers : ∀ {m n} (g : Fin m → Fin n) (F : Fin m → ℕ) → sum F ≡ sum (λ v → fiber g v F)
sum-fibers g F = trans (sum-cong (λ y → sym (NP.*-identityˡ (F y))))
  (trans (regroup g (λ _ → 1) F) (sum-cong (λ v → NP.*-identityˡ (fiber g v F))))

fiber-id : ∀ {n} (v : Fin n) (F : Fin n → ℕ) → fiber (λ y → y) v F ≡ F v
fiber-id v F = trans (fiber-map (λ y → y) v F) (W.bind-unit F v)

fiber-comp : ∀ {m n p} (g : Fin m → Fin n) (g′ : Fin n → Fin p) (w : Fin p) (F : Fin m → ℕ) →
  fiber (g′ ∘ g) w F ≡ sum (λ v → ind (g′ v) w * fiber g v F)
fiber-comp g g′ w F = trans (fiber-map (g′ ∘ g) w F) (trans (sym (W.map-∘ g g′ F w))
  (trans (sym (fiber-map g′ w (W.map g F))) (sum-cong (λ v → cong (ind (g′ v) w *_) (sym (fiber-map g v F))))))

------------------------------------------------------------------------
-- Squares

Square : ∀ {a b c d} → (Fin a → Fin c) → (Fin b → Fin d) → Matrix a b → Matrix c d → Set
Square f g M N = ∀ x v → fiber g v (M x) ≤ N (f x) v

square-id : ∀ {a b} {M N : Matrix a b} → Square (λ x → x) (λ y → y) M N → ∀ x y → M x y ≤ N x y
square-id {M = M} {N} s x y = subst (_≤ N x y) (fiber-id y (M x)) (s x y)

-- Entrywise order of matrices, preserved by the product.
_≤ᴹ_ : ∀ {a b} → Matrix a b → Matrix a b → Set
M ≤ᴹ N = ∀ x y → M x y ≤ N x y

·-mono : ∀ {a b c} {M M′ : Matrix a b} {P P′ : Matrix b c} → M ≤ᴹ M′ → P ≤ᴹ P′ → (M · P) ≤ᴹ (M′ · P′)
·-mono s t x z = sum-mono (λ y → NP.*-mono-≤ (s x y) (t y z))

-- A square is a square of matrices that commutes up to ≤, where W.deterministic
-- turns a function into its 0/1 matrix.
square→lax : ∀ {a b c d} (f : Fin a → Fin c) (g : Fin b → Fin d) (M : Matrix a b) (N : Matrix c d) →
  Square f g M N → (M · W.deterministic g) ≤ᴹ (W.deterministic f · N)
square→lax f g M N s x v = NP.≤-trans (NP.≤-reflexive (sym (fiber-map g v (M x))))
  (NP.≤-trans (s x v) (NP.≤-reflexive (sym (W.bind-pure (f x) N v))))

lax→square : ∀ {a b c d} (f : Fin a → Fin c) (g : Fin b → Fin d) (M : Matrix a b) (N : Matrix c d) →
  (M · W.deterministic g) ≤ᴹ (W.deterministic f · N) → Square f g M N
lax→square f g M N s x v = NP.≤-trans (NP.≤-reflexive (fiber-map g v (M x)))
  (NP.≤-trans (s x v) (NP.≤-reflexive (W.bind-pure (f x) N v)))

private
  incidence-∘ : ∀ {a b c} (f : Fin a → Fin b) (g : Fin b → Fin c) x v →
    W.deterministic (g ∘ f) x v ≡ (W.deterministic f · W.deterministic g) x v
  incidence-∘ = IsFunctorial.F-⨾ (MC.incidence)

horizontal : ∀ {a b c a′ b′ c′} {f : Fin a → Fin a′} {g : Fin b → Fin b′} {h : Fin c → Fin c′}
  {M : Matrix a b} {N : Matrix a′ b′} {P : Matrix b c} {Q : Matrix b′ c′} →
  Square f g M N → Square g h P Q → Square f h (M · P) (N · Q)
horizontal {f = f} {g} {h} {M} {N} {P} {Q} s t = lax→square f h (M · P) (N · Q)
  (paste MC.category _≤ᴹ_ (λ e x y → NP.≤-reflexive (e x y)) (λ s t x y → NP.≤-trans (s x y) (t x y)) ·-mono
    M P N Q (W.deterministic f) (W.deterministic g) (W.deterministic h) (square→lax f g M N s) (square→lax g h P Q t))

-- The same pasting for the converse order, with the functions composed.
vertical : ∀ {a b c d e f} {f₁ : Fin a → Fin c} {f₂ : Fin c → Fin e} {g₁ : Fin b → Fin d} {g₂ : Fin d → Fin f}
  {M : Matrix a b} {N : Matrix c d} {N′ : Matrix e f} →
  Square f₁ g₁ M N → Square f₂ g₂ N N′ → Square (f₂ ∘ f₁) (g₂ ∘ g₁) M N′
vertical {f₁ = f₁} {f₂} {g₁} {g₂} {M} {N} {N′} s t = lax→square (f₂ ∘ f₁) (g₂ ∘ g₁) M N′ (λ x v →
  NP.≤-trans (·-mono {M = M} (λ _ _ → NP.≤-refl) (λ y w → NP.≤-reflexive (incidence-∘ g₁ g₂ y w)) x v)
    (NP.≤-trans (pasted x v) (·-mono {P = N′} (λ y w → NP.≤-reflexive (sym (incidence-∘ f₁ f₂ y w))) (λ _ _ → NP.≤-refl) x v)))
  where
  pasted : (M · (W.deterministic g₁ · W.deterministic g₂)) ≤ᴹ ((W.deterministic f₁ · W.deterministic f₂) · N′)
  pasted = paste MC.category (λ P Q → Q ≤ᴹ P) (λ e x y → NP.≤-reflexive (sym (e x y))) (λ s t x y → NP.≤-trans (t x y) (s x y)) ·-mono
    (W.deterministic f₁) (W.deterministic f₂) (W.deterministic g₁) (W.deterministic g₂) M N N′
    (square→lax f₁ g₁ M N s) (square→lax f₂ g₂ N N′ t)

------------------------------------------------------------------------
-- Merging is not free: a constant column of c merged to one point is bounded below by n · c.

const-fiber : ∀ n c → fiber {n} {1} (λ _ → fz) fz (λ _ → c) ≡ n * c
const-fiber zero c = refl
const-fiber (suc n) c = trans (cong₂ _+_ (NP.*-identityˡ c) (const-fiber n c)) refl

merge-lower-bound : ∀ {a c} n k {f : Fin a → Fin c} {N : Matrix c 1} →
  Square f (λ (_ : Fin n) → fz) (λ _ _ → k) N → ∀ x → n * k ≤ N (f x) fz
merge-lower-bound n k s x = subst (_≤ _) (const-fiber n k) (s x fz)
