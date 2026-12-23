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
-- Pasting adds no multiplicity beyond that already certified in the squares. Merging is not free:
-- `const-fiber`, `merge-lower-bound` show a constant column of c merged by a constant map forces
-- N ≥ n · c, so the bound `Square` is sharp for constant positive entries.
-- The regrouping is the elementary identity behind pushforward of finite measures along a map
-- (e.g. the law of total probability); see Mac Lane, Categories for the Working Mathematician, §IX.6
-- for matrices over a semiring composing by Σ of products.
module Finite.FiberSquare where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _≤_)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin) renaming (zero to fz; suc to fs)
open import Data.Fin.Properties using (_≟_)
open import Data.Bool.Base using (if_then_else_)
open import Relation.Nullary.Decidable using (does; yes; no)
open import Relation.Binary.PropositionalEquality as PE using (_≡_; refl; cong; sym; trans; subst; cong₂)
open import Function.Base using (_∘_)
open import Algebra.Properties.Semiring.Sum NP.+-*-semiring using (sum; sum-cong-≋; ∑-comm; ∑-distrib-+; *-distribˡ-sum)

private
  _≗_ : ∀ {n} → (Fin n → ℕ) → (Fin n → ℕ) → Set
  f ≗ g = ∀ i → f i ≡ g i

  sum-cong : ∀ {n} {f g : Fin n → ℕ} → f ≗ g → sum f ≡ sum g
  sum-cong {n} = sum-cong-≋ {n}

  sum-mono : ∀ {n} {f g : Fin n → ℕ} → (∀ i → f i ≤ g i) → sum f ≤ sum g
  sum-mono {zero}  h = NP.≤-refl
  sum-mono {suc n} h = NP.+-mono-≤ (h fz) (sum-mono (h ∘ fs))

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

private
  swap3 : ∀ a b c → a * (b * c) ≡ b * (a * c)
  swap3 a b c = trans (sym (NP.*-assoc a b c)) (trans (cong (_* c) (NP.*-comm a b)) (NP.*-assoc b a c))

------------------------------------------------------------------------
-- Fibers

-- The sum of F over the fiber of g above v.
fiber : ∀ {m n} → (Fin m → Fin n) → Fin n → (Fin m → ℕ) → ℕ
fiber g v F = sum (λ y → ind (g y) v * F y)

sum-fibers : ∀ {m n} (g : Fin m → Fin n) (F : Fin m → ℕ) → sum F ≡ sum (λ v → fiber g v F)
sum-fibers g F = sym (trans (∑-comm (λ v y → ind (g y) v * F y ))
  (sum-cong (λ y → pt (g y) (λ _ → F y))))

fiber-id : ∀ {n} (v : Fin n) (F : Fin n → ℕ) → fiber (λ y → y) v F ≡ F v
fiber-id v F = trans (sum-cong (λ y → cong (λ i → i * F y) (ind-sym y v))) (pt v F)

regroup : ∀ {m n} (g : Fin m → Fin n) (φ : Fin n → ℕ) (F : Fin m → ℕ) →
  sum (λ y → φ (g y) * F y) ≡ sum (λ v → φ v * fiber g v F)
regroup g φ F = sym (trans (sum-cong (λ v → *-distribˡ-sum (φ v) (λ y → ind (g y) v * F y)))
  (trans (∑-comm (λ v y → φ v * (ind (g y) v * F y)))
    (sum-cong (λ y → trans (sum-cong (λ v → swap3 (φ v) (ind (g y) v) (F y)))
      (trans (pt (g y) (λ v → φ v * F y)) refl)))))

fiber-comp : ∀ {m n p} (g : Fin m → Fin n) (g′ : Fin n → Fin p) (w : Fin p) (F : Fin m → ℕ) →
  fiber (g′ ∘ g) w F ≡ sum (λ v → ind (g′ v) w * fiber g v F)
fiber-comp g g′ w F = sym (trans (sum-cong (λ v → *-distribˡ-sum (ind (g′ v) w) (λ y → ind (g y) v * F y)))
  (trans (∑-comm (λ v y → ind (g′ v) w * (ind (g y) v * F y)))
    (sum-cong (λ y → trans (sum-cong (λ v → swap3 (ind (g′ v) w) (ind (g y) v) (F y)))
      (pt (g y) (λ v → ind (g′ v) w * F y))))))

------------------------------------------------------------------------
-- Squares

Matrix : ℕ → ℕ → Set
Matrix m n = Fin m → Fin n → ℕ

Square : ∀ {a b c d} → (Fin a → Fin c) → (Fin b → Fin d) → Matrix a b → Matrix c d → Set
Square f g M N = ∀ x v → fiber g v (M x) ≤ N (f x) v

square-id : ∀ {a b} {M N : Matrix a b} → Square (λ x → x) (λ y → y) M N → ∀ x y → M x y ≤ N x y
square-id {M = M} {N} s x y = subst (_≤ N x y) (fiber-id y (M x)) (s x y)

vertical : ∀ {a b c d e f} {f₁ : Fin a → Fin c} {f₂ : Fin c → Fin e} {g₁ : Fin b → Fin d} {g₂ : Fin d → Fin f}
  {M : Matrix a b} {N : Matrix c d} {N′ : Matrix e f} →
  Square f₁ g₁ M N → Square f₂ g₂ N N′ → Square (f₂ ∘ f₁) (g₂ ∘ g₁) M N′
vertical {f₁ = f₁} {f₂} {g₁} {g₂} {M} {N} {N′} s t x w =
  NP.≤-trans (NP.≤-reflexive (fiber-comp g₁ g₂ w (M x)))
    (NP.≤-trans (sum-mono (λ v → NP.*-monoʳ-≤ (ind (g₂ v) w) (s x v))) (t (f₁ x) w))

-- Matrix product over ℕ.
infixl 7 _·_
_·_ : ∀ {a b c} → Matrix a b → Matrix b c → Matrix a c
(M · P) x z = sum (λ y → M x y * P y z)

horizontal : ∀ {a b c a′ b′ c′} {f : Fin a → Fin a′} {g : Fin b → Fin b′} {h : Fin c → Fin c′}
  {M : Matrix a b} {N : Matrix a′ b′} {P : Matrix b c} {Q : Matrix b′ c′} →
  Square f g M N → Square g h P Q → Square f h (M · P) (N · Q)
horizontal {f = f} {g} {h} {M} {N} {P} {Q} s t x w =
  NP.≤-trans (NP.≤-reflexive step₁)
    (NP.≤-trans (sum-mono (λ y → NP.*-monoʳ-≤ (M x y) (t y w)))
      (NP.≤-trans (NP.≤-reflexive step₂)
        (NP.≤-trans (sum-mono (λ v → NP.*-monoʳ-≤ (Q v w) (s x v)))
          (NP.≤-reflexive (sum-cong (λ v → NP.*-comm (Q v w) (N (f x) v)))))))
  where
  step₁ : fiber h w ((M · P) x) ≡ sum (λ y → M x y * fiber h w (P y))
  step₁ = trans (sum-cong (λ z → *-distribˡ-sum (ind (h z) w) (λ y → M x y * P y z)))
    (trans (∑-comm (λ z y → ind (h z) w * (M x y * P y z)))
      (sum-cong (λ y → trans (sum-cong (λ z → swap3 (ind (h z) w) (M x y) (P y z)))
        (sym (*-distribˡ-sum (M x y) (λ z → ind (h z) w * P y z))))))
  step₂ : sum (λ y → M x y * Q (g y) w) ≡ sum (λ v → Q v w * fiber g v (M x))
  step₂ = trans (sum-cong (λ y → NP.*-comm (M x y) (Q (g y) w))) (regroup g (λ v → Q v w) (M x))

------------------------------------------------------------------------
-- Merging is not free: a constant column of c merged to one point is bounded below by n · c.

const-fiber : ∀ n c → fiber {n} {1} (λ _ → fz) fz (λ _ → c) ≡ n * c
const-fiber zero c = refl
const-fiber (suc n) c = trans (cong₂ _+_ (NP.*-identityˡ c) (const-fiber n c)) refl

merge-lower-bound : ∀ {a c} n k {f : Fin a → Fin c} {N : Matrix c 1} →
  Square f (λ (_ : Fin n) → fz) (λ _ _ → k) N → ∀ x → n * k ≤ N (f x) fz
merge-lower-bound n k s x = subst (_≤ _) (const-fiber n k) (s x fz)
