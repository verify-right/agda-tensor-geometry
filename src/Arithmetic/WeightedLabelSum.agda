{-# OPTIONS --safe --without-K #-}
-- A termination measure for relabellings: Σ_b label(b)·weight(b).
--
-- Exchanging two consecutive labels n and n+1 between boxes p and q changes the weighted sum by
-- weight(p) − weight(q) (`exchange-decreases`).  If weight(p) < weight(q) the sum drops strictly.  Choosing the weight
-- as d − u(b) for a target labelling u, an exchange that corrects an inverted pair (u(p) > u(q)) lowers the measure;
-- `Arithmetic.StandardTableauPaths` uses this to terminate.
module Arithmetic.WeightedLabelSum where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _*_; _<_)
import Data.Nat.Properties as NP
open import Data.Nat.Solver using (module +-*-Solver)
open import Data.Fin.Base using (Fin; zero; suc)
open import Relation.Nullary using (¬_)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)

open +-*-Solver using (solve; _:=_; _:+_; _:*_; con)

Σℕ : ∀ {n} → (Fin n → ℕ) → ℕ
Σℕ {zero} f = 0
Σℕ {suc n} f = f zero + Σℕ (λ i → f (suc i))

Σ-cong : ∀ {n} {f g : Fin n → ℕ} → (∀ i → f i ≡ g i) → Σℕ f ≡ Σℕ g
Σ-cong {zero} h = refl
Σ-cong {suc n} h = cong₂ _+_ (h zero) (Σ-cong (λ i → h (suc i)))

-- Changing f at one point p to g p changes the sum by g p − f p.
one-point : ∀ {n} (f g : Fin n → ℕ) (p : Fin n) → (∀ b → ¬ b ≡ p → f b ≡ g b) → Σℕ g + f p ≡ Σℕ f + g p
one-point f g zero h = trans (cong (λ s → (g zero + s) + f zero) (sym tails))
  (trans (solve 3 (λ a b c → (a :+ b) :+ c := (c :+ b) :+ a) refl (g zero) (Σℕ (λ i → f (suc i))) (f zero))
         (cong (λ s → (f zero + Σℕ (λ i → f (suc i))) + s) refl))
  where
  tails : Σℕ (λ i → f (suc i)) ≡ Σℕ (λ i → g (suc i))
  tails = Σ-cong (λ i → h (suc i) (λ ()))
one-point f g (suc p) h = trans (cong (λ s → (s + Σℕ (λ i → g (suc i))) + f (suc p)) (sym (h zero (λ ()))))
  (trans (NP.+-assoc (f zero) (Σℕ (λ i → g (suc i))) (f (suc p)))
  (trans (cong (f zero +_) (one-point (λ i → f (suc i)) (λ i → g (suc i)) p (λ b ne → h (suc b) (λ { refl → ne refl }))))
  (sym (NP.+-assoc (f zero) (Σℕ (λ i → f (suc i))) (g (suc p))))))

-- Changing f at two distinct points.
two-point : ∀ {n} (f g : Fin n → ℕ) (p q : Fin n) → ¬ p ≡ q → (∀ b → ¬ b ≡ p → ¬ b ≡ q → f b ≡ g b) →
  Σℕ g + f p + f q ≡ Σℕ f + g p + g q
two-point f g zero zero ne h = ⊥-elim (ne refl)
two-point f g zero (suc q) ne h =
  trans (solve 4 (λ g0 s f0 fq → ((g0 :+ s) :+ f0) :+ fq := (g0 :+ f0) :+ (s :+ fq)) refl (g zero) (Σℕ g′) (f zero) (f (suc q)))
  (trans (cong₂ _+_ (NP.+-comm (g zero) (f zero)) tail)
         (solve 4 (λ f0 g0 s gq → (f0 :+ g0) :+ (s :+ gq) := ((f0 :+ s) :+ g0) :+ gq) refl (f zero) (g zero) (Σℕ f′) (g (suc q))))
  where
  f′ g′ : Fin _ → ℕ
  f′ i = f (suc i)
  g′ i = g (suc i)
  tail : Σℕ g′ + f (suc q) ≡ Σℕ f′ + g (suc q)
  tail = one-point f′ g′ q (λ b ne → h (suc b) (λ ()) (λ { refl → ne refl }))
two-point f g (suc p) zero ne h =
  trans (solve 3 (λ s a b → (s :+ a) :+ b := (s :+ b) :+ a) refl (Σℕ g) (f (suc p)) (f zero))
  (trans (two-point f g zero (suc p) (λ ()) (λ b nb₁ nb₂ → h b nb₂ nb₁))
         (solve 3 (λ s a b → (s :+ b) :+ a := (s :+ a) :+ b) refl (Σℕ f) (g (suc p)) (g zero)))
two-point f g (suc p) (suc q) ne h =
  trans (solve 4 (λ f0 s a b → ((f0 :+ s) :+ a) :+ b := f0 :+ ((s :+ a) :+ b)) refl (g zero) (Σℕ g′) (f (suc p)) (f (suc q)))
  (trans (cong₂ _+_ (h zero (λ ()) (λ ()) ⁻¹′) rec)
         (solve 4 (λ f0 s a b → f0 :+ ((s :+ a) :+ b) := ((f0 :+ s) :+ a) :+ b) refl (f zero) (Σℕ f′) (g (suc p)) (g (suc q))))
  where
  f′ g′ : Fin _ → ℕ
  f′ i = f (suc i)
  g′ i = g (suc i)
  _⁻¹′ = sym
  rec : Σℕ g′ + f (suc p) + f (suc q) ≡ Σℕ f′ + g (suc p) + g (suc q)
  rec = two-point f′ g′ p q (λ e → ne (cong suc e)) (λ b nb₁ nb₂ → h (suc b) (λ { refl → nb₁ refl }) (λ { refl → nb₂ refl }))

-- Exchanging the consecutive labels m (at p) and m + 1 (at q) lowers the weighted sum when w p < w q.
exchange-decreases : ∀ {n} (t t′ w : Fin n → ℕ) (p q : Fin n) (m : ℕ) → ¬ p ≡ q →
  t p ≡ m → t q ≡ suc m → t′ p ≡ suc m → t′ q ≡ m → (∀ b → ¬ b ≡ p → ¬ b ≡ q → t b ≡ t′ b) → w p < w q →
  Σℕ (λ b → t′ b * w b) < Σℕ (λ b → t b * w b)
exchange-decreases t t′ w p q m ne tp tq t′p t′q rest wpq = NP.+-cancelʳ-< (w q) _ _ lt
  where
  S′ = Σℕ (λ b → t′ b * w b)
  S = Σℕ (λ b → t b * w b)
  H : S′ + t p * w p + t q * w q ≡ S + t′ p * w p + t′ q * w q
  H = two-point (λ b → t b * w b) (λ b → t′ b * w b) p q ne (λ b nb₁ nb₂ → cong (_* w b) (rest b nb₁ nb₂))
  H′ : (S′ + w q) + (m * w p + m * w q) ≡ (S + w p) + (m * w p + m * w q)
  H′ = trans (solve 4 (λ s m wp wq → (s :+ wq) :+ (m :* wp :+ m :* wq) := s :+ m :* wp :+ (con 1 :+ m) :* wq) refl S′ m (w p) (w q))
       (trans (subst′ H)
         (solve 4 (λ s m wp wq → s :+ (con 1 :+ m) :* wp :+ m :* wq := (s :+ wp) :+ (m :* wp :+ m :* wq)) refl S m (w p) (w q)))
    where
    subst′ : S′ + t p * w p + t q * w q ≡ S + t′ p * w p + t′ q * w q → S′ + m * w p + (suc m) * w q ≡ S + (suc m) * w p + m * w q
    subst′ e = trans (cong₂ (λ a b → S′ + a * w p + b * w q) (sym tp) (sym tq)) (trans e (cong₂ (λ a b → S + a * w p + b * w q) t′p t′q))
  eq : S′ + w q ≡ S + w p
  eq = NP.+-cancelʳ-≡ (m * w p + m * w q) (S′ + w q) (S + w p) H′
  lt : S′ + w q < S + w q
  lt = subst (_< S + w q) (sym eq) (NP.+-monoʳ-< S wpq)
