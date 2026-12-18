{-# OPTIONS --safe --without-K #-}
-- Pairing monotonicity by summation by parts (report degen_semicontinu, T5).
--
-- For a table r : ℕ → ℕ → ℤ (r i j = dim (Fᵢ ∩ Gⱼ) for descending chains F, G with p and q steps) put
--   w r i j = r i j − r (i+1) j − r i (j+1) + r (i+1) (j+1)          (joint grade),
--   pair γ δ r = Σ_{i<p} Σ_{j<q} γᵢ δⱼ · w r i j                      (pairing for weights γ, δ).
-- Abel summation gives, when r vanishes on the lines i = 0, j = 0, i = p, j = q (differences of two tables with equal
-- boundary dimensions),
--   pair γ δ r = Σ_{i<p} Σ_{j<q} Δγᵢ Δδⱼ · r i j,   Δa i = a i − a (i ∸ 1)                 (`abel`).
-- So if the weights are nondecreasing and r ≥ 0 then pair γ δ r ≥ 0 (`pair-nonneg`). For two tables r₀ ≥ r_K with the
-- same boundary this is  pair r₀ ≥ pair r_K  (`pair-monotone`): the pairing rises under specialization, for arbitrary
-- (possibly negative) weights, since all boundary terms are common to both tables.
module Lattice.PairingMonotone where

open import Data.Nat.Base using (ℕ; zero; suc; pred) renaming (_≤_ to _≤ₙ_)
open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_]; _+_; _-_; _*_; _≤_; 0ℤ)
import Data.Integer.Properties as ZP
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)

Σ< : ℕ → (ℕ → ℤ) → ℤ
Σ< zero f = 0ℤ
Σ< (suc n) f = Σ< n f + f n

Σ<-cong : ∀ n {f g : ℕ → ℤ} → (∀ i → f i ≡ g i) → Σ< n f ≡ Σ< n g
Σ<-cong zero e = refl
Σ<-cong (suc n) e = cong₂ _+_ (Σ<-cong n e) (e n)

Σ<-+ : ∀ n (f g : ℕ → ℤ) → Σ< n (λ i → f i + g i) ≡ Σ< n f + Σ< n g
Σ<-+ zero f g = refl
Σ<-+ (suc n) f g = trans (cong (_+ (f n + g n)) (Σ<-+ n f g)) (lemma (Σ< n f) (Σ< n g) (f n) (g n))
  where
  lemma : ∀ a b c d → (a + b) + (c + d) ≡ (a + c) + (b + d)
  lemma = solve-∀

Σ<-swap : ∀ p q (f : ℕ → ℕ → ℤ) → Σ< p (λ i → Σ< q (f i)) ≡ Σ< q (λ j → Σ< p (λ i → f i j))
Σ<-swap zero q f = sym (Σ<-zero q)
  where
  Σ<-zero : ∀ q → Σ< q (λ _ → 0ℤ) ≡ 0ℤ
  Σ<-zero zero = refl
  Σ<-zero (suc q) = trans (cong (_+ 0ℤ) (Σ<-zero q)) refl
Σ<-swap (suc p) q f = trans (cong (_+ Σ< q (f p)) (Σ<-swap p q f))
  (sym (Σ<-+ q (λ j → Σ< p (λ i → f i j)) (f p)))

Σ<-nonneg : ∀ n {f : ℕ → ℤ} → (∀ i → 0ℤ ≤ f i) → 0ℤ ≤ Σ< n f
Σ<-nonneg zero h = ZP.≤-refl
Σ<-nonneg (suc n) h = ZP.+-mono-≤ (Σ<-nonneg n h) (h n)

Δ : (ℕ → ℤ) → ℕ → ℤ
Δ a i = a i - a (pred i)

-- One-dimensional summation by parts: Σ_{i<p} aᵢ (xᵢ − xᵢ₊₁) = a₀x₀ + Σ_{i<p} Δaᵢ xᵢ − a_{p−1} x_p.
abel₁ : ∀ p (a x : ℕ → ℤ) → Σ< p (λ i → a i * (x i - x (suc i))) ≡ a 0 * x 0 + Σ< p (λ i → Δ a i * x i) - a (pred p) * x p
abel₁ zero a x = solve-∀′ (a 0) (x 0)
  where
  solve-∀′ : ∀ u v → 0ℤ ≡ u * v + 0ℤ - u * v
  solve-∀′ = solve-∀
abel₁ (suc p) a x = trans (cong (_+ (a p * (x p - x (suc p)))) (abel₁ p a x))
  (step (a 0 * x 0) (Σ< p (λ i → Δ a i * x i)) (a (pred p)) (a p) (x p) (x (suc p)))
  where
  step : ∀ s t a1 ap xp xq → (s + t - a1 * xp) + ap * (xp - xq) ≡ s + (t + (ap - a1) * xp) - ap * xq
  step = solve-∀

Σ<-scale : ∀ n c (f : ℕ → ℤ) → Σ< n (λ i → c * f i) ≡ c * Σ< n f
Σ<-scale zero c f = sym (ZP.*-zeroʳ c)
Σ<-scale (suc n) c f = trans (cong (_+ c * f n) (Σ<-scale n c f)) (sym (ZP.*-distribˡ-+ c (Σ< n f) (f n)))

mul-nonneg : ∀ {a b} → 0ℤ ≤ a → 0ℤ ≤ b → 0ℤ ≤ a * b
mul-nonneg {+ m} {+ n} 0≤a 0≤b = ZP.*-monoʳ-≤-nonNeg (+ n) 0≤a
mul-nonneg {+ m} { -[1+ n ]} _ ()
mul-nonneg { -[1+ m ]} () _

w : (ℕ → ℕ → ℤ) → ℕ → ℕ → ℤ
w r i j = r i j - r (suc i) j - r i (suc j) + r (suc i) (suc j)

pair : ℕ → ℕ → (ℕ → ℤ) → (ℕ → ℤ) → (ℕ → ℕ → ℤ) → ℤ
pair p q γ δ r = Σ< p (λ i → Σ< q (λ j → (γ i * δ j) * w r i j))

module _ (p q : ℕ) (γ δ : ℕ → ℤ) (ρ : ℕ → ℕ → ℤ)
  (h0 : ∀ j → ρ 0 j ≡ 0ℤ) (h0′ : ∀ i → ρ i 0 ≡ 0ℤ) (hp : ∀ j → ρ p j ≡ 0ℤ) (hq : ∀ i → ρ i q ≡ 0ℤ) where

  private
    inner : ∀ i → Σ< q (λ j → (γ i * δ j) * w ρ i j) ≡ γ i * Σ< q (λ j → Δ δ j * (ρ i j - ρ (suc i) j))
    inner i = trans (Σ<-cong q pt) (trans (Σ<-scale q (γ i) (λ j → δ j * (x j - x (suc j))))
      (cong (γ i *_) (trans (abel₁ q δ x) bdry)))
      where
      x : ℕ → ℤ
      x j = ρ i j - ρ (suc i) j
      ptring : ∀ g d a b c e → (g * d) * (a - b - c + e) ≡ g * (d * ((a - b) - (c - e)))
      ptring = solve-∀
      pt : ∀ j → (γ i * δ j) * w ρ i j ≡ γ i * (δ j * (x j - x (suc j)))
      pt j = ptring (γ i) (δ j) (ρ i j) (ρ (suc i) j) (ρ i (suc j)) (ρ (suc i) (suc j))
      x-q : x q ≡ 0ℤ
      x-q = cong₂ _-_ (hq i) (hq (suc i))
      x0 : x 0 ≡ 0ℤ
      x0 = cong₂ _-_ (h0′ i) (h0′ (suc i))
      fin′ : ∀ a s dq → a * 0ℤ + s - dq * 0ℤ ≡ s
      fin′ = solve-∀
      bdry : δ 0 * x 0 + Σ< q (λ j → Δ δ j * x j) - δ (pred q) * x q ≡ Σ< q (λ j → Δ δ j * x j)
      bdry = trans (cong₂ (λ u v → δ 0 * u + Σ< q (λ j → Δ δ j * x j) - δ (pred q) * v) x0 x-q) (fin′ (δ 0) _ (δ (pred q)))

    -- for fixed j: Σ_i γᵢ (ρᵢⱼ − ρᵢ₊₁ⱼ) = Σ_i Δγᵢ ρᵢⱼ.
    col : ∀ j → Σ< p (λ i → γ i * (ρ i j - ρ (suc i) j)) ≡ Σ< p (λ i → Δ γ i * ρ i j)
    col j = trans (abel₁ p γ (λ i → ρ i j)) (trans (cong₂ (λ u v → γ 0 * u + Σ< p (λ i → Δ γ i * ρ i j) - γ (pred p) * v) (h0 j) (hp j)) (fin′ (γ 0) _ (γ (pred p))))
      where
      fin′ : ∀ a s dq → a * 0ℤ + s - dq * 0ℤ ≡ s
      fin′ = solve-∀

  abel : pair p q γ δ ρ ≡ Σ< q (λ j → Σ< p (λ i → (Δ δ j * Δ γ i) * ρ i j))
  abel = trans s1 (trans s2 (trans s3 s4))
    where
    rearr : ∀ g d a b → g * (d * (a - b)) ≡ d * (g * (a - b))
    rearr = solve-∀
    -- inner sums
    s1 : pair p q γ δ ρ ≡ Σ< p (λ i → γ i * Σ< q (λ j → Δ δ j * (ρ i j - ρ (suc i) j)))
    s1 = Σ<-cong p inner
    -- distribute γ i into the inner sum, then swap the two sums
    s2 : Σ< p (λ i → γ i * Σ< q (λ j → Δ δ j * (ρ i j - ρ (suc i) j)))
         ≡ Σ< q (λ j → Σ< p (λ i → γ i * (Δ δ j * (ρ i j - ρ (suc i) j))))
    s2 = trans (Σ<-cong p (λ i → sym (Σ<-scale q (γ i) (λ j → Δ δ j * (ρ i j - ρ (suc i) j)))))
               (Σ<-swap p q (λ i j → γ i * (Δ δ j * (ρ i j - ρ (suc i) j))))
    -- for fixed j: pull Δδⱼ out and apply the column identity
    colj : ∀ j → Σ< p (λ i → γ i * (Δ δ j * (ρ i j - ρ (suc i) j))) ≡ Σ< p (λ i → (Δ δ j * Δ γ i) * ρ i j)
    colj j = trans (Σ<-cong p (λ i → rearr (γ i) (Δ δ j) (ρ i j) (ρ (suc i) j)))
      (trans (Σ<-scale p (Δ δ j) (λ i → γ i * (ρ i j - ρ (suc i) j)))
        (trans (cong (Δ δ j *_) (col j))
          (trans (sym (Σ<-scale p (Δ δ j) (λ i → Δ γ i * ρ i j)))
            (Σ<-cong p (λ i → sym (ZP.*-assoc (Δ δ j) (Δ γ i) (ρ i j)))))))
    s3 : Σ< q (λ j → Σ< p (λ i → γ i * (Δ δ j * (ρ i j - ρ (suc i) j)))) ≡ Σ< q (λ j → Σ< p (λ i → (Δ δ j * Δ γ i) * ρ i j))
    s3 = Σ<-cong q colj
    s4 : Σ< q (λ j → Σ< p (λ i → (Δ δ j * Δ γ i) * ρ i j)) ≡ Σ< q (λ j → Σ< p (λ i → (Δ δ j * Δ γ i) * ρ i j))
    s4 = refl

  -- Nonnegative differences and nondecreasing weights give a nonnegative pairing.
  pair-nonneg : (∀ i → 0ℤ ≤ Δ γ i) → (∀ j → 0ℤ ≤ Δ δ j) → (∀ i j → 0ℤ ≤ ρ i j) → 0ℤ ≤ pair p q γ δ ρ
  pair-nonneg hγ hδ hρ = subst (0ℤ ≤_) (sym abel)
    (Σ<-nonneg q (λ j → Σ<-nonneg p (λ i → mul-nonneg (mul-nonneg (hδ j) (hγ i)) (hρ i j))))
    where open import Relation.Binary.PropositionalEquality using (subst)

module _ (p q : ℕ) (γ δ : ℕ → ℤ) where

  pair-ext : ∀ {r r′ : ℕ → ℕ → ℤ} → (∀ i j → r i j ≡ r′ i j) → pair p q γ δ r ≡ pair p q γ δ r′
  pair-ext e = Σ<-cong p (λ i → Σ<-cong q (λ j →
    cong ((γ i * δ j) *_) (cong₂ _+_ (cong₂ _-_ (cong₂ _-_ (e i j) (e (suc i) j)) (e i (suc j))) (e (suc i) (suc j)))))

  pair-add : ∀ (b ρ : ℕ → ℕ → ℤ) → pair p q γ δ (λ i j → b i j + ρ i j) ≡ pair p q γ δ b + pair p q γ δ ρ
  pair-add b ρ = trans (Σ<-cong p inner1) (Σ<-+ p (λ i → Σ< q (λ j → (γ i * δ j) * w b i j)) (λ i → Σ< q (λ j → (γ i * δ j) * w ρ i j)))
    where
    split : ∀ g b1 b2 b3 b4 r1 r2 r3 r4 →
      g * ((b1 + r1) - (b2 + r2) - (b3 + r3) + (b4 + r4)) ≡ g * (b1 - b2 - b3 + b4) + g * (r1 - r2 - r3 + r4)
    split = solve-∀
    inner1 : ∀ i → Σ< q (λ j → (γ i * δ j) * w (λ i j → b i j + ρ i j) i j)
                 ≡ Σ< q (λ j → (γ i * δ j) * w b i j) + Σ< q (λ j → (γ i * δ j) * w ρ i j)
    inner1 i = trans (Σ<-cong q (λ j → split (γ i * δ j) (b i j) (b (suc i) j) (b i (suc j)) (b (suc i) (suc j))
                                   (ρ i j) (ρ (suc i) j) (ρ i (suc j)) (ρ (suc i) (suc j))))
      (Σ<-+ q (λ j → (γ i * δ j) * w b i j) (λ j → (γ i * δ j) * w ρ i j))

  -- Specialization raises the pairing: equal boundary dimensions, larger interior dimensions, nondecreasing weights
  -- (the weights may be negative).
  pair-monotone : ∀ (a b : ℕ → ℕ → ℤ) →
    (∀ j → a 0 j ≡ b 0 j) → (∀ i → a i 0 ≡ b i 0) → (∀ j → a p j ≡ b p j) → (∀ i → a i q ≡ b i q) →
    (∀ i → 0ℤ ≤ Δ γ i) → (∀ j → 0ℤ ≤ Δ δ j) → (∀ i j → b i j ≤ a i j) →
    pair p q γ δ b ≤ pair p q γ δ a
  pair-monotone a b e0 e0′ ep eq hγ hδ ab =
    subst₂ _≤_ (ZP.+-identityʳ _) (sym (trans (pair-ext (λ i j → sym (back i j))) (pair-add b ρ)))
      (ZP.+-monoʳ-≤ (pair p q γ δ b) (pair-nonneg p q γ δ ρ (λ j → sub0 (e0 j)) (λ i → sub0 (e0′ i)) (λ j → sub0 (ep j)) (λ i → sub0 (eq i)) hγ hδ (λ i j → ZP.i≤j⇒0≤j-i (ab i j))))
    where
    open import Relation.Binary.PropositionalEquality using (subst₂)
    ρ : ℕ → ℕ → ℤ
    ρ i j = a i j - b i j
    sub0 : ∀ {x y : ℤ} → x ≡ y → x - y ≡ 0ℤ
    sub0 e = ZP.i≡j⇒i-j≡0 e
    back : ∀ i j → b i j + ρ i j ≡ a i j
    back i j = back′ (b i j) (a i j)
      where
      back′ : ∀ u v → u + (v - u) ≡ v
      back′ = solve-∀

-- Consequences with constant norms nf, ng (T5(3), T5(4)): D₂ = nf + ng − 2P falls and the opposition defect
-- nf + ng + 2P rises when the pairing P rises.
D₂ opp : ℤ → ℤ → ℤ → ℤ
D₂ nf ng P = nf + ng - (+ 2) * P
opp nf ng P = nf + ng + (+ 2) * P

D₂-antitone : ∀ nf ng {P P′} → P ≤ P′ → D₂ nf ng P′ ≤ D₂ nf ng P
D₂-antitone nf ng {P} {P′} le = ZP.+-monoʳ-≤ (nf + ng) (ZP.neg-mono-≤ (ZP.*-monoˡ-≤-nonNeg (+ 2) le))

opp-monotone : ∀ nf ng {P P′} → P ≤ P′ → opp nf ng P ≤ opp nf ng P′
opp-monotone nf ng {P} {P′} le = ZP.+-monoʳ-≤ (nf + ng) (ZP.*-monoˡ-≤-nonNeg (+ 2) le)
