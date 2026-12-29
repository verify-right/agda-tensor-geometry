{-# OPTIONS --safe --without-K #-}
-- Gibbs' inequality in integer form.
--
-- Statement.  For counts m : Fin a → ℕ with N = Σ m and weights q : Fin a → ℕ with Σ q ≤ D,
--   N^N · ∏ q_α^{m_α}  ≤  D^N · ∏ m_α^{m_α}.
-- Dividing by N^N·∏ m^m this is  exp(-N·H(m/N)) · ∏ (q_α/D)^{m_α·…} ≤ 1, that is
-- Σ P_α log(Q_α/P_α) ≤ 0 for P = m/N and Q = q/D (Gibbs / non-negativity of relative entropy).
--
-- Proof idea.  Write the multiset with m_α copies of α as a word of length N and apply integer
-- AM–GM (Algebra.AMGM.amgm) to the N numbers y_α = q_α · L/m_α, where L = ∏ max(1,m_α).
-- Their sum is at most L·D and their product, times ∏ m^m, is ∏ q^m · L^N.  Cancel L^N.
-- Source: Csiszár–Körner, Information Theory, Lemma 1.4 (log-sum / Gibbs), via the
-- arithmetic–geometric mean inequality.
module Arithmetic.EntropyGibbs where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _^_; _≤_; z≤n; NonZero)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin) renaming (zero to fz; suc to fs)
open import Function.Base using (_∘_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
import Algebra.AMGM as AM
open import Arithmetic.MixedRadixGraph using (sum; sum-cong)

Π : ∀ {a} → (Fin a → ℕ) → ℕ
Π {zero} f = 1
Π {suc a} f = f fz * Π (f ∘ fs)

Π-cong : ∀ {a} {f g : Fin a → ℕ} → (∀ i → f i ≡ g i) → Π f ≡ Π g
Π-cong {zero} h = refl
Π-cong {suc a} h = cong₂ _*_ (h fz) (Π-cong (h ∘ fs))

amgm-Π : ∀ r (x : Fin r → ℕ) → r ^ r * Π x ≤ sum x ^ r
amgm-Π r x = NP.≤-trans (NP.≤-reflexive (cong (r ^ r *_) (sym (pe r x)))) (NP.≤-trans (AM.amgm r x) (NP.≤-reflexive (cong (_^ r) (se r x))))
  where
  pe : ∀ r (x : Fin r → ℕ) → AM.prod x ≡ Π x
  pe zero x = refl
  pe (suc r) x = cong (x fz *_) (pe r (x ∘ fs))
  se : ∀ r (x : Fin r → ℕ) → AM.sum x ≡ sum x
  se zero x = refl
  se (suc r) x = cong (x fz +_) (se r (x ∘ fs))

------------------------------------------------------------------------
-- The word with m α copies of each letter α

open import Data.Vec.Base using (Vec; []; _∷_; _++_; map; replicate; lookup)

expand : ∀ {a} (m : Fin a → ℕ) → Vec (Fin a) (sum m)
expand {zero} m = []
expand {suc a} m = replicate (m fz) fz ++ map fs (expand (m ∘ fs))

PV SV : ∀ {A : Set} {n : ℕ} → (A → ℕ) → Vec A n → ℕ
PV g [] = 1
PV g (x ∷ v) = g x * PV g v
SV g [] = 0
SV g (x ∷ v) = g x + SV g v

PV-lookup : ∀ {A : Set} {n : ℕ} (g : A → ℕ) (v : Vec A n) → Π (λ i → g (lookup v i)) ≡ PV g v
PV-lookup g [] = refl
PV-lookup g (x ∷ v) = cong (g x *_) (PV-lookup g v)

SV-lookup : ∀ {A : Set} {n : ℕ} (g : A → ℕ) (v : Vec A n) → sum (λ i → g (lookup v i)) ≡ SV g v
SV-lookup g [] = refl
SV-lookup g (x ∷ v) = cong (g x +_) (SV-lookup g v)

amgm-V : ∀ {A : Set} {n : ℕ} (g : A → ℕ) (v : Vec A n) → n ^ n * PV g v ≤ SV g v ^ n
amgm-V {n = n} g v = NP.≤-trans (NP.≤-reflexive (cong (n ^ n *_) (sym (PV-lookup g v))))
  (NP.≤-trans (amgm-Π n (λ i → g (lookup v i))) (NP.≤-reflexive (cong (_^ n) (SV-lookup g v))))

PV-++ : ∀ {A : Set} {m n : ℕ} (g : A → ℕ) (u : Vec A m) (v : Vec A n) → PV g (u ++ v) ≡ PV g u * PV g v
PV-++ g [] v = sym (NP.*-identityˡ _)
PV-++ g (x ∷ u) v = trans (cong (g x *_) (PV-++ g u v)) (sym (NP.*-assoc (g x) _ _))

SV-++ : ∀ {A : Set} {m n : ℕ} (g : A → ℕ) (u : Vec A m) (v : Vec A n) → SV g (u ++ v) ≡ SV g u + SV g v
SV-++ g [] v = refl
SV-++ g (x ∷ u) v = trans (cong (g x +_) (SV-++ g u v)) (sym (NP.+-assoc (g x) _ _))

PV-replicate : ∀ {A : Set} (g : A → ℕ) k (x : A) → PV g (replicate k x) ≡ g x ^ k
PV-replicate g zero x = refl
PV-replicate g (suc k) x = cong (g x *_) (PV-replicate g k x)

SV-replicate : ∀ {A : Set} (g : A → ℕ) k (x : A) → SV g (replicate k x) ≡ k * g x
SV-replicate g zero x = refl
SV-replicate g (suc k) x = cong (g x +_) (SV-replicate g k x)

PV-map : ∀ {A B : Set} {n : ℕ} (f : A → B) (g : B → ℕ) (v : Vec A n) → PV g (map f v) ≡ PV (g ∘ f) v
PV-map f g [] = refl
PV-map f g (x ∷ v) = cong (g (f x) *_) (PV-map f g v)

SV-map : ∀ {A B : Set} {n : ℕ} (f : A → B) (g : B → ℕ) (v : Vec A n) → SV g (map f v) ≡ SV (g ∘ f) v
SV-map f g [] = refl
SV-map f g (x ∷ v) = cong (g (f x) +_) (SV-map f g v)

PV-expand : ∀ {a} (m : Fin a → ℕ) (g : Fin a → ℕ) → PV g (expand m) ≡ Π (λ α → g α ^ m α)
PV-expand {zero} m g = refl
PV-expand {suc a} m g = trans (PV-++ g (replicate (m fz) fz) (map fs (expand (m ∘ fs))))
  (cong₂ _*_ (PV-replicate g (m fz) fz) (trans (PV-map fs g (expand (m ∘ fs))) (PV-expand (m ∘ fs) (g ∘ fs))))

SV-expand : ∀ {a} (m : Fin a → ℕ) (g : Fin a → ℕ) → SV g (expand m) ≡ sum (λ α → m α * g α)
SV-expand {zero} m g = refl
SV-expand {suc a} m g = trans (SV-++ g (replicate (m fz) fz) (map fs (expand (m ∘ fs))))
  (cong₂ _+_ (SV-replicate g (m fz) fz) (trans (SV-map fs g (expand (m ∘ fs))) (SV-expand (m ∘ fs) (g ∘ fs))))

------------------------------------------------------------------------
-- Products over Fin

open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.Nat.Divisibility using (_∣_; divides; ∣-trans; m∣m*n; n∣m*n)
open import Data.Product.Base using (_,_; ∃; proj₁; proj₂)
open import Arithmetic.MixedRadixGraph using (sum-scale; sum-zero)

Π-mul : ∀ {a} (f g : Fin a → ℕ) → Π (λ i → f i * g i) ≡ Π f * Π g
Π-mul {zero} f g = refl
Π-mul {suc a} f g = trans (cong (f fz * g fz *_) (Π-mul (f ∘ fs) (g ∘ fs))) (medial (f fz) (g fz) (Π (f ∘ fs)) (Π (g ∘ fs)))
  where
  medial : ∀ a b c d → a * b * (c * d) ≡ a * c * (b * d)
  medial = solve-∀

Π-pow : ∀ {a} (L : ℕ) (m : Fin a → ℕ) → Π (λ α → L ^ m α) ≡ L ^ sum m
Π-pow {zero} L m = refl
Π-pow {suc a} L m = trans (cong (L ^ m fz *_) (Π-pow L (m ∘ fs))) (sym (NP.^-distribˡ-+-* L (m fz) (sum (m ∘ fs))))

Π-nonzero : ∀ {a} (f : Fin a → ℕ) → (∀ i → NonZero (f i)) → NonZero (Π f)
Π-nonzero {zero} f h = _
Π-nonzero {suc a} f h = NP.m*n≢0 (f fz) (Π (f ∘ fs)) {{h fz}} {{Π-nonzero (f ∘ fs) (h ∘ fs)}}

Π-div : ∀ {a} (f : Fin a → ℕ) (α : Fin a) → f α ∣ Π f
Π-div {suc a} f fz = m∣m*n (Π (f ∘ fs))
Π-div {suc a} f (fs α) = ∣-trans (Π-div (f ∘ fs) α) (n∣m*n (f fz))

max1 : ℕ → ℕ
max1 zero = 1
max1 (suc k) = suc k

max1-nz : ∀ k → NonZero (max1 k)
max1-nz zero = _
max1-nz (suc k) = _

-- Termwise identity: (q·c)^m · m^m = q^m · L^m when L = c · max1 m.
term : ∀ q c m L → L ≡ c * max1 m → (q * c) ^ m * m ^ m ≡ q ^ m * L ^ m
term q c zero L e = refl
term q c (suc k) L e = trans (sym (NP.^-distribʳ-* (suc k) (q * c) (suc k)))
  (trans (cong (_^ suc k) (reorder q c (suc k))) (trans (cong (λ t → (q * t) ^ suc k) (sym e)) (NP.^-distribʳ-* (suc k) q L)))
  where
  reorder : ∀ q c m → q * c * m ≡ q * (c * m)
  reorder = NP.*-assoc

-- m · c ≤ L.
mc≤L : ∀ c m L → L ≡ c * max1 m → m * c ≤ L
mc≤L c zero L e = z≤n
mc≤L c (suc k) L e = NP.≤-reflexive (trans (NP.*-comm (suc k) c) (sym e))

-- Gibbs' inequality in integer form: ∏ q^m / ∏ m^m ≤ (D/N)^N, i.e. N^N ∏ q^m ≤ D^N ∏ m^m, whenever Σ q ≤ D.
wit : ∀ {x L} → x ∣ L → ℕ
wit (divides c _) = c

wit-eq : ∀ {x L} (d : x ∣ L) → L ≡ wit d * x
wit-eq (divides c eq) = eq

sum-mono : ∀ {k} {f g : Fin k → ℕ} → (∀ e → f e ≤ g e) → sum f ≤ sum g
sum-mono {zero} h = z≤n
sum-mono {suc k} h = NP.+-mono-≤ (h fz) (sum-mono (h ∘ fs))

gibbs : ∀ {a} (m q : Fin a → ℕ) (D : ℕ) → sum q ≤ D
  → sum m ^ sum m * Π (λ α → q α ^ m α) ≤ D ^ sum m * Π (λ α → m α ^ m α)
gibbs {a} m q D hD = NP.*-cancelˡ-≤ (L ^ N) {{NP.m^n≢0 L N {{Lnz}}}} final
  where
  N = sum m
  L = Π (λ α → max1 (m α))
  Lnz : NonZero L
  Lnz = Π-nonzero _ (λ α → max1-nz (m α))
  d : ∀ α → max1 (m α) ∣ L
  d α = Π-div (λ β → max1 (m β)) α
  c : Fin a → ℕ
  c α = wit (d α)
  y : Fin a → ℕ
  y α = q α * c α
  Mm = Π (λ α → m α ^ m α)
  Q = Π (λ α → q α ^ m α)
  X = Π (λ α → y α ^ m α)
  key : X * Mm ≡ Q * L ^ N
  key = trans (sym (Π-mul (λ α → y α ^ m α) (λ α → m α ^ m α)))
    (trans (Π-cong (λ α → term (q α) (c α) (m α) L (wit-eq (d α))))
      (trans (Π-mul (λ α → q α ^ m α) (λ α → L ^ m α)) (cong (Q *_) (Π-pow L m))))
  shuf : ∀ a b c → a * (b * c) ≡ b * (a * c)
  shuf = solve-∀
  S≤ : sum (λ α → m α * y α) ≤ L * D
  S≤ = NP.≤-trans
    (sum-mono {f = λ α → m α * y α} {g = λ α → q α * L}
      (λ α → NP.≤-trans (NP.≤-reflexive (shuf (m α) (q α) (c α)))
                       (NP.*-monoʳ-≤ (q α) (mc≤L (c α) (m α) L (wit-eq (d α))))))
    (NP.≤-trans (NP.≤-reflexive (trans (sum-cong (λ α → NP.*-comm (q α) L)) (sum-scale L q)))
               (NP.*-monoʳ-≤ L hD))
  A : N ^ N * X ≤ (L * D) ^ N
  A = NP.≤-trans
    (NP.≤-trans (NP.≤-reflexive (cong (N ^ N *_) (sym (PV-expand m y)))) (amgm-V y (expand m)))
    (NP.≤-trans (NP.≤-reflexive (cong (_^ N) (SV-expand m y))) (NP.^-monoˡ-≤ N S≤))
  eq₁ : L ^ N * (N ^ N * Q) ≡ N ^ N * (X * Mm)
  eq₁ = trans (shuf (L ^ N) (N ^ N) Q) (cong (N ^ N *_) (trans (NP.*-comm (L ^ N) Q) (sym key)))
  eq₂ : (N ^ N * X) * Mm ≡ N ^ N * (X * Mm)
  eq₂ = NP.*-assoc (N ^ N) X Mm
  eq₃ : (L * D) ^ N * Mm ≡ L ^ N * (D ^ N * Mm)
  eq₃ = trans (cong (_* Mm) (NP.^-distribʳ-* N L D)) (NP.*-assoc (L ^ N) (D ^ N) Mm)
  final : L ^ N * (N ^ N * Q) ≤ L ^ N * (D ^ N * Mm)
  final = NP.≤-trans (NP.≤-reflexive (trans eq₁ (sym eq₂)))
            (NP.≤-trans (NP.*-monoˡ-≤ Mm A) (NP.≤-reflexive eq₃))
