{-# OPTIONS --safe --without-K #-}
-- Layer-cake (threshold) decomposition of graded flags with natural grades.
--
-- A flag is a chain C₀ ≤ … ≤ C_p with grades n₀ ≥ n₁ ≥ … ≥ n_{p−1}, nᵢ ≤ W. The threshold-s
-- piece (s = 1,…,W) is C_{cnt s}, cnt s = #{i : s ≤ nᵢ}; since the grades decrease, {i : s ≤ nᵢ}
-- is an initial segment (`cnt-prefix`). Then for any sequence Φ (a degree along the chain)
--     Σᵢ (L + nᵢ)(Φ(i+1) − Φ i) = L (Φ p − Φ 0) + Σ_{s=1}^{W} (Φ(cnt s) − Φ 0)        (`stair`)
-- and, for two flags with a joint table m and rectangular sums `rect`,
--     Σ_s [rect(cnt s, q) + rect(p, cnt′ s) − 2·rect(cnt s, cnt′ s)] = Σᵢⱼ mᵢⱼ·|nᵢ − n′ⱼ|   (`distance-sum`).
-- The left side is the total rank distance of the threshold pieces (`HN.StabilityLipschitz`).
module HN.LayerCake where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _⊓_; z≤n; s≤s; _∸_) renaming (_<_ to _<ₙ_; _≤_ to _≤ₙ_; _+_ to _+ₙ_; _*_ to _*ₙ_)
open import Data.Nat.Properties as ℕP using (_≤?_; <-cmp; ≤-refl; ≤-trans)
open import Data.Integer.Base using (ℤ; +_; _+_; _-_; _*_; 0ℤ)
open import Data.Integer.Properties using (pos-+; pos-*)
open import Data.Integer.Tactic.RingSolver
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Nullary using (yes; no)
open import Relation.Binary using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality as PE using (_≡_)
open import Finite.SumZ
open import Lattice.JointGrade using (sumN; rect)

-- ℕ-valued indicator of s ≤ x
b : ℕ → ℕ → ℕ
b s x with s ≤? x
... | yes _ = 1
... | no _ = 0

b-yes : ∀ {s x} → s ≤ₙ x → b s x ≡ 1
b-yes {s} {x} le with s ≤? x
... | yes _ = PE.refl
... | no ¬le = ⊥-elim (¬le le)

b-no : ∀ {s x} → (s ≤ₙ x → ⊥) → b s x ≡ 0
b-no {s} {x} ¬le with s ≤? x
... | yes le = ⊥-elim (¬le le)
... | no _ = PE.refl

b≤1 : ∀ s x → b s x ≤ₙ 1
b≤1 s x with s ≤? x
... | yes _ = ≤-refl
... | no _ = z≤n

-- number of grades ≥ s among the first p
cnt : (ℕ → ℕ) → ℕ → ℕ → ℕ
cnt n s p = sumN p (λ i → b s (n i))

cnt≤ : ∀ n s p → cnt n s p ≤ₙ p
cnt≤ n s zero = z≤n
cnt≤ n s (suc p) = ≤-trans (ℕP.+-mono-≤ (cnt≤ n s p) (b≤1 s (n p))) (ℕP.≤-reflexive (ℕP.+-comm p 1))

-- decreasing grades
Dec : (ℕ → ℕ) → Set
Dec n = ∀ k → n (suc k) ≤ₙ n k

dec-≤ : ∀ {n} → Dec n → ∀ i p → i ≤ₙ p → n p ≤ₙ n i
dec-≤ d i zero z≤n = ≤-refl
dec-≤ d zero (suc p) z≤n = ≤-trans (d p) (dec-≤ d zero p z≤n)
dec-≤ d (suc i) (suc p) (s≤s le) = dec-≤ (λ k → d (suc k)) i p le

cnt-full : ∀ n s p → (∀ i → i <ₙ p → s ≤ₙ n i) → cnt n s p ≡ p
cnt-full n s zero _ = PE.refl
cnt-full n s (suc p) h = PE.trans (PE.cong₂ _+ₙ_ (cnt-full n s p (λ i lt → h i (ℕP.m<n⇒m<1+n lt))) (b-yes (h p (ℕP.n<1+n p)))) (ℕP.+-comm p 1)

cnt-suc : ∀ n s p → cnt n s (suc p) ≡ cnt n s p +ₙ b s (n p)
cnt-suc n s p = PE.refl

-- the grades ≥ s form an initial segment
cnt-prefix : ∀ {n} → Dec n → ∀ s p i → i <ₙ p → (i <ₙ cnt n s p → s ≤ₙ n i) × (s ≤ₙ n i → i <ₙ cnt n s p)
cnt-prefix d s zero i ()
cnt-prefix {n} d s (suc p) i i<sp = dispatch (s ≤? n p)
  where
  dispatch : _ → (i <ₙ cnt n s (suc p) → s ≤ₙ n i) × (s ≤ₙ n i → i <ₙ cnt n s (suc p))
  dispatch (yes sp) = (λ _ → ≤-trans sp (dec-≤ d i p (ℕP.≤-pred i<sp))) , (λ _ → PE.subst (i <ₙ_) (PE.sym full) i<sp)
    where full : cnt n s (suc p) ≡ suc p
          full = PE.trans (cnt-suc n s p) (PE.trans (PE.cong₂ _+ₙ_ (cnt-full n s p (λ k k<p → ≤-trans sp (dec-≤ d k p (ℕP.<⇒≤ k<p)))) (b-yes sp)) (ℕP.+-comm p 1))
  dispatch (no ¬sp) = go (<-cmp i p)
    where
    same : cnt n s (suc p) ≡ cnt n s p
    same = PE.trans (cnt-suc n s p) (PE.trans (PE.cong (cnt n s p +ₙ_) (b-no ¬sp)) (ℕP.+-identityʳ _))
    go : _ → (i <ₙ cnt n s (suc p) → s ≤ₙ n i) × (s ≤ₙ n i → i <ₙ cnt n s (suc p))
    go (tri< i<p _ _) = (λ lt → proj₁ (cnt-prefix d s p i i<p) (PE.subst (i <ₙ_) same lt))
                      , (λ sn → PE.subst (i <ₙ_) (PE.sym same) (proj₂ (cnt-prefix d s p i i<p) sn))
    go (tri≈ _ PE.refl _) = (λ lt → ⊥-elim (ℕP.<⇒≱ (PE.subst (i <ₙ_) same lt) (cnt≤ n s i)))
                          , (λ sn → ⊥-elim (¬sp sn))
    go (tri> _ _ p<i) = ⊥-elim (ℕP.<⇒≱ p<i (ℕP.≤-pred i<sp))

------------------------------------------------------------------------
-- Level counting: Σ_{s<W} [s+1 ≤ x] = min(x, W)

sumZ-pos : ∀ n (f : ℕ → ℕ) → sumZ n (λ j → + f j) ≡ + sumN n f
sumZ-pos zero f = PE.refl
sumZ-pos (suc n) f = PE.trans (PE.cong (_+ + f n) (sumZ-pos n f)) (PE.sym (pos-+ (sumN n f) (f n)))

levels : ∀ W x → sumN W (λ s → b (suc s) x) ≡ x ⊓ W
levels zero x = PE.sym (ℕP.⊓-zeroʳ x)
levels (suc W) x = dispatch (suc W ≤? x)
  where
  dispatch : _ → sumN (suc W) (λ s → b (suc s) x) ≡ x ⊓ suc W
  dispatch (yes le) = PE.trans (PE.cong₂ _+ₙ_ (levels W x) (b-yes le))
    (PE.trans (PE.cong (_+ₙ 1) (ℕP.m≥n⇒m⊓n≡n (ℕP.<⇒≤ le)))
      (PE.trans (ℕP.+-comm W 1) (PE.sym (ℕP.m≥n⇒m⊓n≡n le))))
  dispatch (no ¬le) = PE.trans (PE.cong₂ _+ₙ_ (levels W x) (b-no ¬le))
    (PE.trans (ℕP.+-identityʳ _) (PE.trans (ℕP.m≤n⇒m⊓n≡m xW) (PE.sym (ℕP.m≤n⇒m⊓n≡m (ℕP.m≤n⇒m≤1+n xW)))))
    where xW : x ≤ₙ W
          xW = ℕP.≤-pred (ℕP.≰⇒> ¬le)

levels≤ : ∀ W x → x ≤ₙ W → sumN W (λ s → b (suc s) x) ≡ x
levels≤ W x le = PE.trans (levels W x) (ℕP.m≤n⇒m⊓n≡m le)

-- b of a minimum is the product of the indicators
b-⊓ : ∀ s x y → b s (x ⊓ y) ≡ b s x *ₙ b s y
b-⊓ s x y = dispatch (s ≤? x) (s ≤? y)
  where
  dispatch : _ → _ → b s (x ⊓ y) ≡ b s x *ₙ b s y
  dispatch (yes sx) (yes sy) = PE.trans (b-yes (ℕP.⊓-glb sx sy)) (PE.sym (PE.cong₂ _*ₙ_ (b-yes sx) (b-yes sy)))
  dispatch (no ¬sx) _ = PE.trans (b-no (λ h → ¬sx (≤-trans h (ℕP.m⊓n≤m x y)))) (PE.sym (PE.cong (_*ₙ b s y) (b-no ¬sx)))
  dispatch (yes sx) (no ¬sy) = PE.trans (b-no (λ h → ¬sy (≤-trans h (ℕP.m⊓n≤n x y)))) (PE.sym (PE.trans (PE.cong₂ _*ₙ_ (b-yes sx) (b-no ¬sy)) PE.refl))

-- |x − y| for naturals
dist : ℕ → ℕ → ℕ
dist x y = (x ∸ y) +ₙ (y ∸ x)

private
  min-case : ∀ x y → x ≤ₙ y → (+ x + + y) - (+ 2) * + x ≡ + dist x y
  min-case x y le = PE.trans (PE.cong (λ t → (+ x + t) - (+ 2) * + x) (PE.trans (PE.cong +_ (PE.sym (ℕP.m+[n∸m]≡n le))) (pos-+ x (y ∸ x))))
    (PE.trans (ring₁ (+ x) (+ (y ∸ x))) (PE.cong +_ (PE.sym (PE.trans (PE.cong (_+ₙ (y ∸ x)) (ℕP.m≤n⇒m∸n≡0 le)) PE.refl))))
    where ring₁ : ∀ X D → X + (X + D) - (+ 2) * X ≡ D
          ring₁ = solve-∀

-- Σ_{s<W} ([s+1 ≤ x] + [s+1 ≤ y] − 2 [s+1 ≤ x][s+1 ≤ y]) = |x − y|
cell-dist : ∀ W x y → x ≤ₙ W → y ≤ₙ W →
  sumZ W (λ s → (+ b (suc s) x + + b (suc s) y) - (+ 2) * (+ b (suc s) x * + b (suc s) y)) ≡ + dist x y
cell-dist W x y xW yW = PE.trans split (PE.trans (PE.cong (λ t → (sumZ W (λ s → + b (suc s) x) + sumZ W (λ s → + b (suc s) y)) - (+ 2) * t) sxy)
  (PE.trans (PE.cong₂ (λ u v → (u + v) - (+ 2) * + (x ⊓ y)) sx sy) (finish (ℕP.≤-total x y))))
  where
  sx : sumZ W (λ s → + b (suc s) x) ≡ + x
  sx = PE.trans (sumZ-pos W (λ s → b (suc s) x)) (PE.cong +_ (levels≤ W x xW))
  sy : sumZ W (λ s → + b (suc s) y) ≡ + y
  sy = PE.trans (sumZ-pos W (λ s → b (suc s) y)) (PE.cong +_ (levels≤ W y yW))
  sxy : sumZ W (λ s → + b (suc s) x * + b (suc s) y) ≡ + (x ⊓ y)
  sxy = PE.trans (sumZ-cong W λ s _ → PE.trans (PE.sym (pos-* (b (suc s) x) (b (suc s) y))) (PE.cong +_ (PE.sym (b-⊓ (suc s) x y))))
          (PE.trans (sumZ-pos W (λ s → b (suc s) (x ⊓ y))) (PE.cong +_ (levels≤ W (x ⊓ y) (≤-trans (ℕP.m⊓n≤m x y) xW))))
  split : sumZ W (λ s → (+ b (suc s) x + + b (suc s) y) - (+ 2) * (+ b (suc s) x * + b (suc s) y))
        ≡ (sumZ W (λ s → + b (suc s) x) + sumZ W (λ s → + b (suc s) y)) - (+ 2) * sumZ W (λ s → + b (suc s) x * + b (suc s) y)
  split = PE.trans (sumZ-sub W (λ s → + b (suc s) x + + b (suc s) y) (λ s → (+ 2) * (+ b (suc s) x * + b (suc s) y)))
            (PE.cong₂ _-_ (sumZ-add W (λ s → + b (suc s) x) (λ s → + b (suc s) y)) (sumZ-scale W (+ 2) (λ s → + b (suc s) x * + b (suc s) y)))
  finish : x ≤ₙ y ⊎ y ≤ₙ x → (+ x + + y) - (+ 2) * + (x ⊓ y) ≡ + dist x y
  finish (inj₁ xy) = PE.trans (PE.cong (λ t → (+ x + + y) - (+ 2) * + t) (ℕP.m≤n⇒m⊓n≡m xy)) (min-case x y xy)
  finish (inj₂ yx) = PE.trans (PE.cong (λ t → (+ x + + y) - (+ 2) * + t) (ℕP.m≥n⇒m⊓n≡n yx))
    (PE.trans (comm′ (+ x) (+ y)) (PE.trans (min-case y x yx) (PE.cong +_ (ℕP.+-comm (y ∸ x) (x ∸ y)))))
    where comm′ : ∀ X Y → (X + Y) - (+ 2) * Y ≡ (Y + X) - (+ 2) * Y
          comm′ = solve-∀

------------------------------------------------------------------------
-- Sums over an initial segment, and the stair identity

-- Σ_{i<p} [i<I]·fᵢ = Σ_{i<I} fᵢ when P is the indicator of i < I on i < p.
psum : ∀ p I (P : ℕ → ℕ) (f : ℕ → ℤ) → I ≤ₙ p →
       (∀ i → i <ₙ p → (i <ₙ I → P i ≡ 1) × ((i <ₙ I → ⊥) → P i ≡ 0)) →
       sumZ p (λ i → + P i * f i) ≡ sumZ I f
psum zero zero P f z≤n h = PE.refl
psum (suc p) I P f le h = go (<-cmp I (suc p))
  where
  z0 : ∀ x → (+ 0) * x ≡ 0ℤ
  z0 = solve-∀
  z1 : ∀ x → (+ 1) * x ≡ x
  z1 = solve-∀
  go : _ → sumZ (suc p) (λ i → + P i * f i) ≡ sumZ I f
  go (tri< I<sp _ _) = PE.trans (PE.cong₂ _+_ (psum p I P f (ℕP.≤-pred I<sp) (λ i i<p → h i (ℕP.m<n⇒m<1+n i<p)))
                                          (PE.trans (PE.cong (λ t → + t * f p) (proj₂ (h p (ℕP.n<1+n p)) (λ pI → ℕP.<⇒≱ pI (ℕP.≤-pred I<sp)))) (z0 (f p))))
                         (ℤ-+-identityʳ (sumZ I f))
    where ℤ-+-identityʳ : ∀ x → x + 0ℤ ≡ x
          ℤ-+-identityʳ = solve-∀
  go (tri≈ _ PE.refl _) = PE.trans (PE.cong₂ _+_ (PE.trans (psum p p P f ≤-refl (λ i i<p → (λ _ → proj₁ (h i (ℕP.m<n⇒m<1+n i<p)) (ℕP.m<n⇒m<1+n i<p)) , (λ ¬ → ⊥-elim (¬ i<p))))
                                                   PE.refl)
                                          (PE.trans (PE.cong (λ t → + t * f p) (proj₁ (h p (ℕP.n<1+n p)) (ℕP.n<1+n p))) (z1 (f p))))
                         PE.refl
  go (tri> _ _ sp<I) = ⊥-elim (ℕP.<⇒≱ sp<I le)

-- telescoping
tel : ∀ (Φ : ℕ → ℤ) I → sumZ I (λ i → Φ (suc i) - Φ i) ≡ Φ I - Φ 0
tel Φ zero = PE.sym (z (Φ 0))
  where z : ∀ x → x - x ≡ 0ℤ
        z = solve-∀
tel Φ (suc I) = PE.trans (PE.cong (λ t → t + (Φ (suc I) - Φ I)) (tel Φ I)) (r (Φ I) (Φ 0) (Φ (suc I)))
  where r : ∀ a z c → (a - z) + (c - a) ≡ c - z
        r = solve-∀

------------------------------------------------------------------------
-- Threshold-sum identity (cell form)
--
-- For a table m and grades n (rows), n′ (columns) bounded by W:
--   Σ_{s<W} Σᵢⱼ mᵢⱼ ([s+1 ≤ nᵢ] + [s+1 ≤ n′ⱼ] − 2 [s+1 ≤ nᵢ][s+1 ≤ n′ⱼ]) = Σᵢⱼ mᵢⱼ·|nᵢ − n′ⱼ|.

sum2 : ℕ → ℕ → (ℕ → ℕ → ℤ) → ℤ
sum2 p q f = sumZ p (λ i → sumZ q (f i))

sum2-cong : ∀ p q {f g} → (∀ i j → i <ₙ p → j <ₙ q → f i j ≡ g i j) → sum2 p q f ≡ sum2 p q g
sum2-cong p q e = sumZ-cong p λ i i<p → sumZ-cong q λ j j<q → e i j i<p j<q

sum-swap : ∀ n k (f : ℕ → ℕ → ℤ) → sumZ n (λ s → sumZ k (f s)) ≡ sumZ k (λ j → sumZ n (λ s → f s j))
sum-swap zero k f = PE.sym (sumZ-zeros k)
  where sumZ-zeros : ∀ k → sumZ k (λ _ → 0ℤ) ≡ 0ℤ
        sumZ-zeros zero = PE.refl
        sumZ-zeros (suc k) = PE.trans (PE.cong (_+ 0ℤ) (sumZ-zeros k)) PE.refl
sum-swap (suc n) k f = PE.trans (PE.cong₂ _+_ (sum-swap n k f) PE.refl)
  (PE.trans (PE.sym (sumZ-add k (λ j → sumZ n (λ s → f s j)) (λ j → f n j))) (sumZ-cong k λ j _ → PE.refl))

distance-sum : ∀ p q W (m : ℕ → ℕ → ℕ) (n n′ : ℕ → ℕ) →
  (∀ i → i <ₙ p → n i ≤ₙ W) → (∀ j → j <ₙ q → n′ j ≤ₙ W) →
  sumZ W (λ s → sum2 p q (λ i j → + m i j * ((+ b (suc s) (n i) + + b (suc s) (n′ j)) - (+ 2) * (+ b (suc s) (n i) * + b (suc s) (n′ j)))))
  ≡ sum2 p q (λ i j → + m i j * + dist (n i) (n′ j))
distance-sum p q W m n n′ nW n′W =
  PE.trans (sum-swap W p (λ s i → sumZ q (λ j → + m i j * (cellexpr s i j))))
    (sumZ-cong p λ i i<p →
      PE.trans (sum-swap W q (λ s j → + m i j * cellexpr s i j))
        (sumZ-cong q λ j j<q →
          PE.trans (sumZ-scale W (+ m i j) (λ s → cellexpr s i j)) (PE.cong (+ m i j *_) (cell-dist W (n i) (n′ j) (nW i i<p) (n′W j j<q)))))
  where
  cellexpr : ℕ → ℕ → ℕ → ℤ
  cellexpr s i j = (+ b (suc s) (n i) + + b (suc s) (n′ j)) - (+ 2) * (+ b (suc s) (n i) * + b (suc s) (n′ j))

------------------------------------------------------------------------
-- Threshold-sum identity (rectangular form)

module Internal where
  rect-pos : ∀ a k (m : ℕ → ℕ → ℕ) → sumZ a (λ i → sumZ k (λ j → + m i j)) ≡ + rect m a k
  rect-pos a k m = PE.trans (sumZ-cong a λ i _ → sumZ-pos k (m i)) (sumZ-pos a (λ i → sumN k (m i)))

  ind : ∀ {n} → Dec n → ∀ s p → ∀ i → i <ₙ p →
        (i <ₙ cnt n s p → b s (n i) ≡ 1) × ((i <ₙ cnt n s p → ⊥) → b s (n i) ≡ 0)
  ind {n} d s p i i<p = (λ lt → b-yes (proj₁ (cnt-prefix d s p i i<p) lt))
                  , (λ ¬lt → b-no (λ sn → ¬lt (proj₂ (cnt-prefix d s p i i<p) sn)))

  -- the indicator-weighted sum over [0,q) is the sum over the initial segment [0,cnt)
  seg : ∀ {n} → Dec n → ∀ s p (f : ℕ → ℤ) → sumZ p (λ i → + b s (n i) * f i) ≡ sumZ (cnt n s p) f
  seg {n} d s p f = psum p (cnt n s p) (λ i → b s (n i)) f (cnt≤ _ s p) (ind d s p)

  slice : ∀ {n n′} → Dec n → Dec n′ → ∀ p q s (m : ℕ → ℕ → ℕ) →
    sum2 p q (λ i j → + m i j * ((+ b s (n i) + + b s (n′ j)) - (+ 2) * (+ b s (n i) * + b s (n′ j))))
    ≡ (+ rect m (cnt n s p) q + + rect m p (cnt n′ s q)) - (+ 2) * + rect m (cnt n s p) (cnt n′ s q)
  slice {n} {n′} d d′ p q s m = PE.trans (sum2-cong p q λ i j _ _ → expand (+ b s (n i)) (+ b s (n′ j)) (+ m i j))
    (PE.trans inner-add (PE.cong₂ _-_ (PE.cong₂ _+_ A B) (PE.cong ((+ 2) *_) C)))
    where
    expand : ∀ x y w → w * ((x + y) - (+ 2) * (x * y)) ≡ (x * w + y * w) - (+ 2) * (x * (y * w))
    expand = solve-∀
    T1 T2 T3 : ℕ → ℕ → ℤ
    T1 i j = + b s (n i) * + m i j
    T2 i j = + b s (n′ j) * + m i j
    T3 i j = + b s (n i) * (+ b s (n′ j) * + m i j)
    inner-add : sum2 p q (λ i j → (T1 i j + T2 i j) - (+ 2) * T3 i j) ≡ (sum2 p q T1 + sum2 p q T2) - (+ 2) * sum2 p q T3
    inner-add = PE.trans (sumZ-cong p λ i _ → sumZ-sub q (λ j → T1 i j + T2 i j) (λ j → (+ 2) * T3 i j))
      (PE.trans (sumZ-sub p (λ i → sumZ q (λ j → T1 i j + T2 i j)) (λ i → sumZ q (λ j → (+ 2) * T3 i j)))
        (PE.cong₂ _-_ (PE.trans (sumZ-cong p λ i _ → sumZ-add q (T1 i) (T2 i)) (sumZ-add p (λ i → sumZ q (T1 i)) (λ i → sumZ q (T2 i))))
                      (PE.trans (sumZ-cong p λ i _ → sumZ-scale q (+ 2) (T3 i)) (sumZ-scale p (+ 2) (λ i → sumZ q (T3 i))))))
    A : sum2 p q T1 ≡ + rect m (cnt n s p) q
    A = PE.trans (sumZ-cong p λ i _ → sumZ-scale q (+ b s (n i)) (λ j → + m i j))
          (PE.trans (seg d s p (λ i → sumZ q (λ j → + m i j))) (rect-pos (cnt n s p) q m))
    B : sum2 p q T2 ≡ + rect m p (cnt n′ s q)
    B = PE.trans (sumZ-cong p λ i _ → seg d′ s q (λ j → + m i j)) (rect-pos p (cnt n′ s q) m)
    C : sum2 p q T3 ≡ + rect m (cnt n s p) (cnt n′ s q)
    C = PE.trans (sumZ-cong p λ i _ → PE.trans (sumZ-scale q (+ b s (n i)) (λ j → + b s (n′ j) * + m i j)) (PE.cong (+ b s (n i) *_) (seg d′ s q (λ j → + m i j))))
          (PE.trans (seg d s p (λ i → sumZ (cnt n′ s q) (λ j → + m i j))) (rect-pos (cnt n s p) (cnt n′ s q) m))

open Internal

rect-threshold : ∀ p q W (m : ℕ → ℕ → ℕ) (n n′ : ℕ → ℕ) → Dec n → Dec n′ →
  (∀ i → i <ₙ p → n i ≤ₙ W) → (∀ j → j <ₙ q → n′ j ≤ₙ W) →
  sumZ W (λ s → (+ rect m (cnt n (suc s) p) q + + rect m p (cnt n′ (suc s) q)) - (+ 2) * + rect m (cnt n (suc s) p) (cnt n′ (suc s) q))
  ≡ sum2 p q (λ i j → + m i j * + dist (n i) (n′ j))
rect-threshold p q W m n n′ d d′ nW n′W =
  PE.trans (sumZ-cong W λ s _ → PE.sym (slice d d′ p q (suc s) m)) (distance-sum p q W m n n′ nW n′W)
