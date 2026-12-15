{-# OPTIONS --safe --without-K #-}
-- Dwork's criterion over ℤ: a sequence z is a sequence of ghost components of integer Witt coordinates iff
--     p^(h+1) ∣ z_(h+1) − z_h   for every h,
-- and the coordinates are unique.   (p prime; ghost components as in `Arithmetic.GhostLift`.)
--
--   w_m(x) = Σ_{i≤m} p^i x_i^(p^(m−i)).
-- Step lemma (`shift-div`): p^(g+1) ∣ S_g(x) − w_g(x), where S_g(x) = Σ_{i≤g} p^i x_i^(p^(g+1−i)).
--   Term i is p^i (a^(p^(k+1)) − a^(p^k)) with k = g − i, a = x_i; by Fermat (`Arithmetic.IntegerFermat.fermat`)
--   p ∣ a^p − a, and `Arithmetic.GhostLift.lift-iter` gives p^(k+1) ∣ (a^p)^(p^k) − a^(p^k).
-- Necessity (`dwork-necessary`): w_(g+1)(x) = S_g(x) + p^(g+1) x_(g+1).
-- Sufficiency (`dwork-construct`): coordinates are built by exact division,
--     x_(g+1) = (z_(g+1) − S_g(x)) / p^(g+1),   x_0 = z_0,
--   where the quotient exists because z_(g+1) − S_g = (z_(g+1) − z_g) − (S_g − w_g) when w_g(x) = z_g.
-- Uniqueness (`ghost-injective`): p^m cancels in ℤ (torsion-free); this is not available in torsion rings.
-- Reference: M. Hazewinkel, Witt vectors. Part 1, arXiv:0804.3888, §5 (Dwork's lemma); J. Dwork, "On the
-- Artin–Hasse exponential"; here an elementary integer instance.
open import Data.Nat.Base using (ℕ; suc)
open import Data.Nat.Primality using (Prime)
module Arithmetic.IntegerDwork (q : ℕ) (pp : Prime (suc (suc q))) where

open import Data.Nat.Base as ℕ using (zero; _≤_; _^_; _∸_) renaming (_<_ to _<ₙ_)
import Data.Nat.Properties as NP
open import Data.Integer.Base as ℤ using (ℤ; +_; _+_; _*_; _-_)
import Data.Integer.Properties as ZP
open import Data.Integer.Divisibility.Signed using (_∣_; divides; ∣m∣n⇒∣m+n; ∣-trans; ∣m⇒∣m*n; *-monoʳ-∣)
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality as E using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Arithmetic.GhostLift using (zpow; zpow-zpow; lift-iter; term; ghost)
open import Arithmetic.DiagonalNecessity using (pw)
open import Arithmetic.DeterminantValuation using (pw-+)
open import Finite.SumZ using (sumZ; sumZ-cong; sumZ-sub)
open import Arithmetic.IntegerFermat q pp using (p; fermat)

private
  factor : ∀ P u v → P * u - P * v ≡ P * (u - v)
  factor = solve-∀

  dvd-sumZ : ∀ n d (f : ℕ → ℤ) → (∀ i → i <ₙ n → d ∣ f i) → d ∣ sumZ n f
  dvd-sumZ zero d f h = divides (+ 0) (sym (ZP.*-zeroˡ d))
  dvd-sumZ (suc n) d f h = ∣m∣n⇒∣m+n (dvd-sumZ n d f (λ i i<n → h i (NP.m<n⇒m<1+n i<n))) (h n (NP.n<1+n n))

-- One term of S_g − w_g.
term-div : ∀ g x i → i ≤ g → pw p (suc g) ∣ (term p (suc g) x i - term p g x i)
term-div g x i i≤g with NP.m≤n⇒∃[o]m+o≡n i≤g
... | k , refl = subst (pw p (suc (i ℕ.+ k)) ∣_) (sym lhs-eq) (subst (_∣ pw p i * D) exps (*-monoʳ-∣ (pw p i) core′))
  where
  xi = x i
  e1 : (i ℕ.+ k) ∸ i ≡ k
  e1 = NP.m+n∸m≡n i k
  e2 : suc (i ℕ.+ k) ∸ i ≡ suc k
  e2 = trans (cong (_∸ i) (sym (NP.+-suc i k))) (NP.m+n∸m≡n i (suc k))
  D = zpow xi (p ^ suc k) - zpow xi (p ^ k)
  lhs-eq : term p (suc (i ℕ.+ k)) x i - term p (i ℕ.+ k) x i ≡ pw p i * D
  lhs-eq = trans (cong₂ (λ a b → pw p i * zpow xi (p ^ a) - pw p i * zpow xi (p ^ b)) e2 e1) (factor (pw p i) _ _)
  ferm : pw p 1 ∣ (zpow xi p - xi)
  ferm = subst (λ t → t ∣ (zpow xi p - xi)) (cong +_ (sym (NP.^-identityʳ p))) (fermat xi)
  core′ : pw p (suc k) ∣ D
  core′ = subst (pw p (suc k) ∣_) (cong (λ t → t - zpow xi (p ^ k)) (zpow-zpow xi p (p ^ k))) (lift-iter (suc q) k (zpow xi p) xi ferm)
  exps : pw p i * pw p (suc k) ≡ pw p (suc (i ℕ.+ k))
  exps = trans (pw-+ p i (suc k)) (cong (pw p) (NP.+-suc i k))

------------------------------------------------------------------------
-- Ghost components and the shifted sum S.

S : ℕ → (ℕ → ℤ) → ℤ
S g x = sumZ (suc g) (term p (suc g) x)

ghost-suc : ∀ g x → ghost p (suc g) x ≡ S g x + term p (suc g) x (suc g)
ghost-suc g x = refl

top-term : ∀ g x → term p (suc g) x (suc g) ≡ pw p (suc g) * x (suc g)
top-term g x = trans (cong (λ t → pw p (suc g) * zpow (x (suc g)) (p ^ t)) (NP.n∸n≡0 (suc g)))
  (cong (pw p (suc g) *_) (ZP.*-identityʳ (x (suc g))))

ghost-zero : ∀ x → ghost p 0 x ≡ x 0
ghost-zero x = g0 (x 0)
  where g0 : ∀ a → ℤ.0ℤ + (+ 1 * (a * + 1)) ≡ a
        g0 = solve-∀

shift-div : ∀ g x → pw p (suc g) ∣ (S g x - ghost p g x)
shift-div g x = subst (pw p (suc g) ∣_) (sumZ-sub (suc g) (term p (suc g) x) (term p g x))
  (dvd-sumZ (suc g) (pw p (suc g)) _ (λ i i<sg → term-div g x i (NP.≤-pred i<sg)))

-- Necessity of Dwork's congruences.
dwork-necessary : ∀ x g → pw p (suc g) ∣ (ghost p (suc g) x - ghost p g x)
dwork-necessary x g = subst (pw p (suc g) ∣_) (sym eq) (∣m∣n⇒∣m+n (shift-div g x) (divides (x (suc g)) (ZP.*-comm (pw p (suc g)) (x (suc g)))))
  where
  eq : ghost p (suc g) x - ghost p g x ≡ (S g x - ghost p g x) + pw p (suc g) * x (suc g)
  eq = trans (cong (λ t → (S g x + t) - ghost p g x) (top-term g x)) (r (S g x) (pw p (suc g) * x (suc g)) (ghost p g x))
    where r : ∀ a b c → (a + b) - c ≡ (a - c) + b
          r = solve-∀

------------------------------------------------------------------------
-- Ghost components depend only on the coordinates they involve.

open import Data.Empty using (⊥-elim)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Nullary using (yes; no)

ghost-ext : ∀ m x y → (∀ i → i ≤ m → x i ≡ y i) → ghost p m x ≡ ghost p m y
ghost-ext m x y h = sumZ-cong (suc m) (λ i i<sm → cong (λ t → pw p i * zpow t (p ^ (m ∸ i))) (h i (NP.≤-pred i<sm)))

S-ext : ∀ g x y → (∀ i → i ≤ g → x i ≡ y i) → S g x ≡ S g y
S-ext g x y h = sumZ-cong (suc g) (λ i i<sg → cong (λ t → pw p i * zpow t (p ^ (suc g ∸ i))) (h i (NP.≤-pred i<sg)))

-- Updating one coordinate.
upd : (ℕ → ℤ) → ℕ → ℤ → ℕ → ℤ
upd x k c i with i NP.≟ k
... | yes _ = c
... | no _ = x i

upd-hit : ∀ x k c → upd x k c k ≡ c
upd-hit x k c with k NP.≟ k
... | yes _ = refl
... | no ne = ⊥-elim (ne refl)

upd-miss : ∀ x k c i → i <ₙ k → upd x k c i ≡ x i
upd-miss x k c i i<k with i NP.≟ k
... | yes e = ⊥-elim (NP.<⇒≢ i<k e)
... | no _ = refl

------------------------------------------------------------------------
-- Sufficiency: construction of the coordinates by exact division.

Dwork : (ℕ → ℤ) → Set
Dwork z = ∀ h → pw p (suc h) ∣ (z (suc h) - z h)

private
  sub∣ : ∀ {d u v} → d ∣ u → d ∣ v → d ∣ (u - v)
  sub∣ {d} (divides a ea) (divides b eb) = divides (a - b) (trans (cong₂ _-_ ea eb) (r a b d))
    where r : ∀ a b d → a * d - b * d ≡ (a - b) * d
          r = solve-∀

  unpack : ∀ {a b} → a ∣ b → Σ ℤ (λ c → b ≡ c * a)
  unpack (divides c eq) = c , eq

-- Updating coordinate h+1 leaves w_m unchanged for m ≤ h, and adds p^(h+1) c to S_h at level h+1.
ghost-upd-low : ∀ h x c m → m ≤ h → ghost p m (upd x (suc h) c) ≡ ghost p m x
ghost-upd-low h x c m m≤h = ghost-ext m (upd x (suc h) c) x (λ i i≤m → upd-miss x (suc h) c i (ℕ.s≤s (NP.≤-trans i≤m m≤h)))

ghost-upd-top : ∀ h x c → ghost p (suc h) (upd x (suc h) c) ≡ S h x + pw p (suc h) * c
ghost-upd-top h x c = trans (cong₂ _+_ (S-ext h (upd x (suc h) c) x (λ i i≤h → upd-miss x (suc h) c i (ℕ.s≤s i≤h)))
  (top-term h (upd x (suc h) c))) (cong (λ t → S h x + pw p (suc h) * t) (upd-hit x (suc h) c))

next-inv : ∀ (z : ℕ → ℤ) (h : ℕ) (x : ℕ → ℤ) (c : ℤ) → (∀ m → m ≤ h → ghost p m x ≡ z m) → z (suc h) - S h x ≡ c * pw p (suc h) →
  ∀ m → m ≤ suc h → ghost p m (upd x (suc h) c) ≡ z m
next-inv z h x c inv eq m m≤ = go m m≤ (NP.m≤n⇒m<n∨m≡n m≤)
  where
  go : ∀ m → m ≤ suc h → m <ₙ suc h ⊎ m ≡ suc h → ghost p m (upd x (suc h) c) ≡ z m
  go m _ (inj₁ m<sh) = trans (ghost-upd-low h x c m (NP.≤-pred m<sh)) (inv m (NP.≤-pred m<sh))
  go m _ (inj₂ m≡) = subst (λ t → ghost p t (upd x (suc h) c) ≡ z t) (sym m≡) top
    where
    r : ∀ s zz → s + (zz - s) ≡ zz
    r = solve-∀
    top : ghost p (suc h) (upd x (suc h) c) ≡ z (suc h)
    top = trans (ghost-upd-top h x c) (trans (cong (λ t → S h x + t) (ZP.*-comm (pw p (suc h)) c))
            (trans (cong (λ t → S h x + t) (sym eq)) (r (S h x) (z (suc h)))))

module Construct (z : ℕ → ℤ) (dz : Dwork z) where

  Inv : ℕ → (ℕ → ℤ) → Set
  Inv h x = ∀ m → m ≤ h → ghost p m x ≡ z m

  abstract
   quot : ∀ h x → Inv h x → Σ ℤ (λ c → z (suc h) - S h x ≡ c * pw p (suc h))
   quot h x inv = unpack (subst (pw p (suc h) ∣_) (sym eq) (sub∣ (dz h) (subst (pw p (suc h) ∣_) (cong (λ t → S h x - t) (inv h NP.≤-refl)) (shift-div h x))))
    where
    r : ∀ a b c → a - b ≡ (a - c) - (b - c)
    r = solve-∀
    eq : z (suc h) - S h x ≡ (z (suc h) - z h) - (S h x - z h)
    eq = r (z (suc h)) (S h x) (z h)

  Stage : ℕ → Set
  Stage h = Σ (ℕ → ℤ) (Inv h)

  base : Stage 0
  base = (λ _ → z 0) , λ m m≤0 → subst (λ t → ghost p t (λ _ → z 0) ≡ z t) (sym (NP.n≤0⇒n≡0 m≤0)) (ghost-zero (λ _ → z 0))

  next : ∀ h → Stage h → Stage (suc h)
  next h s = upd (proj₁ s) (suc h) (proj₁ (quot h (proj₁ s) (proj₂ s))) ,
             next-inv z h (proj₁ s) (proj₁ (quot h (proj₁ s) (proj₂ s))) (proj₂ s) (proj₂ (quot h (proj₁ s) (proj₂ s)))

  build : ∀ h → Stage h
  build zero = base
  build (suc h) = next h (build h)

  stable : ∀ m i → i ≤ m → proj₁ (build m) i ≡ proj₁ (build i) i
  stable zero i i≤0 = subst (λ t → proj₁ base t ≡ proj₁ (build t) t) (sym (NP.n≤0⇒n≡0 i≤0)) refl
  stable (suc m) i i≤ with NP.m≤n⇒m<n∨m≡n i≤
  ... | inj₁ i<sm = trans (upd-miss (proj₁ (build m)) (suc m) _ i i<sm) (stable m i (NP.≤-pred i<sm))
  ... | inj₂ refl = refl

  coordinate : ℕ → ℤ
  coordinate i = proj₁ (build i) i

  -- Dwork sufficiency: the constructed coordinates have ghost components z.
  dwork-construct : ∀ m → ghost p m coordinate ≡ z m
  dwork-construct m = trans (ghost-ext m coordinate (proj₁ (build m)) (λ i i≤m → sym (stable m i i≤m))) (proj₂ (build m) m NP.≤-refl)

------------------------------------------------------------------------
-- Uniqueness and the criterion.

open import Data.Nat.Primality using (prime⇒nonZero)

private
  nz-pw : ∀ n → ℕ.NonZero (p ^ n)
  nz-pw n = NP.m^n≢0 p n {{prime⇒nonZero pp}}

-- Ghost components determine integer coordinates (cancelling p^m in ℤ; false in torsion rings).
ghost-injective : ∀ x y → (∀ m → ghost p m x ≡ ghost p m y) → ∀ i → x i ≡ y i
ghost-injective x y h i = go i i NP.≤-refl
  where
  go : ∀ n i → i ≤ n → x i ≡ y i
  go zero i i≤0 = subst (λ t → x t ≡ y t) (sym (NP.n≤0⇒n≡0 i≤0))
    (trans (sym (ghost-zero x)) (trans (h 0) (ghost-zero y)))
  go (suc n) i i≤ with NP.m≤n⇒m<n∨m≡n i≤
  ... | inj₁ i<sn = go n i (NP.≤-pred i<sn)
  ... | inj₂ refl = ZP.*-cancelˡ-≡ (pw p (suc n)) _ _ {{nz-pw (suc n)}} (add-cancel (S n y) _ _
        (trans (cong (λ t → t + pw p (suc n) * x (suc n)) (sym Sxy))
          (trans (cong (λ t → S n x + t) (sym (top-term n x))) (trans (h (suc n))
            (cong (λ t → S n y + t) (top-term n y))))))
    where
    Sxy : S n x ≡ S n y
    Sxy = S-ext n x y (λ j j≤n → go n j j≤n)
    add-cancel : ∀ a b c → a + b ≡ a + c → b ≡ c
    add-cancel a b c e = trans (sym (r a b)) (trans (cong (λ t → t - a) e) (r a c))
      where r : ∀ a b → (a + b) - a ≡ b
            r = solve-∀

-- The criterion: z is a sequence of ghost components of integer coordinates iff Dwork z.
dwork-iff : ∀ z → (Σ (ℕ → ℤ) (λ x → ∀ m → ghost p m x ≡ z m)) → Dwork z
dwork-iff z (x , hx) g = subst₂ (λ a b → pw p (suc g) ∣ (a - b)) (hx (suc g)) (hx g) (dwork-necessary x g)
  where open E using (subst₂)

dwork-complete : ∀ z → Dwork z → Σ (ℕ → ℤ) (λ x → ∀ m → ghost p m x ≡ z m)
dwork-complete z dz = Construct.coordinate z dz , Construct.dwork-construct z dz

-- Round trip: the coordinates recovered from the ghost components of x are x.
ghost-Dwork : ∀ x → Dwork (λ m → ghost p m x)
ghost-Dwork x = dwork-necessary x

round-trip : ∀ x i → Construct.coordinate (λ m → ghost p m x) (ghost-Dwork x) i ≡ x i
round-trip x = ghost-injective _ x (Construct.dwork-construct (λ m → ghost p m x) (ghost-Dwork x))
