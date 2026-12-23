{-# OPTIONS --safe --without-K #-}
-- Local optimality implies global optimality for objectives with a simultaneous exchange inequality.
--
-- A basis family on the ground set Fin n is a predicate `IsBasis` on subsets (functions Fin n → Bool).
-- For B and i ∈ B, j ∉ B write B−i+j = `swap B i j`. An objective f : Subset → ℤ
-- (to be minimised) satisfies the simultaneous exchange axiom (`Exchange`) if for bases B₁, B₂
-- and i ∈ B₁∖B₂ there is j ∈ B₂∖B₁ with B₁−i+j and B₂−j+i bases and
--     f(B₁−i+j) + f(B₂−j+i) ≤ f(B₁) + f(B₂).
-- This is the exchange axiom of valuated matroids (Murota, Discrete Convex Analysis, SIAM 2003, §5.2)
-- in the minimising convention. Theorem (`local⇒global`): if a basis B satisfies f(B) ≤ f(B−i+j)
-- for every feasible single exchange, then f(B) ≤ f(C) for every basis C.
-- Proof by induction on |B∖C|. Take i ∈ B∖C and the j given by the axiom with B₁ = B, B₂ = C. Local
-- optimality gives f(B) ≤ f(B−i+j); the axiom gives f(B−i+j)+f(C−j+i) ≤ f(B)+f(C), hence
-- f(C−j+i) ≤ f(C). Since |B∖(C−j+i)| < |B∖C|, induction gives f(B) ≤ f(C−j+i) ≤ f(C). If B ⊆ C,
-- the axiom with B₁ = C, B₂ = B forces C ⊆ B, so B and C agree pointwise.
-- Pointwise-equal subsets must have equal objective (`ext`); this avoids function extensionality.
-- This is the standard local-search optimality criterion for M-convex functions (Murota–Shioura);
-- no polynomial running time or greedy correctness is claimed.
module Arithmetic.ValuatedMatroidLocal where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; z≤n; s≤s)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin) renaming (zero to fz; suc to fs)
import Data.Fin.Properties as FP
open import Data.Bool.Base using (Bool; true; false)
import Data.Bool.Properties as BP
open import Data.Integer.Base as ℤ using (ℤ)
import Data.Integer.Properties as ZP
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Fin.Properties using (any?)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Function.Base using (_∘_)
open import Relation.Nullary using (yes; no; Dec; ¬_)
open import Relation.Nullary.Decidable.Core using (_×?_)
open import Relation.Binary.PropositionalEquality as E using (_≡_; refl; sym; trans; cong; subst)

t≢f : ¬ (true ≡ false)
t≢f ()

Subset : ℕ → Set
Subset n = Fin n → Bool

-- Decision table of B−i+j at a point: i is removed, j is added, the rest is unchanged.
pick : ∀ {A B : Set} → Dec A → Dec B → Bool → Bool
pick (yes _) _ _ = false
pick (no _) (yes _) _ = true
pick (no _) (no _) b = b

pick-cases : ∀ {A B : Set} (d₁ : Dec A) (d₂ : Dec B) x →
  (A × pick d₁ d₂ x ≡ false) ⊎ (((¬ A) × B) × pick d₁ d₂ x ≡ true) ⊎ (((¬ A) × (¬ B)) × pick d₁ d₂ x ≡ x)
pick-cases (yes a) _ _ = inj₁ (a , refl)
pick-cases (no ¬a) (yes b) _ = inj₂ (inj₁ ((¬a , b) , refl))
pick-cases (no ¬a) (no ¬b) _ = inj₂ (inj₂ ((¬a , ¬b) , refl))

-- B−i+j
swap : ∀ {n} → Subset n → Fin n → Fin n → Subset n
swap B i j k = pick (k FP.≟ i) (k FP.≟ j) (B k)

swap-cases : ∀ {n} (B : Subset n) i j k →
  (k ≡ i × swap B i j k ≡ false) ⊎ (((¬ k ≡ i) × k ≡ j) × swap B i j k ≡ true) ⊎
  (((¬ k ≡ i) × (¬ k ≡ j)) × swap B i j k ≡ B k)
swap-cases B i j k = pick-cases (k FP.≟ i) (k FP.≟ j) (B k)

swap-at-removed : ∀ {n} (B : Subset n) i j → swap B i j i ≡ false
swap-at-removed B i j with swap-cases B i j i
... | inj₁ (_ , e) = e
... | inj₂ (inj₁ ((¬a , _) , _)) = ⊥-elim (¬a refl)
... | inj₂ (inj₂ ((¬a , _) , _)) = ⊥-elim (¬a refl)

swap-at-added : ∀ {n} (B : Subset n) i j → ¬ j ≡ i → swap B i j j ≡ true
swap-at-added B i j j≢i with swap-cases B i j j
... | inj₁ (j≡i , _) = ⊥-elim (j≢i j≡i)
... | inj₂ (inj₁ (_ , e)) = e
... | inj₂ (inj₂ ((_ , ¬b) , _)) = ⊥-elim (¬b refl)

-- Simultaneous exchange axiom (minimising convention).
record Exchange {n : ℕ} (IsBasis : Subset n → Set) (f : Subset n → ℤ) : Set where
  field
    ext : ∀ {B C} → (∀ k → B k ≡ C k) → f B ≡ f C
    exchange : ∀ {B₁ B₂} → IsBasis B₁ → IsBasis B₂ → ∀ i → B₁ i ≡ true → B₂ i ≡ false →
      Σ (Fin n) λ j → B₂ j ≡ true × B₁ j ≡ false × IsBasis (swap B₁ i j) × IsBasis (swap B₂ j i) ×
        f (swap B₁ i j) ℤ.+ f (swap B₂ j i) ℤ.≤ f B₁ ℤ.+ f B₂

-- |B∖C| as a count.
bit : Bool → Bool → ℕ
bit true false = 1
bit _ _ = 0

diff : ∀ m → Subset m → Subset m → ℕ
diff zero B C = 0
diff (suc m) B C = bit (B fz) (C fz) ℕ.+ diff m (B ∘ fs) (C ∘ fs)

bit-mono : ∀ b c c′ → (b ≡ true → c′ ≡ false → c ≡ false) → bit b c′ ℕ.≤ bit b c
bit-mono false c c′ h = z≤n
bit-mono true c true h = z≤n
bit-mono true c false h = subst (λ x → bit true false ℕ.≤ bit true x) (sym (h refl refl)) NP.≤-refl

diff-mono : ∀ m (B C C′ : Subset m) → (∀ k → B k ≡ true → C′ k ≡ false → C k ≡ false) →
  diff m B C′ ℕ.≤ diff m B C
diff-mono zero B C C′ h = z≤n
diff-mono (suc m) B C C′ h =
  NP.+-mono-≤ (bit-mono (B fz) (C fz) (C′ fz) (h fz)) (diff-mono m (B ∘ fs) (C ∘ fs) (C′ ∘ fs) (h ∘ fs))

bit-lt : ∀ b c c′ → b ≡ true → c ≡ false → c′ ≡ true → bit b c′ ℕ.< bit b c
bit-lt .true .false .true refl refl refl = s≤s z≤n

diff-strict : ∀ m (B C C′ : Subset m) → (∀ k → B k ≡ true → C′ k ≡ false → C k ≡ false) →
  ∀ i → B i ≡ true → C i ≡ false → C′ i ≡ true → diff m B C′ ℕ.< diff m B C
diff-strict zero B C C′ h ()
diff-strict (suc m) B C C′ h fz Bi Ci C′i = NP.+-mono-<-≤ (bit-lt (B fz) (C fz) (C′ fz) Bi Ci C′i)
  (diff-mono m (B ∘ fs) (C ∘ fs) (C′ ∘ fs) (h ∘ fs))
diff-strict (suc m) B C C′ h (fs i) Bi Ci C′i = NP.+-mono-≤-<
  (bit-mono (B fz) (C fz) (C′ fz) (h fz)) (diff-strict m (B ∘ fs) (C ∘ fs) (C′ ∘ fs) (h ∘ fs) i Bi Ci C′i)

cancelˡ-≤ : ∀ a b c → a ℤ.+ b ℤ.≤ a ℤ.+ c → b ℤ.≤ c
cancelˡ-≤ a b c h = subst₂ ℤ._≤_ (cancel a b) (cancel a c) (ZP.+-monoʳ-≤ (ℤ.- a) h)
  where
  cancel : ∀ a x → (ℤ.- a) ℤ.+ (a ℤ.+ x) ≡ x
  cancel = solve-∀
  subst₂ = E.subst₂

module _ {n : ℕ} {IsBasis : Subset n → Set} {f : Subset n → ℤ} (X : Exchange IsBasis f) where
  open Exchange X

  -- B is no worse than every feasible single exchange.
  Local : Subset n → Set
  Local B = ∀ i j → B i ≡ true → B j ≡ false → IsBasis (swap B i j) → f B ℤ.≤ f (swap B i j)

  private
    mono-h : ∀ (B C : Subset n) i j → B j ≡ false → ∀ k → B k ≡ true → swap C j i k ≡ false → C k ≡ false
    mono-h B C i j Bj k Bk e with swap-cases C j i k
    ... | inj₁ (k≡j , _) = ⊥-elim (t≢f (trans (sym Bk) (trans (cong B k≡j) Bj)))
    ... | inj₂ (inj₁ (_ , e′)) = ⊥-elim (t≢f (trans (sym e′) e))
    ... | inj₂ (inj₂ (_ , e′)) = trans (sym e′) e

    lt-fuel : ∀ {a b fuel} → a ℕ.< b → b ℕ.≤ fuel → Σ ℕ λ f₁ → fuel ≡ suc f₁ × a ℕ.≤ f₁
    lt-fuel {fuel = zero} a<b b≤ = ⊥-elim (NP.n≮0 (NP.<-≤-trans a<b b≤))
    lt-fuel {fuel = suc f₁} a<b b≤ = f₁ , refl , NP.<⇒≤pred (NP.<-≤-trans a<b b≤)

    -- B ⊆ C forces B = C pointwise.
    subset⇒equal : ∀ {B C} → IsBasis B → IsBasis C → (∀ k → B k ≡ true → C k ≡ true) → ∀ k → B k ≡ C k
    subset⇒equal {B} {C} bB bC sub k = go (B k) refl
      where
      go : ∀ x → B k ≡ x → B k ≡ C k
      go true eb = trans eb (sym (sub k eb))
      go false eb = go′ (C k) refl
        where
        go′ : ∀ y → C k ≡ y → B k ≡ C k
        go′ false ec = trans eb (sym ec)
        go′ true ec = ⊥-elim (use (exchange bC bB k ec eb))
          where
          use : (Σ (Fin n) λ j → B j ≡ true × C j ≡ false × IsBasis (swap C k j) × IsBasis (swap B j k) ×
                  f (swap C k j) ℤ.+ f (swap B j k) ℤ.≤ f C ℤ.+ f B) → _
          use (j , Bj , Cj , _) = t≢f (trans (sym (sub j Bj)) Cj)

    -- One exchange step: B∖C ≠ ∅ at i.
    yes-step : ∀ B C → IsBasis B → Local B → IsBasis C →
      (∀ C′ → IsBasis C′ → diff n B C′ ℕ.< diff n B C → f B ℤ.≤ f C′) →
      ∀ i → B i ≡ true → C i ≡ false → f B ℤ.≤ f C
    yes-step B C bB lB bC IH i Bi Ci = use (exchange bB bC i Bi Ci)
      where
      use : (Σ (Fin n) λ j → C j ≡ true × B j ≡ false × IsBasis (swap B i j) × IsBasis (swap C j i) ×
              f (swap B i j) ℤ.+ f (swap C j i) ℤ.≤ f B ℤ.+ f C) → f B ℤ.≤ f C
      use (j , Cj , Bj , bB′ , bC′ , ineq) = ZP.≤-trans ih (cancelˡ-≤ (f B) (f C′) (f C) chain)
        where
        C′ = swap C j i
        i≢j : ¬ i ≡ j
        i≢j i≡j = t≢f (trans (sym Bi) (trans (cong B i≡j) Bj))
        lt : diff n B C′ ℕ.< diff n B C
        lt = diff-strict n B C C′ (mono-h B C i j Bj) i Bi Ci (swap-at-added C j i i≢j)
        ih : f B ℤ.≤ f C′
        ih = IH C′ bC′ lt
        chain : f B ℤ.+ f C′ ℤ.≤ f B ℤ.+ f C
        chain = ZP.≤-trans (ZP.+-monoˡ-≤ (f C′) (lB i j Bi Bj bB′)) ineq

    step : ∀ B C → IsBasis B → Local B → IsBasis C →
      (∀ C′ → IsBasis C′ → diff n B C′ ℕ.< diff n B C → f B ℤ.≤ f C′) → f B ℤ.≤ f C
    step B C bB lB bC IH = dispatch (any? (λ k → (B k BP.≟ true) ×? (C k BP.≟ false)))
      where
      dispatch : Dec (Σ (Fin n) λ k → B k ≡ true × C k ≡ false) → f B ℤ.≤ f C
      dispatch (yes (i , Bi , Ci)) = yes-step B C bB lB bC IH i Bi Ci
      dispatch (no ¬∃) = ZP.≤-reflexive (ext (subset⇒equal bB bC sub))
        where
        sub′ : ∀ k → B k ≡ true → ∀ y → C k ≡ y → C k ≡ true
        sub′ k Bk true ec = ec
        sub′ k Bk false ec = ⊥-elim (¬∃ (k , Bk , ec))
        sub : ∀ k → B k ≡ true → C k ≡ true
        sub k Bk = sub′ k Bk (C k) refl

  -- Local optimality implies global optimality.
  local⇒global : ∀ fuel B C → IsBasis B → Local B → IsBasis C → diff n B C ℕ.≤ fuel → f B ℤ.≤ f C
  local⇒global zero B C bB lB bC hf = step B C bB lB bC (λ C′ _ lt → ⊥-elim (NP.n≮0 (NP.<-≤-trans lt hf)))
  local⇒global (suc f₁) B C bB lB bC hf =
    step B C bB lB bC (λ C′ bC′ lt → local⇒global f₁ B C′ bB lB bC′ (NP.<⇒≤pred (NP.<-≤-trans lt hf)))

  local⇒global′ : ∀ B C → IsBasis B → Local B → IsBasis C → f B ℤ.≤ f C
  local⇒global′ B C bB lB bC = local⇒global (diff n B C) B C bB lB bC NP.≤-refl
