{-# OPTIONS --safe --without-K #-}
-- Exchanging two consecutive entries maps common eigenvectors of the Jucys–Murphy elements to common eigenvectors.
--
-- Let y = x + 1 be entries, σ = (x y), (σT)(w) = T(σ·w), and X_μ the Jucys–Murphy elements acting on integer tensors.
--
-- Relations.
--   * `jm-upper`:  X_y (σT) = T + σ(X_x T)
--   * `jm-lower`:  X_x (σT) = σ(X_y T) − T
--   * `jm-other`:  X_μ (σT) = σ(X_μ T)  for μ ≠ x, y.
-- The first two are X_y = σ + σ X_x σ (`Arithmetic.JucysMurphyGroupAlgebra.recursionE`) and σ² = 1.
--
-- Theorem (`swapped-eigen`).  Let X_μ T = β(μ) T for all μ and Δ = β(y) − β(x).  Then g = Δ·σT − T satisfies X_μ g = α(μ) g,
-- where α is β with the values at x and y exchanged.
-- Proof.  X_y g = Δ (T + β(x) σT) − β(y) T = β(x) g and X_x g = Δ (β(y) σT − T) − β(x) T = β(y) g.
-- This is the intertwiner of Okounkov–Vershik, Selecta Math. 2 (1996) 581–605, §4, multiplied by Δ.
module Arithmetic.JucysMurphySwap where

open import Data.Nat.Base as ℕ using (ℕ; suc)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin; toℕ; fromℕ<)
open import Data.Fin.Properties using (_≟_; toℕ<n; toℕ-injective; fromℕ<-toℕ)
open import Data.Fin.Permutation.Components using (transpose)
open import Data.Vec.Base using (lookup)
open import Data.Vec.Properties using (tabulate-cong)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Product.Base using (_,_)
open import Data.Integer.Base as ZB using (ℤ; +_; -[1+_]; _+_; _-_; _*_; -_)
import Data.Integer.Properties as Z
open import Data.Integer.Solver using (module +-*-Solver)
open import Data.List.Base using (_∷_; _++_)
open import Data.List.Relation.Unary.All using ([]; _∷_)
open import Data.List.Relation.Unary.All.Properties using (++⁺)
open import Algebra.Structures using (IsRing)
open import Relation.Nullary using (¬_; Dec; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)

open import Tensor.WordBasis using (Word; Perm; act)
open import Tensor.WordActionCompose using (_∘ₚ_; act-∘; act-id; idₚ)
open import Arithmetic.AdjacentSwap using (swap; swap-cases; swap-invol; swap-x; swap-y; swap-other; succ-distinct)
open import Arithmetic.RangeSumReindex using (tr-at; tr-end; tr-away)
open import Arithmetic.JucysMurphyRecursion using (tr)
open import Arithmetic.JucysMurphyGroupAlgebra using (gen; jmE; recursionE)
open import Arithmetic.PermGroupAlgebra using (Elt; _⊛_; _≈_; _≃_; isRing; scaleMap) renaming (Perm to Endo)
open import Arithmetic.JucysMurphyCentral using (tr-bound)
open import Arithmetic.FinPermExtension using (ext; ext-Dp)
open import Arithmetic.PolytabloidAction using (swapₚ; toℕ-transpose; ext-swap)
import Arithmetic.PermWordAction as PW

module Exchange (a : ℕ) {d : ℕ} {x y : Fin d} (xy : toℕ y ≡ suc (toℕ x)) where
  open PW a d using (Tensor; _▷_; wd; wd-cong; wd-ext; ▷-≃; ▷-++; ▷-⊛; ▷-ext; ▷-add; ▷-scale; ▷-gen; jm-Dp; jm-commutes; DpE)

  -- The exchange of x and y.
  σ : Perm d
  σ = record { π = swap x y ; π⁻¹ = swap x y ; π⁻¹π = swap-invol xy ; ππ⁻¹ = swap-invol xy }

  σσ : ∀ (w : Word a d) → act σ (act σ w) ≡ w
  σσ w = trans (act-∘ σ σ w) (trans (tabulate-cong (λ i → cong (lookup w) (swap-invol xy i))) (act-id w))

  swapped : Tensor → Tensor
  swapped T w = T (act σ w)

  private
    X : Fin d → Tensor → Tensor
    X μ = _▷_ (jmE (toℕ μ))

    x<y : toℕ x ℕ.< toℕ y
    x<y = subst (toℕ x ℕ.<_) (sym xy) (NP.n<1+n (toℕ x))

    s : Endo
    s = tr (toℕ x) (suc (toℕ x))

    -- A product of sums of permutations preserving {0, …, d−1} is such a sum.
    DpE-scaled : ∀ {g v} c → PW.Dp a d g → DpE v → DpE (scaleMap c (λ h n → g (h n)) v)
    DpE-scaled c dg [] = []
    DpE-scaled c dg (dh ∷ dv) = (λ n n<d → dg _ (dh n n<d)) ∷ DpE-scaled c dg dv

    DpE-⊛ : ∀ {u v} → DpE u → DpE v → DpE (u ⊛ v)
    DpE-⊛ [] dv = []
    DpE-⊛ {(c , g) ∷ u} (dg ∷ du) dv = ++⁺ (DpE-scaled c dg dv) (DpE-⊛ du dv)

    transpose-swap : ∀ i → transpose x y i ≡ swap x y i
    transpose-swap i = toℕ-injective (trans (toℕ-transpose x y i) (go (swap-cases x y (λ e → succ-distinct xy (sym e)) i)))
      where
      go : _ → tr (toℕ x) (toℕ y) (toℕ i) ≡ toℕ (swap x y i)
      go (inj₁ (e , q)) = trans (cong (λ j → tr (toℕ x) (toℕ y) (toℕ j)) e) (trans (tr-at (toℕ x) (toℕ y)) (cong toℕ (sym q)))
      go (inj₂ (inj₁ (e , q))) = trans (cong (λ j → tr (toℕ x) (toℕ y) (toℕ j)) e) (trans (tr-end (toℕ x) (toℕ y)) (cong toℕ (sym q)))
      go (inj₂ (inj₂ (n , m , q))) = trans (tr-away (toℕ x) (toℕ y) (toℕ i) (λ e → n (toℕ-injective e)) (λ e → m (toℕ-injective e))) (cong toℕ (sym q))

    s-ext : s ≈ ext (swapₚ x y)
    s-ext n = trans (cong (λ z → tr (toℕ x) z n) (sym xy)) (ext-swap x y n)

    word : ∀ w → wd s w ≡ act σ w
    word w = trans (wd-cong s-ext w) (trans (wd-ext (swapₚ x y) w) (tabulate-cong (λ i → cong (lookup w) (transpose-swap i))))

    gen-act : ∀ T w → (gen s ▷ T) w ≡ swapped T w
    gen-act T w = trans (▷-gen s T w) (cong T (word w))

  -- X_y = σ + σ X_x σ
  jm-recursion : ∀ T w → X y T w ≡ swapped T w + X x (swapped T) (act σ w)
  jm-recursion T w = trans (cong (λ m → (jmE m ▷ T) w) xy)
    (trans (▷-≃ {jmE (suc (toℕ x))} {gen s ++ (gen s ⊛ (jmE (toℕ x) ⊛ gen s))} (recursionE (toℕ x)) T w)
      (trans (▷-++ (gen s) (gen s ⊛ (jmE (toℕ x) ⊛ gen s)) T w)
        (cong₂ _+_ (gen-act T w) conjugate)))
    where
    x<d = toℕ<n x
    s-Dp : DpE (gen s)
    s-Dp = tr-bound x<d (subst (ℕ._< d) xy (toℕ<n y)) ∷ []
    conjugate : ((gen s ⊛ (jmE (toℕ x) ⊛ gen s)) ▷ T) w ≡ X x (swapped T) (act σ w)
    conjugate = trans (sym (▷-≃ {(gen s ⊛ jmE (toℕ x)) ⊛ gen s} {gen s ⊛ (jmE (toℕ x) ⊛ gen s)} (assoc (gen s) (jmE (toℕ x)) (gen s)) T w))
      (trans (▷-⊛ {gen s ⊛ jmE (toℕ x)} {gen s} left-Dp s-Dp T w)
        (trans (▷-⊛ {gen s} {jmE (toℕ x)} s-Dp (jm-Dp x<d) (gen s ▷ T) w)
          (trans (gen-act (X x (gen s ▷ T)) w) (▷-ext (jmE (toℕ x)) (gen-act T) (act σ w)))))
      where
      assoc : ∀ (u v z : Elt Endo) → ((u ⊛ v) ⊛ z) ≃ (u ⊛ (v ⊛ z))
      assoc = IsRing.*-assoc isRing
      left-Dp : DpE (gen s ⊛ jmE (toℕ x))
      left-Dp = DpE-⊛ s-Dp (jm-Dp x<d)

  jm-upper : ∀ T w → X y (swapped T) w ≡ T w + X x T (act σ w)
  jm-upper T w = trans (jm-recursion (swapped T) w)
    (cong₂ _+_ (cong T (σσ w)) (▷-ext (jmE (toℕ x)) (λ u → cong T (σσ u)) (act σ w)))

  jm-lower : ∀ T w → X x (swapped T) w ≡ X y T (act σ w) - T w
  jm-lower T w = trans (isolate (T w) (X x (swapped T) w))
    (cong (_- T w) (sym (trans (jm-recursion T (act σ w)) (cong₂ _+_ (cong T (σσ w)) (cong (X x (swapped T)) (σσ w))))))
    where
    open +-*-Solver
    isolate : ∀ t z → z ≡ (t + z) - t
    isolate = solve 2 (λ t z → z := (t :+ z) :- t) refl

  jm-other : ∀ μ → ¬ μ ≡ x → ¬ μ ≡ y → ∀ T w → X μ (swapped T) w ≡ X μ T (act σ w)
  jm-other μ nx ny T w = sym (jm-commutes (toℕ μ) (toℕ<n μ) σ stable stable fixed T w)
    where
    fixed : swap x y (fromℕ< (toℕ<n μ)) ≡ fromℕ< (toℕ<n μ)
    fixed = subst (λ ν → swap x y ν ≡ ν) (sym (fromℕ<-toℕ μ (toℕ<n μ))) (swap-other xy nx ny)
    stable : ∀ i → toℕ i ℕ.< toℕ μ → toℕ (swap x y i) ℕ.< toℕ μ
    stable i i<μ = go (swap-cases x y (λ e → succ-distinct xy (sym e)) i)
      where
      go : _ → toℕ (swap x y i) ℕ.< toℕ μ
      go (inj₁ (e , q)) = subst (λ j → toℕ j ℕ.< toℕ μ) (sym q) (NP.≤∧≢⇒<
        (subst (ℕ._≤ toℕ μ) (sym xy) (subst (λ j → toℕ j ℕ.< toℕ μ) e i<μ)) (λ e′ → ny (sym (toℕ-injective e′))))
      go (inj₂ (inj₁ (e , q))) = subst (λ j → toℕ j ℕ.< toℕ μ) (sym q) (NP.<-trans x<y (subst (λ j → toℕ j ℕ.< toℕ μ) e i<μ))
      go (inj₂ (inj₂ (_ , _ , q))) = subst (λ j → toℕ j ℕ.< toℕ μ) (sym q) i<μ

  module _ (T : Tensor) (β : Fin d → ℤ) (eigen : ∀ μ w → X μ T w ≡ β μ * T w) where

    Δ : ℤ
    Δ = β y - β x

    intertwined : Tensor
    intertwined w = Δ * swapped T w + -[1+ 0 ] * T w

    private
      expand : ∀ μ w → X μ intertwined w ≡ Δ * X μ (swapped T) w + -[1+ 0 ] * X μ T w
      expand μ w = trans (▷-add (jmE (toℕ μ)) (λ u → Δ * swapped T u) (λ u → -[1+ 0 ] * T u) w)
        (cong₂ _+_ (▷-scale (jmE (toℕ μ)) Δ (swapped T) w) (▷-scale (jmE (toℕ μ)) (-[1+ 0 ]) T w))

      open +-*-Solver

    swapped-eigen-y : ∀ w → X y intertwined w ≡ β x * intertwined w
    swapped-eigen-y w = trans (expand y w)
      (trans (cong₂ (λ p q → Δ * p + -[1+ 0 ] * q) (trans (jm-upper T w) (cong (_+_ (T w)) (eigen x (act σ w)))) (eigen y w))
        (solve 4 (λ bx by t u → (by :- bx) :* (t :+ bx :* u) :+ con (-[1+ 0 ]) :* (by :* t) := bx :* ((by :- bx) :* u :+ con (-[1+ 0 ]) :* t))
          refl (β x) (β y) (T w) (swapped T w)))

    swapped-eigen-x : ∀ w → X x intertwined w ≡ β y * intertwined w
    swapped-eigen-x w = trans (expand x w)
      (trans (cong₂ (λ p q → Δ * p + -[1+ 0 ] * q) (trans (jm-lower T w) (cong (_- T w) (eigen y (act σ w)))) (eigen x w))
        (solve 4 (λ bx by t u → (by :- bx) :* (by :* u :- t) :+ con (-[1+ 0 ]) :* (bx :* t) := by :* ((by :- bx) :* u :+ con (-[1+ 0 ]) :* t))
          refl (β x) (β y) (T w) (swapped T w)))

    swapped-eigen-other : ∀ μ → ¬ μ ≡ x → ¬ μ ≡ y → ∀ w → X μ intertwined w ≡ β μ * intertwined w
    swapped-eigen-other μ nx ny w = trans (expand μ w)
      (trans (cong₂ (λ p q → Δ * p + -[1+ 0 ] * q) (trans (jm-other μ nx ny T w) (eigen μ (act σ w))) (eigen μ w))
        (solve 4 (λ D b t u → D :* (b :* u) :+ con (-[1+ 0 ]) :* (b :* t) := b :* (D :* u :+ con (-[1+ 0 ]) :* t))
          refl Δ (β μ) (T w) (swapped T w)))

    swapped-eigen : ∀ μ w → X μ intertwined w ≡ β (swap x y μ) * intertwined w
    swapped-eigen μ w = go (swap-cases x y (λ e → succ-distinct xy (sym e)) μ)
      where
      at : ∀ {ν κ} → μ ≡ ν → swap x y μ ≡ κ → X ν intertwined w ≡ β κ * intertwined w → X μ intertwined w ≡ β (swap x y μ) * intertwined w
      at refl q h = trans h (cong (λ κ → β κ * intertwined w) (sym q))
      go : _ → X μ intertwined w ≡ β (swap x y μ) * intertwined w
      go (inj₁ (e , q)) = at e q (swapped-eigen-x w)
      go (inj₂ (inj₁ (e , q))) = at e q (swapped-eigen-y w)
      go (inj₂ (inj₂ (nx , ny , q))) = at refl q (swapped-eigen-other μ nx ny w)
