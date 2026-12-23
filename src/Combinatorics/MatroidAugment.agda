{-# OPTIONS --safe --without-K #-}
-- Augmenting a common independent set along a shortest path of the exchange graph
-- (Schrijver, Combinatorial Optimization, Thm 41.2; Edmonds 1970).
--
-- For I independent in M₁ and M₂:
--   Arc u v     u ∈ I, v ∉ I, I−u+v ∈ M₁         (u → v)
--               u ∉ I, v ∈ I, I−v+u ∈ M₂         (u → v)
--   Src x       x ∉ I, I+x ∈ M₁
--   Snk x       x ∉ I, I+x ∈ M₂
-- A shortest source–sink walk toggles to a common independent set of size |I|+1
-- (`augment`); if no walk exists, the vertices reachable from the sources give the dual
-- certificate (`certificate`).
module Combinatorics.MatroidAugment where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _∸_; _<_; _≤_; s≤s; z≤n)
open import Data.Nat.Properties using (≤-refl; ≤-trans; n≤1+n; n<1+n; <-trans; m∸[m∸n]≡n; m∸n≤m; ∸-suc; ∸-monoʳ-≤; ∸-monoʳ-<)
open import Data.Fin.Base using (Fin)
open import Data.Bool.Base using (Bool; true; false; not)
open import Data.Bool.Properties using () renaming (_≟_ to _≟ᵇ_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Product.Base using (_×_; _,_; Σ; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Relation.Nullary.Decidable using (_×?_; _⊎?_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Combinatorics.FinSet
open import Combinatorics.Matroid
open import Combinatorics.MatroidChain using (Idx)
open import Combinatorics.MatroidWalk

------------------------------------------------------------------------
-- Arithmetic on reversed positions

not-inj : ∀ {a b} → not a ≡ b → a ≡ not b
not-inj {true} refl = refl
not-inj {false} refl = refl

suc-sub : ∀ k x → suc x ≤ k → suc (k ∸ suc x) ≡ k ∸ x
suc-sub (suc k) x (s≤s h) = sym (∸-suc h)

par-sub : ∀ i k → i ≤ k → par k ≡ false → par (k ∸ i) ≡ par i
par-sub zero k _ e = e
par-sub (suc i) k h e = not-inj (trans (cong par (suc-sub k i h)) (par-sub i k (≤-trans (n≤1+n i) h) e))

-- Reversed positions that are at least three apart stay at least two apart.
gap2 : ∀ a b k → suc (suc a) < b → b ≤ k → suc (suc (k ∸ b)) ≤ k ∸ a
gap2 a b k ab bk =
  ≤-trans (s≤s (∸-monoʳ-< {m = k} {n = b} {o = suc a} (<-trans (n<1+n (suc a)) ab) bk))
          (∸-monoʳ-< {m = k} {n = suc a} {o = a} (n<1+n a)
             (≤-trans (n≤1+n (suc a)) (≤-trans (n≤1+n (suc (suc a))) (≤-trans ab bk))))

------------------------------------------------------------------------
-- The exchange graph of a common independent set

module Exchange2 {n : ℕ} (M₁ M₂ : Matroid n) (I : Mask n) (h₁ : Matroid.Ind M₁ I) (h₂ : Matroid.Ind M₂ I) where
  module A1 = Matroid M₁
  module A2 = Matroid M₂

  Arc : Fin n → Fin n → Set
  Arc u v = (I u ≡ true × I v ≡ false × A1.Ind (swap I u v))
          ⊎ (I u ≡ false × I v ≡ true × A2.Ind (swap I v u))

  Src Snk : Fin n → Set
  Src x = I x ≡ false × A1.Ind (add I x)
  Snk x = I x ≡ false × A2.Ind (add I x)

  Arc? : ∀ u v → Dec (Arc u v)
  Arc? u v = ((I u ≟ᵇ true) ×? ((I v ≟ᵇ false) ×? A1.Ind? (swap I u v)))
           ⊎? ((I u ≟ᵇ false) ×? ((I v ≟ᵇ true) ×? A2.Ind? (swap I v u)))

  Src? : ∀ x → Dec (Src x)
  Src? x = (I x ≟ᵇ false) ×? A1.Ind? (add I x)

  Snk? : ∀ x → Dec (Snk x)
  Snk? x = (I x ≟ᵇ false) ×? A2.Ind? (add I x)

  open import Combinatorics.ShortestPath Arc Arc? Src Snk Src? Snk? public

  arc-out : ∀ {u v} → I u ≡ true → Arc u v → I v ≡ false × A1.Ind (swap I u v)
  arc-out e (inj₁ (_ , iv , a)) = iv , a
  arc-out e (inj₂ (iu , _)) = ⊥-elim (false≢true (trans (sym iu) e))

  arc-in : ∀ {u v} → I u ≡ false → Arc u v → I v ≡ true × A2.Ind (swap I v u)
  arc-in e (inj₂ (_ , iv , a)) = iv , a
  arc-in e (inj₁ (iu , _)) = ⊥-elim (false≢true (trans (sym e) iu))

  arc-par : ∀ {u v} b → I u ≡ b → Arc u v → I v ≡ not b
  arc-par true e a = proj₁ (arc-out e a)
  arc-par false e a = proj₁ (arc-in e a)

  walk-par : ∀ {k t} (W : Walk k t) → ∀ i → i ≤ k → I (Walk.vtx W i) ≡ par i
  walk-par W zero _ = proj₁ (Walk.src0 W)
  walk-par W (suc i) h = arc-par (par i) (walk-par W i (≤-trans (n≤1+n i) h)) (Walk.arcs W i h)

  par-even-inv : ∀ k → par k ≡ false → Σ ℕ λ m → k ≡ pos2 m
  par-even-inv k e with par-split k
  ... | inj₁ (m , q) = m , q
  ... | inj₂ (m , refl) = ⊥-elim (false≢true (trans (sym e) (par-odd m)))

------------------------------------------------------------------------
-- Augmentation along a shortest path

module Augment {n : ℕ} (M₁ M₂ : Matroid n) (I : Mask n) (h₁ : Matroid.Ind M₁ I) (h₂ : Matroid.Ind M₂ I) where
  open Exchange2 M₁ M₂ I h₁ h₂

  augment-pos : ∀ m {t} (W : Walk (pos2 m) t) → (∀ j → j < pos2 m → NoSink j) → Snk t
    → Σ (Mask n) λ F → A1.Ind F × A2.Ind F × cnt F ≡ suc (cnt I)
  augment-pos m {t} W acc sn = J1 , proj₁ C1.final , ind2 , C1.cnt-final
    where
    open Walk W using (vtx)
    module S = Shortest W acc
    k : ℕ
    k = pos2 m
    le3 : ∀ {i} → i < m → suc (suc (pos2 i)) ≤ k
    le3 = pos2-<
    le2 : ∀ {i} → i < m → suc (pos2 i) ≤ k
    le2 im = ≤-trans (n≤1+n _) (pos2-< im)
    par-I : ∀ i → i ≤ k → I (vtx i) ≡ par i
    par-I = walk-par W
    I-odd : ∀ {i} → i < m → I (vtx (suc (pos2 i))) ≡ true
    I-odd {i} im = trans (par-I _ (le2 im)) (par-odd i)
    I-even : ∀ {i} → i < m → I (vtx (suc (suc (pos2 i)))) ≡ false
    I-even {i} im = trans (par-I _ (le3 im)) (par-even (suc i))

    D1 : WalkData M₁ I vtx m
    D1 = record
      { hI = h₁ ; src = proj₂ (Walk.src0 W) ; parity = par-I ; inj = S.inj
      ; a = λ i im → proj₂ (arc-out (I-odd im) (Walk.arcs W (suc (pos2 i)) (le3 im)))
      ; nd = λ i im ind → S.not-src (suc (suc (pos2 i))) (s≤s z≤n) (le3 im) (I-even im , ind)
      ; b = λ i j im jm ind → S.no-shortcut (suc (pos2 j)) (suc (suc (pos2 i)))
              (s≤s (s≤s (≤-trans (n≤1+n _) (pos2-< jm)))) (le3 im)
              (inj₁ (I-odd (<-trans jm im) , I-even im , ind)) }
    module C1 = WalkChain M₁ I vtx m D1

    r : ℕ → Fin n
    r i = vtx (k ∸ i)

    sk : ∀ {i} → i < m → suc (k ∸ suc (suc (pos2 i))) ≡ k ∸ suc (pos2 i)
    sk {i} im = suc-sub k (suc (pos2 i)) (le3 im)

    rI-odd : ∀ {i} → i < m → I (r (suc (pos2 i))) ≡ true
    rI-odd {i} im = trans (par-I _ (m∸n≤m k (suc (pos2 i)))) (trans (par-sub (suc (pos2 i)) k (le2 im) (par-even m)) (par-odd i))
    rI-even : ∀ {i} → i < m → I (r (suc (suc (pos2 i)))) ≡ false
    rI-even {i} im = trans (par-I _ (m∸n≤m k (suc (suc (pos2 i))))) (trans (par-sub (suc (suc (pos2 i))) k (le3 im) (par-even m)) (par-even (suc i)))

    D2 : WalkData M₂ I r m
    D2 = record
      { hI = h₂ ; src = subst (λ v → A2.Ind (add I v)) (sym (Walk.at W)) (proj₂ sn)
      ; parity = λ i ik → trans (par-I _ (m∸n≤m k i)) (par-sub i k ik (par-even m))
      ; inj = λ a b ak bk e → trans (sym (m∸[m∸n]≡n ak)) (trans (cong (k ∸_) (S.inj _ _ (m∸n≤m k a) (m∸n≤m k b) e)) (m∸[m∸n]≡n bk))
      ; a = λ i im → proj₂ (arc-in (rI-even im) (arcR i im))
      ; nd = λ i im ind → S.not-sink (k ∸ suc (suc (pos2 i))) (subst (_≤ k) (sym (sk im)) (m∸n≤m k (suc (pos2 i)))) (rI-even im , ind)
      ; b = λ i j im jm ind → S.no-shortcut (k ∸ suc (suc (pos2 i))) (k ∸ suc (pos2 j))
              (gap2 (suc (pos2 j)) (suc (suc (pos2 i))) k (s≤s (s≤s (pos2-< jm))) (le3 im))
              (m∸n≤m k (suc (pos2 j)))
              (inj₂ (rI-even im , rI-odd (<-trans jm im) , ind)) }
      where
      arcR : ∀ i → i < m → Arc (r (suc (suc (pos2 i)))) (r (suc (pos2 i)))
      arcR i im = subst (λ q → Arc (vtx (k ∸ suc (suc (pos2 i)))) (vtx q)) (sk im)
                    (Walk.arcs W (k ∸ suc (suc (pos2 i))) (subst (_≤ k) (sym (sk im)) (m∸n≤m k (suc (pos2 i)))))
    module C2 = WalkChain M₂ I r m D2

    J1 : Mask n
    J1 = C1.J m

    Pos-rev : ∀ x → Pos r m x → Pos vtx m x
    Pos-rev x (i , ik , e) = k ∸ i , m∸n≤m k i , e

    Pos-rev⁻ : ∀ x → Pos vtx m x → Pos r m x
    Pos-rev⁻ x (j , jk , e) = k ∸ j , m∸n≤m k j , trans e (cong vtx (sym (m∸[m∸n]≡n jk)))

    toggle-rev : ∀ x → C2.Toggle x → C1.Toggle x
    toggle-rev x (inj₁ (ix , np)) = inj₁ (ix , λ p → np (Pos-rev⁻ x p))
    toggle-rev x (inj₂ (ix , p)) = inj₂ (ix , Pos-rev x p)

    toggle-rev⁻ : ∀ x → C1.Toggle x → C2.Toggle x
    toggle-rev⁻ x (inj₁ (ix , np)) = inj₁ (ix , λ p → np (Pos-rev x p))
    toggle-rev⁻ x (inj₂ (ix , p)) = inj₂ (ix , Pos-rev⁻ x p)

    J1≈J2 : J1 ≈ C2.J m
    J1≈J2 x = bool-ext (λ p → C2.Jtoggle⁻ x (toggle-rev⁻ x (C1.Jtoggle x p)))
                        (λ p → C1.Jtoggle⁻ x (toggle-rev x (C2.Jtoggle x p)))

    ind2 : A2.Ind J1
    ind2 = A2.ext (≈-sym J1≈J2) (proj₁ C2.final)

  augment : ∀ {k t} (W : Walk k t) → (∀ j → j < k → NoSink j) → Snk t
    → Σ (Mask n) λ F → A1.Ind F × A2.Ind F × cnt F ≡ suc (cnt I)
  augment {k} W acc sn with par-even-inv k (trans (sym (walk-par W k ≤-refl)) (trans (cong I (Walk.at W)) (proj₁ sn)))
  ... | m , refl = augment-pos m W acc sn
