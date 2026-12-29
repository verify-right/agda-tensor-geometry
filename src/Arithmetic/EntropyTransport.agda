{-# OPTIONS --safe --without-K #-}
-- Transport of entropy certificates between count vectors of equal total.
--
-- Statement.  If Σ u = Σ v = N and dist v u = Σ (v z ∸ u z) = t, then
--   `transport`: u is reached from v by t unit moves (`Arithmetic.EntropyMoves.Moves`), each at a letter of count < N;
--   `pp-near`:  pp u ≤ (N²)^t · pp v   where pp m = ∏ m z ^ m z;
--   `entropy-near`:  N^N ≤ B · pp u  implies  N^N ≤ (B · (N²)^t) · pp v.
-- Proof idea.  While the vectors differ, pick a letter x with excess and a letter y with deficit; move one unit
-- from x to y.  The distance drops by one (`dist-stp`) and the total is unchanged (`sum-stp`).  Apply `moves-bound`.
module Arithmetic.EntropyTransport where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _∸_; _≤_; _<_; z≤n; s≤s)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin) renaming (zero to fz; suc to fs)
open import Data.Fin.Properties using (_≟_)
open import Data.Product.Base using (∃; _×_; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Function.Base using (_∘_)
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Nullary.Decidable using (⌊_⌋)
open import Data.Bool.Base using (if_then_else_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
open import Arithmetic.MixedRadixGraph using (sum; sum-cong; sum-add; δ; δ-yes; δ-no; δ-sum)
open import Arithmetic.EntropyMoves using (Move; Moves; done; step; pp; moves-bound)
open import Arithmetic.EntropyGibbs using (Π-cong)
open import Data.Nat.Base using (_^_)

-- distance: total excess of u over v
dist : ∀ {d} → (Fin d → ℕ) → (Fin d → ℕ) → ℕ
dist u v = sum (λ z → u z ∸ v z)

max-id : ∀ a b → (a ∸ b) + b ≡ (b ∸ a) + a
max-id a b with NP.≤-total a b
... | inj₁ h = trans (cong (_+ b) (NP.m≤n⇒m∸n≡0 h)) (trans (NP.+-identityˡ b) (sym (NP.m∸n+n≡m h)))
... | inj₂ h = trans (NP.m∸n+n≡m h) (sym (trans (cong (_+ a) (NP.m≤n⇒m∸n≡0 h)) (NP.+-identityˡ a)))

dist-sym : ∀ {d} (u v : Fin d → ℕ) → sum u ≡ sum v → dist v u ≡ dist u v
dist-sym u v hs = NP.+-cancelʳ-≡ (sum v) _ _
  (trans (cong (dist v u +_) (sym hs))
    (trans (sym (sum-add (λ z → v z ∸ u z) u))
      (trans (sym (sum-cong (λ z → max-id (u z) (v z))))
        (sum-add (λ z → u z ∸ v z) v))))

le-sum : ∀ {d} (f : Fin d → ℕ) z → f z ≤ sum f
le-sum {suc d} f fz = NP.m≤m+n (f fz) _
le-sum {suc d} f (fs z) = NP.≤-trans (le-sum (f ∘ fs) z) (NP.m≤n+m _ (f fz))

dist-zero : ∀ {d} (u v : Fin d → ℕ) → dist u v ≡ 0 → ∀ z → u z ∸ v z ≡ 0
dist-zero u v h z = NP.n≤0⇒n≡0 (NP.≤-trans (le-sum (λ z → u z ∸ v z) z) (NP.≤-reflexive h))

find : ∀ {d} (u v : Fin d → ℕ) → 0 < dist u v → ∃ λ x → v x < u x
find {zero} u v ()
find {suc d} u v pos = aux (u fz ∸ v fz) refl pos
  where
  aux : ∀ a → a ≡ u fz ∸ v fz → 0 < a + dist (u ∘ fs) (v ∘ fs) → ∃ λ x → v x < u x
  aux zero e p = let x , h = find (u ∘ fs) (v ∘ fs) p in fs x , h
  aux (suc a) e _ = fz , NP.m∸n≢0⇒n<m (λ q → NP.1+n≢0 (trans e q))

------------------------------------------------------------------------
-- One step: move a unit from x to y

stp : ∀ {d} → (Fin d → ℕ) → Fin d → Fin d → Fin d → ℕ
stp u x y z = if ⌊ z ≟ x ⌋ then u z ∸ 1 else (if ⌊ z ≟ y ⌋ then suc (u z) else u z)

stp-x : ∀ {d} (u : Fin d → ℕ) x y → stp u x y x ≡ u x ∸ 1
stp-x u x y with x ≟ x
... | yes _ = refl
... | no ne = ⊥-elim (ne refl)

stp-y : ∀ {d} (u : Fin d → ℕ) x y → y ≢ x → stp u x y y ≡ suc (u y)
stp-y u x y ne with y ≟ x | y ≟ y
... | yes e | _ = ⊥-elim (ne e)
... | no _ | yes _ = refl
... | no _ | no ne′ = ⊥-elim (ne′ refl)

stp-else : ∀ {d} (u : Fin d → ℕ) x y z → z ≢ x → z ≢ y → stp u x y z ≡ u z
stp-else u x y z nx ny with z ≟ x | z ≟ y
... | yes e | _ = ⊥-elim (nx e)
... | no _ | yes e = ⊥-elim (ny e)
... | no _ | no _ = refl

suc-pred : ∀ k → 0 < k → k ≡ suc (k ∸ 1)
suc-pred (suc k) _ = refl

pred-add : ∀ k → 0 < k → (k ∸ 1) + 1 ≡ k + 0
pred-add (suc k) _ = trans (NP.+-comm k 1) (sym (NP.+-identityʳ (suc k)))

sum-stp : ∀ {d} (u : Fin d → ℕ) x y → x ≢ y → 0 < u x → sum (stp u x y) ≡ sum u
sum-stp {d} u x y x≢y pos = NP.+-cancelʳ-≡ 1 _ _
  (trans (cong (sum (stp u x y) +_) (sym (δ-sum x 1)))
    (trans (sym (sum-add (stp u x y) (λ z → δ z x 1)))
      (trans (sum-cong pt)
        (trans (sum-add u (λ z → δ z y 1)) (cong (sum u +_) (δ-sum y 1))))))
  where
  PT : Fin d → Set
  PT z = stp u x y z + δ z x 1 ≡ u z + δ z y 1
  pt-x : PT x
  pt-x = trans (cong₂ _+_ (stp-x u x y) (δ-yes {_} {x} {x} {1} refl))
           (trans (pred-add (u x) pos) (cong (u x +_) (sym (δ-no {_} {x} {y} {1} x≢y))))
  pt-y : PT y
  pt-y = trans (cong₂ _+_ (stp-y u x y (λ e → x≢y (sym e))) (δ-no {_} {y} {x} {1} (λ e → x≢y (sym e))))
           (trans (NP.+-identityʳ _) (trans (NP.+-comm 1 (u y)) (cong (u y +_) (sym (δ-yes {_} {y} {y} {1} refl)))))
  pt : ∀ z → PT z
  pt z = go (z ≟ x) (z ≟ y)
    where
    go : Dec (z ≡ x) → Dec (z ≡ y) → PT z
    go (yes e) _ = subst PT (sym e) pt-x
    go (no _) (yes e) = subst PT (sym e) pt-y
    go (no nx) (no ny) = trans (cong₂ _+_ (stp-else u x y z nx ny) (δ-no {_} {z} {x} {1} nx))
                           (cong (u z +_) (sym (δ-no {_} {z} {y} {1} ny)))

pred-dist : ∀ k w → w < k → ((k ∸ 1) ∸ w) + 1 ≡ k ∸ w
pred-dist (suc q) w (s≤s le) = trans (NP.+-comm (q ∸ w) 1) (sym (NP.+-∸-assoc 1 le))

dist-stp : ∀ {d} (u v : Fin d → ℕ) x y → x ≢ y → v x < u x → u y < v y → dist (stp u x y) v + 1 ≡ dist u v
dist-stp {d} u v x y x≢y vx uy =
  trans (cong (dist (stp u x y) v +_) (sym (δ-sum x 1)))
    (trans (sym (sum-add (λ z → stp u x y z ∸ v z) (λ z → δ z x 1))) (sum-cong pt))
  where
  PT : Fin d → Set
  PT z = (stp u x y z ∸ v z) + δ z x 1 ≡ u z ∸ v z
  y≢x : y ≢ x
  y≢x e = x≢y (sym e)
  pt-x : PT x
  pt-x = trans (cong₂ _+_ (cong (_∸ v x) (stp-x u x y)) (δ-yes {_} {x} {x} {1} refl)) (pred-dist (u x) (v x) vx)
  pt-y : PT y
  pt-y = trans (cong₂ _+_ (cong (_∸ v y) (stp-y u x y y≢x)) (δ-no {_} {y} {x} {1} y≢x))
           (trans (cong (_+ 0) (NP.m≤n⇒m∸n≡0 uy)) (sym (NP.m≤n⇒m∸n≡0 (NP.<⇒≤ uy))))
  pt : ∀ z → PT z
  pt z = go (z ≟ x) (z ≟ y)
    where
    go : Dec (z ≡ x) → Dec (z ≡ y) → PT z
    go (yes e) _ = subst PT (sym e) pt-x
    go (no _) (yes e) = subst PT (sym e) pt-y
    go (no nx) (no ny) = trans (cong₂ _+_ (cong (_∸ v z) (stp-else u x y z nx ny)) (δ-no {_} {z} {x} {1} nx)) (NP.+-identityʳ _)

transport : ∀ {d} t (u v : Fin d → ℕ) → sum u ≡ sum v → dist u v ≡ t
  → ∃ λ v′ → (∀ z → v′ z ≡ v z) × Moves (sum v) t u v′
transport zero u v hs e = u , (λ z → NP.≤-antisym (NP.m∸n≡0⇒m≤n (dist-zero u v e z)) (NP.m∸n≡0⇒m≤n (dist-zero v u (trans (dist-sym u v hs) e) z))) , done
transport (suc t) u v hs e =
  let x , vx = find u v (subst (0 <_) (sym e) (s≤s z≤n))
      y , uy = find v u (subst (0 <_) (sym (trans (dist-sym u v hs) e)) (s≤s z≤n))
      x≢y : x ≢ y
      x≢y q = NP.<-asym vx (subst (λ w → u w < v w) (sym q) uy)
      mv : Move u (stp u x y)
      mv = record { x = x ; y = y ; x≢y = x≢y ; p = u x ∸ 1 ; mx = suc-pred (u x) (NP.≤-trans (s≤s z≤n) vx)
                  ; mx′ = stp-x u x y ; my′ = stp-y u x y (λ q → x≢y (sym q)) ; same = stp-else u x y }
      hB : suc (u y) ≤ sum v
      hB = NP.≤-trans uy (le-sum v y)
      hs′ : sum (stp u x y) ≡ sum v
      hs′ = trans (sum-stp u x y x≢y (NP.≤-trans (s≤s z≤n) vx)) hs
      e′ : dist (stp u x y) v ≡ t
      e′ = NP.+-cancelʳ-≡ 1 _ _ (trans (dist-stp u v x y x≢y vx uy) (trans e (NP.+-comm 1 t)))
      v′ , eq , rest = transport t (stp u x y) v hs′ e′
  in v′ , eq , step mv hB rest

-- pp is bounded along unit-move distance: if u, v have equal totals N and dist v u = t,
-- then pp u ≤ (N²)^t · pp v.
pp-near : ∀ {d} t (u v : Fin d → ℕ) → sum u ≡ sum v → dist v u ≡ t → pp u ≤ (sum u * sum u) ^ t * pp v
pp-near t u v hs e with transport t v u (sym hs) e
... | u′ , eq , mvs = NP.≤-trans (NP.≤-reflexive (Π-cong (λ z → cong₂ _^_ (sym (eq z)) (sym (eq z)))))
                         (moves-bound mvs)

-- Entropy certificates transfer along unit moves: if N^N ≤ B · pp u, then N^N ≤ (B · (N²)^t) · pp v.
entropy-near : ∀ {d} t B (u v : Fin d → ℕ) → sum u ≡ sum v → dist v u ≡ t
  → sum u ^ sum u ≤ B * pp u → sum u ^ sum u ≤ (B * (sum u * sum u) ^ t) * pp v
entropy-near t B u v hs e h = NP.≤-trans h
  (NP.≤-trans (NP.*-monoʳ-≤ B (pp-near t u v hs e)) (NP.≤-reflexive (sym (NP.*-assoc B ((sum u * sum u) ^ t) (pp v)))))
