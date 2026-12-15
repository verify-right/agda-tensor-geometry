{-# OPTIONS --safe --without-K #-}
-- Constructive recognition of rank-one tensors over a field.
--
-- A tensor T of shape ds (a function on `Index ds`) is rank one when T x = s · ∏ₖ uₖ(xₖ) for vectors uₖ and a scalar s.
-- Criterion (coordinate exchange): for every leg q and all indices x, y,
--     T x · T y = T(x[q := yq]) · T(y[q := xq]).                          (`Exchange`)
-- Theorem `recognize`: if T satisfies `Exchange`, then either every entry is 0, or a pivot p with T p ≠ 0 exists
-- and T = pure s us with explicit factors (`pivot-factors`). The pivot is found by a finite search (`search`), which needs
-- only a decision for x = 0. Conversely every pure tensor satisfies `Exchange` (`pure-exchange`).
-- Proof of `pivot-factors`, by induction on the shape: exchange on the first leg with y = p gives
--     T(i, is) · T p = T(p₀, is) · T(i, ps),
-- so T(i, is) = (T(i, ps)/T p) · T(p₀, is); the slice T(p₀, ·) satisfies `Exchange` and is nonzero at ps.
-- The pivot's inverse exists because T p ≠ 0 in a field; for an arbitrary ring one cannot divide, and the criterion alone
-- does not give a factorization. Zero-order tensors (shape []) are scalars, hence pure; an empty leg makes `Index ds` empty,
-- and then every entry is vacuously 0. The exchange criterion is the one stated for TauCeti LinearAlgebra/Tensor/RankLE.lean; that Lean file was not read here, so
-- this is an independent proof of the criterion for fields with decidable zero.
open import Algebra.Bundles using (CommutativeRing)
open import Relation.Nullary using (¬_)
open import Data.Product.Base using (∃)
module Tensor.RankOne {c ℓ} (R : CommutativeRing c ℓ) (inv : ∀ x → ¬ CommutativeRing._≈_ R x (CommutativeRing.0# R) → ∃ λ y → CommutativeRing._≈_ R (CommutativeRing._*_ R x y) (CommutativeRing.1# R)) where

open CommutativeRing R hiding (zero)
open import Level using (_⊔_)
open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Fin.Base as Fin using (Fin)
open import Data.List.Base using (List; []; _∷_)
open import Data.Product.Base using (Σ; ∃; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Polymorphic.Base using (⊤; tt)
import Data.Unit.Base as U
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality as E using (_≡_)
open import Relation.Binary.Reasoning.Setoid setoid
open import Tensor.Index using (Shape; Index)
open import Ring.IntegerSolver R using (solve; _:=_; _:+_; _:*_; :-_; con)

Tensor : Shape → Set c
Tensor ds = Index ds → Carrier

-- Positions of legs, with their dimensions.
data Pos : Shape → Set where
  here : ∀ {d ds} → Pos (d ∷ ds)
  there : ∀ {d ds} → Pos ds → Pos (d ∷ ds)

dim : ∀ {ds} → Pos ds → ℕ
dim (here {d}) = d
dim (there q) = dim q

get : ∀ {ds} (q : Pos ds) → Index ds → Fin (dim q)
get here (i , _) = i
get (there q) (_ , is) = get q is

put : ∀ {ds} (q : Pos ds) → Fin (dim q) → Index ds → Index ds
put here v (_ , is) = v , is
put (there q) v (i , is) = i , put q v is

Exchange : ∀ {ds} → Tensor ds → Set ℓ
Exchange {ds} T = ∀ (q : Pos ds) x y → T x * T y ≈ T (put q (get q y) x) * T (put q (get q x) y)

-- Pure tensors s · ∏ₖ uₖ(xₖ).
Factors : Shape → Set c
Factors [] = ⊤
Factors (d ∷ ds) = (Fin d → Carrier) × Factors ds

pure : ∀ ds → Carrier → Factors ds → Tensor ds
pure [] s tt U.tt = s
pure (d ∷ ds) s (u , us) (i , is) = u i * pure ds s us is

slice : ∀ {d ds} → Tensor (d ∷ ds) → Fin d → Tensor ds
slice T i is = T (i , is)

slice-exchange : ∀ {d ds} {T : Tensor (d ∷ ds)} → Exchange T → ∀ i → Exchange (slice T i)
slice-exchange ex i q x y = ex (there q) (i , x) (i , y)

------------------------------------------------------------------------
-- Factorization from a pivot

pivot-factors : ∀ ds (T : Tensor ds) → Exchange T → (p : Index ds) → ¬ T p ≈ 0# →
  Σ Carrier λ s → Σ (Factors ds) λ us → ∀ x → T x ≈ pure ds s us x
pivot-factors [] T ex U.tt nz = T U.tt , tt , λ { U.tt → refl }
pivot-factors (d ∷ ds) T ex (p₀ , ps) nz with pivot-factors ds (slice T p₀) (slice-exchange ex p₀) ps nz | inv (T (p₀ , ps)) nz
... | s , us , eq | k , ck = s , ((λ i → T (i , ps) * k) , us) , λ { (i , is) → step i is }
  where
  step : ∀ i is → T (i , is) ≈ (T (i , ps) * k) * pure ds s us is
  step i is = begin
    T (i , is)                                      ≈⟨ sym (*-identityʳ _) ⟩
    T (i , is) * 1#                                 ≈⟨ *-congˡ (sym ck) ⟩
    T (i , is) * (T (p₀ , ps) * k)                  ≈⟨ sym (*-assoc _ _ _) ⟩
    (T (i , is) * T (p₀ , ps)) * k                  ≈⟨ *-congʳ (ex here (i , is) (p₀ , ps)) ⟩
    (T (p₀ , is) * T (i , ps)) * k                  ≈⟨ swap (T (p₀ , is)) (T (i , ps)) k ⟩
    (T (i , ps) * k) * T (p₀ , is)                  ≈⟨ *-congˡ (eq is) ⟩
    (T (i , ps) * k) * pure ds s us is                 ∎
    where swap : ∀ x y z → (x * y) * z ≈ (y * z) * x
          swap = solve 3 (λ x y z → (x :* y) :* z := (y :* z) :* x) refl

------------------------------------------------------------------------
-- Pivot search (finite, decidable zero test)

module _ (zero? : ∀ x → x ≈ 0# ⊎ ¬ x ≈ 0#) where

  searchF : ∀ {ds} n (G : Fin n → Tensor ds) →
    (∀ i → (∀ x → G i x ≈ 0#) ⊎ Σ (Index ds) (λ p → ¬ G i p ≈ 0#)) →
    (∀ i x → G i x ≈ 0#) ⊎ Σ (Fin n × Index ds) (λ ip → ¬ G (proj₁ ip) (proj₂ ip) ≈ 0#)
  searchF ℕ.zero G h = inj₁ (λ ())
  searchF (ℕ.suc n) G h with h Fin.zero
  ... | inj₂ (p , nz) = inj₂ ((Fin.zero , p) , nz)
  ... | inj₁ z0 with searchF n (λ i → G (Fin.suc i)) (λ i → h (Fin.suc i))
  ...   | inj₂ ((j , p) , nz) = inj₂ ((Fin.suc j , p) , nz)
  ...   | inj₁ rest = inj₁ (λ { Fin.zero → z0 ; (Fin.suc i) → rest i })

  search : ∀ ds (T : Tensor ds) → (∀ x → T x ≈ 0#) ⊎ Σ (Index ds) (λ p → ¬ T p ≈ 0#)
  search [] T with zero? (T U.tt)
  ... | inj₁ z = inj₁ (λ { U.tt → z })
  ... | inj₂ nz = inj₂ (U.tt , nz)
  search (d ∷ ds) T with searchF d (slice T) (λ i → search ds (slice T i))
  ... | inj₁ z = inj₁ (λ { (i , is) → z i is })
  ... | inj₂ (ip , nz) = inj₂ (ip , nz)

  -- Recognition: an exchange-closed tensor is zero or explicitly pure.
  recognize : ∀ ds (T : Tensor ds) → Exchange T →
    (∀ x → T x ≈ 0#) ⊎ Σ Carrier (λ s → Σ (Factors ds) λ us → ∀ x → T x ≈ pure ds s us x)
  recognize ds T ex with search ds T
  ... | inj₁ z = inj₁ z
  ... | inj₂ (p , nz) = inj₂ (pivot-factors ds T ex p nz)

------------------------------------------------------------------------
-- Pure tensors satisfy the exchange criterion

private
  quad : ∀ x y a b a′ b′ → a * b ≈ a′ * b′ → (x * a) * (y * b) ≈ (x * a′) * (y * b′)
  quad x y a b a′ b′ e = begin
    (x * a) * (y * b)   ≈⟨ shuffle x a y b ⟩
    (x * y) * (a * b)   ≈⟨ *-congˡ e ⟩
    (x * y) * (a′ * b′) ≈⟨ sym (shuffle x a′ y b′) ⟩
    (x * a′) * (y * b′) ∎
    where shuffle : ∀ x a y b → (x * a) * (y * b) ≈ (x * y) * (a * b)
          shuffle = solve 4 (λ x a y b → (x :* a) :* (y :* b) := (x :* y) :* (a :* b)) refl

pure-exchange : ∀ ds s us → Exchange (pure ds s us)
pure-exchange [] s us () x y
pure-exchange (d ∷ ds) s (u , us) here (i , is) (j , js) = solve 4
  (λ ui a uj b → (ui :* a) :* (uj :* b) := (uj :* a) :* (ui :* b)) refl (u i) (pure ds s us is) (u j) (pure ds s us js)
pure-exchange (d ∷ ds) s (u , us) (there q) (i , is) (j , js) =
  quad (u i) (u j) _ _ _ _ (pure-exchange ds s us q is js)
