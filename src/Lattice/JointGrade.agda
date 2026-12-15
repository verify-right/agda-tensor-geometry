{-# OPTIONS --safe --without-K #-}
-- Joint-grade matrix of two ascending chains in a modular ℕ-valued lattice.
--
-- For chains A₀ ≤ A₁ ≤ … and B₀ ≤ B₁ ≤ … put rᵢⱼ = val (Aᵢ ∧ Bⱼ) and, for the cell
-- between (i, j) and (i+1, j+1),
--     X = Aᵢ ∧ Bⱼ₊₁,  Y = Aᵢ₊₁ ∧ Bⱼ,  Z = Aᵢ₊₁ ∧ Bⱼ₊₁,
--     mᵢⱼ = rel Z (X ∨ Y) = val Z − val (X ∨ Y)    (X ∨ Y ≤ Z, so this is a true difference).
-- Modularity of val on X, Y gives the balanced identity
--     mᵢⱼ + rᵢ,ⱼ₊₁ + rᵢ₊₁,ⱼ = rᵢ₊₁,ⱼ₊₁ + rᵢⱼ,
-- which telescopes: the rectangular sum of m over [0,p)×[0,q) satisfies
--     Σ m + r p 0 + r 0 q = r p q + r 0 0
-- (`reconstruct`), and the table m is determined by these sums (`unique`).
-- No adapted basis is used; the finite algebra mirrors the joint measure of
-- Edition/P/Auxiliary/F/FiltrationJointMeasureMarginals.lean (`jointMeasure_unique`).
module Lattice.JointGrade where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _∸_) renaming (_≤_ to _≤ₙ_)
open import Data.Nat.Properties using (+-cancelˡ-≡; +-cancelʳ-≡; ≤-antisym; m∸n+n≡m; m≤n⇒m∸n≡0)
open import Data.Nat.Solver using (module +-*-Solver)
open import Relation.Binary.PropositionalEquality as PE using (_≡_)

------------------------------------------------------------------------
-- Rectangular sums of an arbitrary ℕ-table

sumN : ℕ → (ℕ → ℕ) → ℕ
sumN zero    f = 0
sumN (suc n) f = sumN n f + f n

rect : (ℕ → ℕ → ℕ) → ℕ → ℕ → ℕ
rect t p q = sumN p (λ i → sumN q (t i))

-- Inclusion–exclusion: one more row and column adds the corner cell.
rect-cell : ∀ t p q → rect t (suc p) (suc q) + rect t p q ≡ (rect t (suc p) q + rect t p (suc q)) + t p q
rect-cell t p q = solve 5 (λ R S T c U → ((R :+ (S :+ c)) :+ U) := (((U :+ S) :+ R) :+ c)) PE.refl
    (rect t p (suc q)) (sumN q (t p)) 0 (t p q) (rect t p q)
  where open +-*-Solver

-- A table is determined by its rectangular sums.
unique : ∀ t t′ → (∀ p q → rect t p q ≡ rect t′ p q) → ∀ p q → t p q ≡ t′ p q
unique t t′ eq p q = +-cancelˡ-≡ (rect t (suc p) q + rect t p (suc q)) _ _ e
  where
  e : (rect t (suc p) q + rect t p (suc q)) + t p q ≡ (rect t (suc p) q + rect t p (suc q)) + t′ p q
  e = PE.trans (PE.sym (rect-cell t p q))
        (PE.trans (PE.cong₂ _+_ (eq (suc p) (suc q)) (eq p q))
          (PE.trans (rect-cell t′ p q)
            (PE.cong₂ (λ u v → (u + v) + t′ p q) (PE.sym (eq (suc p) q)) (PE.sym (eq p (suc q))))))

------------------------------------------------------------------------
-- Joint grades of two chains

open import Relation.Binary.Lattice.Bundles using (Lattice)

module Chains {c ℓ₁ ℓ₂} (L : Lattice c ℓ₁ ℓ₂) where
  open Lattice L renaming (Carrier to A)
  open import Lattice.Valued L using (Valuation; rel)

  module _ (V : Valuation) (Ch Dh : ℕ → A)
           (Ch↑ : ∀ i → Ch i ≤ Ch (suc i)) (Dh↑ : ∀ j → Dh j ≤ Dh (suc j)) where
    open Valuation V
    open +-*-Solver

    r : ℕ → ℕ → ℕ
    r i j = val (Ch i ∧ Dh j)

    X Y Z : ℕ → ℕ → A
    X i j = Ch i ∧ Dh (suc j)
    Y i j = Ch (suc i) ∧ Dh j
    Z i j = Ch (suc i) ∧ Dh (suc j)

    -- The joint multiplicity of the cell.
    m : ℕ → ℕ → ℕ
    m i j = rel V (Z i j) (X i j ∨ Y i j)

    X≤Z : ∀ i j → X i j ≤ Z i j
    X≤Z i j = ∧-greatest (trans (x∧y≤x _ _) (Ch↑ i)) (x∧y≤y _ _)
    Y≤Z : ∀ i j → Y i j ≤ Z i j
    Y≤Z i j = ∧-greatest (x∧y≤x _ _) (trans (x∧y≤y _ _) (Dh↑ j))

    XY≤Z : ∀ i j → (X i j ∨ Y i j) ≤ Z i j
    XY≤Z i j = ∨-least (X≤Z i j) (Y≤Z i j)

    -- X ∧ Y = Aᵢ ∧ Bⱼ
    meet-XY : ∀ i j → val (X i j ∧ Y i j) ≡ r i j
    meet-XY i j = ≤-antisym
      (val-mono (∧-greatest (trans (x∧y≤x _ _) (x∧y≤x _ _)) (trans (x∧y≤y _ _) (x∧y≤y _ _))))
      (val-mono (∧-greatest (∧-greatest (x∧y≤x _ _) (trans (x∧y≤y _ _) (Dh↑ j)))
                            (∧-greatest (trans (x∧y≤x _ _) (Ch↑ i)) (x∧y≤y _ _))))

    val-absorb : ∀ i j → val (Z i j ∨ (X i j ∨ Y i j)) ≡ val (Z i j)
    val-absorb i j = ≤-antisym (val-mono (∨-least refl (XY≤Z i j))) (val-mono (x≤x∨y _ _))

    m+XY : ∀ i j → m i j + val (X i j ∨ Y i j) ≡ r (suc i) (suc j)
    m+XY i j = PE.trans (PE.cong (λ w → (w ∸ val (X i j ∨ Y i j)) + val (X i j ∨ Y i j)) (val-absorb i j))
                 (m∸n+n≡m (val-mono (XY≤Z i j)))

    -- Balanced identity.
    balanced : ∀ i j → m i j + r i (suc j) + r (suc i) j ≡ r (suc i) (suc j) + r i j
    balanced i j = PE.trans (solve 4 (λ m x y n → (m :+ x) :+ y := m :+ (x :+ y)) PE.refl (m i j) (r i (suc j)) (r (suc i) j) 0)
      (PE.trans (PE.cong (m i j +_) (PE.sym (modular (X i j) (Y i j))))
        (PE.trans (PE.cong (λ w → m i j + (val (X i j ∨ Y i j) + w)) (meet-XY i j))
          (PE.trans (PE.sym (Data.Nat.Properties.+-assoc (m i j) _ _))
            (PE.cong (_+ r i j) (m+XY i j)))))

    -- Telescoping along a row: Σ_{j<q} mᵢⱼ = (rᵢ₊₁,q − rᵢ₊₁,0) − (rᵢ,q − rᵢ,0).
    row-sum : ∀ i q → sumN q (m i) + r i q + r (suc i) 0 ≡ r (suc i) q + r i 0
    row-sum i zero = solve 2 (λ a b → (con 0 :+ a) :+ b := b :+ a) PE.refl (r i 0) (r (suc i) 0)
    row-sum i (suc q) = +-cancelʳ-≡ (r i q + r (suc i) q) _ _
      (PE.trans (solve 8 (λ S′ mm a′ cc a d b0 d′ → (S′ :+ mm :+ a′ :+ cc) :+ (a :+ d) := (S′ :+ a :+ cc) :+ (mm :+ a′ :+ d))
                   PE.refl (sumN q (m i)) (m i q) (r i (suc q)) (r (suc i) 0) (r i q) (r (suc i) q) 0 0)
        (PE.trans (PE.cong₂ _+_ (row-sum i q) (balanced i q))
          (solve 6 (λ d b d′ a x y → (d :+ b) :+ (d′ :+ a) := (d′ :+ b) :+ (a :+ d))
                   PE.refl (r (suc i) q) (r i 0) (r (suc i) (suc q)) (r i q) 0 0)))

    -- Σ_{i<p, j<q} mᵢⱼ + r p 0 + r 0 q = r p q + r 0 0.
    reconstruct : ∀ p q → rect m p q + r p 0 + r 0 q ≡ r p q + r 0 0
    reconstruct zero q = solve 2 (λ a b → (con 0 :+ a) :+ b := b :+ a) PE.refl (r 0 0) (r 0 q)
    reconstruct (suc p) q = +-cancelʳ-≡ (r p q + r p 0) _ _
      (PE.trans (solve 8 (λ R s pq p0 sp0 q0 a b → (R :+ s :+ sp0 :+ q0) :+ (pq :+ p0) := (R :+ p0 :+ q0) :+ (s :+ pq :+ sp0))
                   PE.refl (rect m p q) (sumN q (m p)) (r p q) (r p 0) (r (suc p) 0) (r 0 q) 0 0)
        (PE.trans (PE.cong₂ _+_ (reconstruct p q) (row-sum p q))
          (solve 5 (λ pq r00 spq p0 x → (pq :+ r00) :+ (spq :+ p0) := (spq :+ r00) :+ (pq :+ p0))
                   PE.refl (r p q) (r 0 0) (r (suc p) q) (r p 0) 0)))

    -- The joint-grade table is the unique table with these rectangular sums.
    joint-unique : ∀ t → (∀ p q → rect t p q + r p 0 + r 0 q ≡ r p q + r 0 0) → ∀ p q → t p q ≡ m p q
    joint-unique t h = unique t m λ p q →
      +-cancelʳ-≡ (r p 0) _ _ (+-cancelʳ-≡ (r 0 q) _ _ (PE.trans (h p q) (PE.sym (reconstruct p q))))

    -- Telescoping along a column.
    col-sum : ∀ p j → sumN p (λ i → m i j) + r p j + r 0 (suc j) ≡ r p (suc j) + r 0 j
    col-sum zero j = solve 2 (λ a b → (con 0 :+ a) :+ b := b :+ a) PE.refl (r 0 j) (r 0 (suc j))
    col-sum (suc p) j = +-cancelʳ-≡ (r p j + r p (suc j)) _ _
      (PE.trans (solve 8 (λ S′ mm a′ cc a d b0 d′ → (S′ :+ mm :+ a′ :+ cc) :+ (a :+ d) := (S′ :+ a :+ cc) :+ (mm :+ d :+ a′))
                   PE.refl (sumN p (λ i → m i j)) (m p j) (r (suc p) j) (r 0 (suc j)) (r p j) (r p (suc j)) 0 0)
        (PE.trans (PE.cong₂ _+_ (col-sum p j) (balanced p j))
          (solve 6 (λ d b d′ a x y → (d :+ b) :+ (d′ :+ a) := (d′ :+ b) :+ (a :+ d))
                   PE.refl (r p (suc j)) (r 0 j) (r (suc p) (suc j)) (r p j) 0 0)))

    meet-eq : ∀ {x y} → x ≤ y → val (x ∧ y) ≡ val x
    meet-eq x≤y = ≤-antisym (val-mono (x∧y≤x _ _)) (val-mono (∧-greatest refl x≤y))

    meet-eq′ : ∀ {x y} → y ≤ x → val (x ∧ y) ≡ val y
    meet-eq′ y≤x = ≤-antisym (val-mono (x∧y≤y _ _)) (val-mono (∧-greatest y≤x refl))

    -- Row marginal: if D₀ ≤ Cᵢ ≤ D_q for all i, then Σ_{j<q} mᵢⱼ = val Cᵢ₊₁ − val Cᵢ.
    row-marginal : ∀ q → (∀ i → Dh 0 ≤ Ch i) → (∀ i → Ch i ≤ Dh q) → ∀ i →
                   sumN q (m i) + val (Ch i) ≡ val (Ch (suc i))
    row-marginal q lo hi i = +-cancelʳ-≡ (val (Dh 0)) _ _
      (PE.trans (PE.cong₂ (λ u v → sumN q (m i) + u + v) (PE.sym (meet-eq (hi i))) (PE.sym (meet-eq′ (lo (suc i)))))
        (PE.trans (row-sum i q)
          (PE.trans (PE.cong₂ _+_ (meet-eq (hi (suc i))) (meet-eq′ (lo i))) PE.refl)))

    -- Column marginal: if C₀ ≤ Dⱼ ≤ C_p for all j, then Σ_{i<p} mᵢⱼ = val Dⱼ₊₁ − val Dⱼ.
    col-marginal : ∀ p → (∀ j → Ch 0 ≤ Dh j) → (∀ j → Dh j ≤ Ch p) → ∀ j →
                   sumN p (λ i → m i j) + val (Dh j) ≡ val (Dh (suc j))
    col-marginal p lo hi j = +-cancelʳ-≡ (val (Ch 0)) _ _
      (PE.trans (PE.cong₂ (λ u v → sumN p (λ i → m i j) + u + v) (PE.sym (meet-eq′ (hi j))) (PE.sym (meet-eq (lo (suc j)))))
        (PE.trans (col-sum p j)
          (PE.trans (PE.cong₂ _+_ (meet-eq′ (hi (suc j))) (meet-eq (lo j))) PE.refl)))
