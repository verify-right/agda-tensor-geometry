{-# OPTIONS --safe --without-K #-}
-- Theorem 3.2 for 2×2×2 tensors over every field, with no size hypothesis (witness form, cut I = {1}).
--
-- Setting. T : 2 · 2 · 2 over a commutative ring with decidable equality in which nonzero elements are invertible.
-- Let M₀, M₁ be the slices of T along leg 3, N_b = Σ_y [y = b]·T(·,y,·) the contractions of leg 2 with a unit vector,
-- and R = rank [M₀ | M₁] the rank of the flattening that separates leg 1 from legs 2, 3.
-- Result (`extract`). There are q₁₂, q₁₃, m with
--   Restricts T (E₁₂ q₁₂),  Restricts T (E₁₃ q₁₃),  m ≤ q₁₃·q₁₂,  and T(x,y,k) = Σ_{s<m} U x s · W s y k
-- (`Factors T m`: the flattening T(x | y,k) factors through F^m, so R ≤ m).
-- Proof (by cases, no field size). Let q₁₃ = q₁₂ = 1 when T ≠ 0 (a nonzero entry, `Arithmetic.Cube222Witness.unit-wide`).
--   * det M₀ ≠ 0, det M₁ ≠ 0 or det (M₀ + M₁) ≠ 0 : T ≳ E₁₂(2) (`wide-slice`, `wide-sum`), m = 2 ≤ 1·2;
--   * det N₀ ≠ 0 or det N₁ ≠ 0 : T ≳ E₁₃(2) (`tall-contraction`), m = 2 ≤ 2·1;
--   * otherwise all columns T(·,y,k) ∈ F² are proportional to one nonzero column (`rank-one`), m = 1 ≤ 1·1.
--   The last step uses the identity det(M₀+M₁) = det M₀ + det M₁ + [det(c₀₀,c₁₁) + det(c₀₁,c₁₀)] for the columns c_{yk}.
-- Over F₂ the choice (1,1) of the contraction in `wide-sum` is the one that replaces the missing third scalar.
-- Hand proof: Proposition 7.1 of a reviewed report on general cut extraction (not in the literature as far as known).
open import Algebra.Bundles using (CommutativeRing)
open import Relation.Binary.Definitions using (Decidable)
open import Relation.Nullary.Negation using (¬_)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂)
module Tensor.Cube222Extraction {c ℓ} (R : CommutativeRing c ℓ)
  (_≟_ : Decidable (CommutativeRing._≈_ R))
  (inv : ∀ {x} → ¬ (CommutativeRing._≈_ R x (CommutativeRing.0# R)) →
         Σ (CommutativeRing.Carrier R) λ y → CommutativeRing._≈_ R (CommutativeRing._*_ R x y) (CommutativeRing.1# R)) where

open CommutativeRing R hiding (zero)
open import Level using (_⊔_)
open import Data.Nat.Base as ℕ using (ℕ; _≤_) renaming (_*_ to _×ₙ_)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Fin.Properties using (any?)
open import Data.List.Base using ([]; _∷_)

open import Data.Product.Base using (_×_; ∃)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (tt)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary.Decidable using (Dec; yes; no; ¬?; _×?_)
open import Relation.Binary.Reasoning.Setoid setoid
open import Tensor.Finite commutativeSemiring using (Tensor; _∷_; [])
open import Tensor.Restriction commutativeSemiring using (Restricts; restricts)
open import Matrix.Base semiring using (Matrix; I; sum; sum-cong-≋; sum-zero; delta-left)
open import Arithmetic.PairwiseWitness commutativeSemiring using (E₁₂; E₁₃; contract₂)
open import Arithmetic.Cube222Witness R inv
open import Ring.IntegerSolver R using (solve; _:=_; _:+_; _:*_; :-_; con)
open import Data.Integer.Base using (+_)

private
  0F 1F : Fin 2
  0F = zero
  1F = suc zero

Cube : Set c
Cube = Tensor (2 ∷ 2 ∷ 2 ∷ [])

------------------------------------------------------------------------
-- Factorization through F^m of the flattening T(x | y,k)

record Factors (T : Cube) (m : ℕ) : Set (c ⊔ ℓ) where
  field
    U : Fin 2 → Fin m → Carrier
    W : Fin m → Fin 2 → Fin 2 → Carrier
    eq : ∀ x y k → T (x , y , k , tt) ≈ sum {m} (λ s → U x s * W s y k)

-- Every 2×2×2 tensor factors through F².
factors-2 : (T : Cube) → Factors T 2
factors-2 T = record { U = I ; W = λ s y k → T (s , y , k , tt)
                     ; eq = λ x y k → sym (delta-left x (λ s → T (s , y , k , tt))) }

-- The zero tensor factors through any F^m.
factors-zero : ∀ {m} (T : Cube) → (∀ x y k → T (x , y , k , tt) ≈ 0#) → Factors T m
factors-zero {m} T z = record { U = λ _ _ → 0# ; W = λ _ _ _ → 0#
  ; eq = λ x y k → trans (z x y k) (sym (trans (sum-cong-≋ {m} (λ s → zeroˡ 0#)) (sum-zero m))) }

------------------------------------------------------------------------
-- Determinants of pairs of vectors in F²

Vec₂ : Set c
Vec₂ = Fin 2 → Carrier

vdet : Vec₂ → Vec₂ → Carrier
vdet p q = p 0F * q 1F - p 1F * q 0F

col : Cube → Fin 2 → Fin 2 → Vec₂
col T y k x = T (x , y , k , tt)

Zero₂ : Vec₂ → Set ℓ
Zero₂ q = q 0F ≈ 0# × q 1F ≈ 0#

private
  zero₂? : (q : Vec₂) → Dec (Zero₂ q)
  zero₂? q = (q 0F ≟ 0#) ×? (q 1F ≟ 0#)

  nonzero : (q : Vec₂) → ¬ Zero₂ q → ¬ (q 0F ≈ 0#) ⊎ ¬ (q 1F ≈ 0#)
  nonzero q n with q 0F ≟ 0#
  ... | no n0 = inj₁ n0
  ... | yes z0 = inj₂ (λ z1 → n (z0 , z1))

  vdet-cong : ∀ {p p′ q q′} → (∀ x → p x ≈ p′ x) → (∀ x → q x ≈ q′ x) → vdet p q ≈ vdet p′ q′
  vdet-cong hp hq = +-cong (*-cong (hp 0F) (hq 1F)) (-‿cong (*-cong (hp 1F) (hq 0F)))

  vdet-self : ∀ p → vdet p p ≈ 0#
  vdet-self p = solve 2 (λ x y → x :* y :+ :- (y :* x) := con (+ 0)) refl (p 0F) (p 1F)

  vdet-zeroʳ : ∀ p q → Zero₂ q → vdet p q ≈ 0#
  vdet-zeroʳ p q (z0 , z1) = trans (vdet-cong {p} {p} {q} {λ _ → 0#} (λ x → refl) (λ { zero → z0 ; (suc zero) → z1 }))
    (solve 2 (λ x y → x :* con (+ 0) :+ :- (y :* con (+ 0)) := con (+ 0)) refl (p 0F) (p 1F))

  vdet-zeroˡ : ∀ p q → Zero₂ p → vdet p q ≈ 0#
  vdet-zeroˡ p q (z0 , z1) = trans (vdet-cong {p} {λ _ → 0#} {q} {q} (λ { zero → z0 ; (suc zero) → z1 }) (λ x → refl))
    (solve 2 (λ x y → con (+ 0) :* x :+ :- (con (+ 0) :* y) := con (+ 0)) refl (q 1F) (q 0F))

  vdet-swap : ∀ p q → vdet q p ≈ 0# → vdet p q ≈ 0#
  vdet-swap p q h = trans (solve 4 (λ a b c d → a :* d :+ :- (b :* c) := :- (c :* b :+ :- (d :* a))) refl (p 0F) (p 1F) (q 0F) (q 1F))
    (trans (-‿cong h) (solve 0 (:- (con (+ 0)) := con (+ 0)) refl))

  sub-zero : ∀ {x y} → x - y ≈ 0# → x ≈ y
  sub-zero {x} {y} h = trans (solve 2 (λ a b → a := (a :+ :- b) :+ b) refl x y) (trans (+-cong h refl) (+-identityˡ y))

  -- A vector proportional to a nonzero p, when det(p,q) = 0.
  proportional : ∀ p → ¬ (p 0F ≈ 0#) ⊎ ¬ (p 1F ≈ 0#) → ∀ q → vdet p q ≈ 0# → Σ Carrier λ lam → ∀ x → q x ≈ p x * lam
  proportional p (inj₁ n0) q h = q 0F * s , λ { zero → e0 ; (suc zero) → e1 }
    where
      s = proj₁ (inv n0)
      hs = proj₂ (inv n0)
      e0 : q 0F ≈ p 0F * (q 0F * s)
      e0 = trans (sym (*-identityʳ (q 0F))) (trans (*-cong refl (sym hs)) (solve 3 (λ x y z → x :* (y :* z) := y :* (x :* z)) refl (q 0F) (p 0F) s))
      e1 : q 1F ≈ p 1F * (q 0F * s)
      e1 = trans (sym (*-identityʳ (q 1F))) (trans (*-cong refl (sym hs))
             (trans (solve 3 (λ x y z → x :* (y :* z) := z :* (y :* x)) refl (q 1F) (p 0F) s)
               (trans (*-cong refl (sub-zero h)) (solve 4 (λ a b z x → z :* (a :* b) := a :* (b :* z)) refl (p 1F) (q 0F) s (q 1F)))))
  proportional p (inj₂ n1) q h = q 1F * s , λ { zero → e0 ; (suc zero) → e1 }
    where
      s = proj₁ (inv n1)
      hs = proj₂ (inv n1)
      e1 : q 1F ≈ p 1F * (q 1F * s)
      e1 = trans (sym (*-identityʳ (q 1F))) (trans (*-cong refl (sym hs)) (solve 3 (λ x y z → x :* (y :* z) := y :* (x :* z)) refl (q 1F) (p 1F) s))
      e0 : q 0F ≈ p 0F * (q 1F * s)
      e0 = trans (sym (*-identityʳ (q 0F))) (trans (*-cong refl (sym hs))
             (trans (solve 3 (λ x y z → x :* (y :* z) := z :* (y :* x)) refl (q 0F) (p 1F) s)
               (trans (*-cong refl (sym (sub-zero h))) (solve 4 (λ a b z x → z :* (a :* b) := a :* (b :* z)) refl (p 0F) (q 1F) s (q 0F)))))

------------------------------------------------------------------------
-- Rank-one case: all five determinants vanish

private
  cross : ∀ (a b c d : Vec₂) →
          vdet (λ x → a x + c x) (λ x → b x + d x) ≈ (vdet a b + vdet c d) + (vdet a d + vdet c b)
  cross a b c d = solve 8 (λ a0 a1 b0 b1 c0 c1 d0 d1 →
      (a0 :+ c0) :* (b1 :+ d1) :+ :- ((a1 :+ c1) :* (b0 :+ d0))
        := ((a0 :* b1 :+ :- (a1 :* b0)) :+ (c0 :* d1 :+ :- (c1 :* d0))) :+ ((a0 :* d1 :+ :- (a1 :* d0)) :+ (c0 :* b1 :+ :- (c1 :* b0))))
    refl (a 0F) (a 1F) (b 0F) (b 1F) (c 0F) (c 1F) (d 0F) (d 1F)

  det-vdet : ∀ (N : Matrix 2 2) → det₂ N ≈ vdet (λ x → N x 0F) (λ x → N x 1F)
  det-vdet N = solve 4 (λ a b c d → a :* d :+ :- (b :* c) := a :* d :+ :- (c :* b)) refl (N 0F 0F) (N 0F 1F) (N 1F 0F) (N 1F 1F)

  -- A nonzero column p with det(p, q) = 0 for every column q: the flattening has rank one.
  pivot : (T : Cube) (p : Vec₂) → ¬ (p 0F ≈ 0#) ⊎ ¬ (p 1F ≈ 0#) →
          (∀ y k → vdet p (col T y k) ≈ 0#) → Factors T 1
  pivot T p nz h = record
    { U = λ x _ → p x
    ; W = λ _ y k → proj₁ (proportional p nz (col T y k) (h y k))
    ; eq = λ x y k → trans (proj₂ (proportional p nz (col T y k) (h y k)) x) (sym (+-identityʳ _)) }

rank-one : (T : Cube) →
  vdet (col T 0F 0F) (col T 1F 0F) ≈ 0# → vdet (col T 0F 1F) (col T 1F 1F) ≈ 0# →
  vdet (col T 0F 0F) (col T 0F 1F) ≈ 0# → vdet (col T 1F 0F) (col T 1F 1F) ≈ 0# →
  vdet (col T 0F 0F) (col T 1F 1F) + vdet (col T 0F 1F) (col T 1F 0F) ≈ 0# → Factors T 1
rank-one T hab hcd hac hbd hx = at-a (zero₂? a)
  where
    a b e f : Vec₂
    a = col T 0F 0F
    b = col T 1F 0F
    e = col T 0F 1F
    f = col T 1F 1F

    at-f : Zero₂ a → Zero₂ b → Zero₂ e → Dec (Zero₂ f) → Factors T 1
    at-f za zb zc (no nd) = pivot T f (nonzero f nd) h
      where
        h : ∀ y k → vdet f (col T y k) ≈ 0#
        h zero zero = vdet-zeroʳ f a za
        h (suc zero) zero = vdet-zeroʳ f b zb
        h zero (suc zero) = vdet-zeroʳ f e zc
        h (suc zero) (suc zero) = vdet-self f
    at-f za zb zc (yes zd) = factors-zero T ent
      where
        ent : ∀ x y k → T (x , y , k , tt) ≈ 0#
        ent zero zero zero = proj₁ za
        ent (suc zero) zero zero = proj₂ za
        ent zero (suc zero) zero = proj₁ zb
        ent (suc zero) (suc zero) zero = proj₂ zb
        ent zero zero (suc zero) = proj₁ zc
        ent (suc zero) zero (suc zero) = proj₂ zc
        ent zero (suc zero) (suc zero) = proj₁ zd
        ent (suc zero) (suc zero) (suc zero) = proj₂ zd

    at-e : Zero₂ a → Zero₂ b → Dec (Zero₂ e) → Factors T 1
    at-e za zb (no nc) = pivot T e (nonzero e nc) h
      where
        h : ∀ y k → vdet e (col T y k) ≈ 0#
        h zero zero = vdet-zeroʳ e a za
        h (suc zero) zero = vdet-zeroʳ e b zb
        h zero (suc zero) = vdet-self e
        h (suc zero) (suc zero) = hcd
    at-e za zb (yes zc) = at-f za zb zc (zero₂? f)

    at-b : Zero₂ a → Dec (Zero₂ b) → Factors T 1
    at-b za (no nb) = pivot T b (nonzero b nb) h
      where
        hcb : vdet e b ≈ 0#
        hcb = trans (sym (+-identityˡ (vdet e b))) (trans (+-cong (sym (vdet-zeroˡ a f za)) refl) hx)
        h : ∀ y k → vdet b (col T y k) ≈ 0#
        h zero zero = vdet-zeroʳ b a za
        h (suc zero) zero = vdet-self b
        h zero (suc zero) = vdet-swap b e hcb
        h (suc zero) (suc zero) = hbd
    at-b za (yes zb) = at-e za zb (zero₂? e)

    at-a : Dec (Zero₂ a) → Factors T 1
    at-a (no na) = pivot T a (nonzero a na) h
      where
        pb = proportional a (nonzero a na) b hab
        pc = proportional a (nonzero a na) e hac
        hcb : vdet e b ≈ 0#
        hcb = trans (vdet-cong (proj₂ pc) (proj₂ pb))
          (solve 4 (λ p0 p1 m l → (p0 :* m) :* (p1 :* l) :+ :- ((p1 :* m) :* (p0 :* l)) := con (+ 0)) refl
            (a 0F) (a 1F) (proj₁ pc) (proj₁ pb))
        had : vdet a f ≈ 0#
        had = trans (sym (+-identityʳ (vdet a f))) (trans (+-cong refl (sym hcb)) hx)
        h : ∀ y k → vdet a (col T y k) ≈ 0#
        h zero zero = vdet-self a
        h (suc zero) zero = hab
        h zero (suc zero) = hac
        h (suc zero) (suc zero) = had
    at-a (yes za) = at-b za (zero₂? b)

------------------------------------------------------------------------
-- The extraction

record Extraction (T : Cube) : Set (c ⊔ ℓ) where
  field
    q₁₂ q₁₃ m : ℕ
    wide : Restricts T (E₁₂ q₁₂)
    tall : Restricts T (E₁₃ q₁₃)
    bound : m ≤ q₁₃ ×ₙ q₁₂
    factors : Factors T m

private
  -- The five determinants as determinants of columns c_{yk} = T(·,y,k).
  slice-vdet : (T : Cube) (k : Fin 2) → det₂ (λ x y → T (x , y , k , tt)) ≈ 0# → vdet (col T 0F k) (col T 1F k) ≈ 0#
  slice-vdet T k h = trans (sym (det-vdet (λ x y → T (x , y , k , tt)))) h

  contraction-vdet : (T : Cube) (b : Fin 2) → det₂ (contract₂ T (I b)) ≈ 0# → vdet (col T b 0F) (col T b 1F) ≈ 0#
  contraction-vdet T b h = trans (vdet-cong (λ x → sym (delta-left b (λ y → T (x , y , 0F , tt))))
                                            (λ x → sym (delta-left b (λ y → T (x , y , 1F , tt)))))
                                 (trans (sym (det-vdet (contract₂ T (I b)))) h)

  sum-vdet : (T : Cube) → det₂ (contract₃ T (λ _ → 1#)) ≈ 0# →
             vdet (col T 0F 0F) (col T 1F 0F) ≈ 0# → vdet (col T 0F 1F) (col T 1F 1F) ≈ 0# →
             vdet (col T 0F 0F) (col T 1F 1F) + vdet (col T 0F 1F) (col T 1F 0F) ≈ 0#
  sum-vdet T hs hab hcd = trans (sym (solve 1 (λ x → (con (+ 0) :+ con (+ 0)) :+ x := x) refl X))
    (trans (+-cong (+-cong (sym hab) (sym hcd)) refl) (trans (sym (cross a b e f)) hsum))
    where
      a b e f : Vec₂
      a = col T 0F 0F
      b = col T 1F 0F
      e = col T 0F 1F
      f = col T 1F 1F
      X = vdet a f + vdet e b
      entry : ∀ y x → contract₃ T (λ _ → 1#) x y ≈ col T y 0F x + col T y 1F x
      entry y x = trans (sum₂ (λ k → 1# * T (x , y , k , tt))) (+-cong (*-identityˡ _) (*-identityˡ _))
      hsum : vdet (λ x → a x + e x) (λ x → b x + f x) ≈ 0#
      hsum = trans (sym (vdet-cong (λ x → entry 0F x) (λ x → entry 1F x)))
               (trans (sym (det-vdet (contract₃ T (λ _ → 1#)))) hs)

  zero-wide : ∀ {d₁ d₂ d₃} (T : Tensor (d₁ ∷ d₂ ∷ d₃ ∷ [])) → Restricts T (E₁₂ 0)
  zero-wide T = restricts ((λ ()) ∷ (λ ()) ∷ (λ _ _ → 0#) ∷ []) (λ { (() , _) })

  zero-tall : ∀ {d₁ d₂ d₃} (T : Tensor (d₁ ∷ d₂ ∷ d₃ ∷ [])) → Restricts T (E₁₃ 0)
  zero-tall T = restricts ((λ ()) ∷ (λ _ _ → 0#) ∷ (λ ()) ∷ []) (λ { (() , _) })

-- Theorem 3.2 for T : 2 · 2 · 2, cut {1} | {2,3}, with no size hypothesis.
extract : (T : Cube) → Extraction T
extract T = by-entry (any? (λ x → any? (λ y → any? (λ k → ¬? (T (x , y , k , tt) ≟ 0#)))))
  where
    by-entry : Dec (∃ λ x → ∃ λ y → ∃ λ k → ¬ (T (x , y , k , tt) ≈ 0#)) → Extraction T
    by-entry (no n) = record
      { q₁₂ = 0 ; q₁₃ = 0 ; m = 0 ; wide = zero-wide T ; tall = zero-tall T ; bound = ℕ.z≤n
      ; factors = factors-zero T (λ x y k → zero-entry x y k (T (x , y , k , tt) ≟ 0#)) }
      where
        zero-entry : ∀ x y k → Dec (T (x , y , k , tt) ≈ 0#) → T (x , y , k , tt) ≈ 0#
        zero-entry x y k (yes z) = z
        zero-entry x y k (no nz) = ⊥-elim (n (x , y , k , nz))
    by-entry (yes (a , b , k , nz)) = steps₀ (det₂ (λ x y → T (x , y , 0F , tt)) ≟ 0#)
      where
        s = proj₁ (inv nz)
        hs = proj₂ (inv nz)
        w₁ : Restricts T (E₁₂ 1)
        w₁ = unit-wide T a b k s hs
        t₁ : Restricts T (E₁₃ 1)
        t₁ = unit-tall T a b k s hs

        wide₂ : Restricts T (E₁₂ 2) → Extraction T
        wide₂ w = record { q₁₂ = 2 ; q₁₃ = 1 ; m = 2 ; wide = w ; tall = t₁ ; bound = ℕ.s≤s (ℕ.s≤s ℕ.z≤n) ; factors = factors-2 T }

        tall₂ : Restricts T (E₁₃ 2) → Extraction T
        tall₂ t = record { q₁₂ = 1 ; q₁₃ = 2 ; m = 2 ; wide = w₁ ; tall = t ; bound = ℕ.s≤s (ℕ.s≤s ℕ.z≤n) ; factors = factors-2 T }

        steps₅ : (hab : vdet (col T 0F 0F) (col T 1F 0F) ≈ 0#) (hcd : vdet (col T 0F 1F) (col T 1F 1F) ≈ 0#)
                 (hs′ : det₂ (contract₃ T (λ _ → 1#)) ≈ 0#) → Dec (det₂ (contract₂ T (I 0F)) ≈ 0#) → Extraction T
        steps₅ hab hcd hs′ (no n₀) = tall₂ (tall-contraction T 0F n₀)
        steps₅ hab hcd hs′ (yes z₀) = steps₆ hab hcd hs′ (contraction-vdet T 0F z₀) (det₂ (contract₂ T (I 1F)) ≟ 0#)
          where
            steps₆ : _ → _ → _ → vdet (col T 0F 0F) (col T 0F 1F) ≈ 0# → Dec (det₂ (contract₂ T (I 1F)) ≈ 0#) → Extraction T
            steps₆ hab hcd hs′ hac (no n₁) = tall₂ (tall-contraction T 1F n₁)
            steps₆ hab hcd hs′ hac (yes z₁) = record
              { q₁₂ = 1 ; q₁₃ = 1 ; m = 1 ; wide = w₁ ; tall = t₁ ; bound = ℕ.s≤s ℕ.z≤n
              ; factors = rank-one T hab hcd hac (contraction-vdet T 1F z₁) (sum-vdet T hs′ hab hcd) }

        steps₄ : vdet (col T 0F 0F) (col T 1F 0F) ≈ 0# → vdet (col T 0F 1F) (col T 1F 1F) ≈ 0# →
                 Dec (det₂ (contract₃ T (λ _ → 1#)) ≈ 0#) → Extraction T
        steps₄ hab hcd (no n) = wide₂ (wide-sum T n)
        steps₄ hab hcd (yes z) = steps₅ hab hcd z (det₂ (contract₂ T (I 0F)) ≟ 0#)

        steps₂ : vdet (col T 0F 0F) (col T 1F 0F) ≈ 0# → Dec (det₂ (λ x y → T (x , y , 1F , tt)) ≈ 0#) → Extraction T
        steps₂ hab (no n) = wide₂ (wide-slice T 1F n)
        steps₂ hab (yes z) = steps₄ hab (slice-vdet T 1F z) (det₂ (contract₃ T (λ _ → 1#)) ≟ 0#)

        steps₀ : Dec (det₂ (λ x y → T (x , y , 0F , tt)) ≈ 0#) → Extraction T
        steps₀ (no n) = wide₂ (wide-slice T 0F n)
        steps₀ (yes z) = steps₂ (slice-vdet T 0F z) (det₂ (λ x y → T (x , y , 1F , tt)) ≟ 0#)
