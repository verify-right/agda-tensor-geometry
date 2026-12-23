{-# OPTIONS --safe --without-K #-}
-- A strictly sorted list of Upper vectors is determined by its absolute
-- projections u ↦ Σ |⟨u,g⟩|.
--
-- For e Upper put u₀ = λ·rot e with ⟨rot e, g⟩ = cross e g, and u± = u₀ ± e.
-- For λ large enough that |⟨e,g⟩| ≤ |λ·cross e g| whenever cross e g ≠ 0,
--
--   A(u₊) + A(u₋) = 2 A(u₀) + 2 · parSum e L,
--   parSum e L = Σ { |⟨e,g⟩| : g ∈ L, cross e g = 0 }.
--
-- (Second difference of the piecewise linear function A at its kink along e.)
-- If L is strictly sorted (pairwise non-parallel) and e ∈ L then parSum e L = ⟨e,e⟩;
-- if parSum e N = ⟨e,e⟩ then e ∈ N.
--
-- Theorem `strict-unique`. If M, N are strictly sorted lists of Upper vectors with
-- Σ |⟨u,·⟩| equal for all u, then M ≡ N.
module Arithmetic.ParallelUnique where

open import Arithmetic.ChainSpread using (absSum; double-inj)
open import Arithmetic.ProjectionChain using (Vec; dot; cross; Upper)
open import Arithmetic.PolygonMerge using (cross-flip)
open import Arithmetic.UpperGeometry
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List; []; _∷_; _++_; map)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All; []; _∷_; lookup)
import Data.List.Relation.Unary.All as All
open import Data.List.Relation.Unary.All.Properties using (++⁻)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.AllPairs using (AllPairs; []; _∷_)
open import Data.Product.Base using (_,_; _×_; Σ; ∃; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _-_; _*_; -_; _≤_; _<_; ∣_∣; nonNegative)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary.Decidable using (yes; no)
open import Relation.Nullary.Negation.Core using (¬_; contradiction)

------------------------------------------------------------------------
-- Parallel sum

parSum : Vec → List Vec → ℚ
parSum e []       = 0ℚ
parSum e (g ∷ gs) with cross e g Q.≟ 0ℚ
... | yes _ = ∣ dot e g ∣ + parSum e gs
... | no  _ = parSum e gs

-- No entry of gs is parallel to e.
parSum-zero : ∀ {e gs} → All (λ g → ¬ (cross e g ≡ 0ℚ)) gs → parSum e gs ≡ 0ℚ
parSum-zero [] = refl
parSum-zero {e} {g ∷ gs} (n ∷ ns) with cross e g Q.≟ 0ℚ
... | yes c = ⊥-elim (n c)
... | no _  = parSum-zero ns

-- In a strictly sorted list of Upper vectors, a vector parallel to e ∈ list
-- is the only one.
parSum-only : ∀ {e g gs} → Upper e → All Upper gs → AllPairs Strict gs → g ∈ gs → cross e g ≡ 0ℚ →
  parSum e gs ≡ ∣ dot e g ∣
parSum-only {e} {g} ue (ug ∷ ugs) (hs ∷ tl) (here refl) c with cross e g Q.≟ 0ℚ
... | no n = ⊥-elim (n c)
... | yes _ = trans (cong (∣ dot e g ∣ +_) (parSum-zero (others hs ugs)))
                    (Q.+-identityʳ ∣ dot e g ∣)
  where
  others : ∀ {xs} → All (Strict g) xs → All Upper xs → All (λ x → ¬ (cross e x ≡ 0ℚ)) xs
  others [] [] = []
  others (s ∷ ss) (ux ∷ uxs) = (λ cx → Q.<-irrefl (sym (par-trans ue c cx)) s) ∷ others ss uxs
parSum-only {e} {g} {h ∷ gs} ue (uh ∷ ugs) (hs ∷ tl) (there m) c with cross e h Q.≟ 0ℚ
... | no _ = parSum-only ue ugs tl m c
... | yes ch = ⊥-elim (Q.<-irrefl (sym (par-trans ue ch c)) (lookup-strict hs m))
  where
  lookup-strict : ∀ {xs} → All (Strict h) xs → g ∈ xs → Strict h g
  lookup-strict (s ∷ ss) (here refl) = s
  lookup-strict (s ∷ ss) (there m′) = lookup-strict ss m′

parSum-pos : ∀ {e gs} → 0ℚ < parSum e gs → ∃ λ g → g ∈ gs × cross e g ≡ 0ℚ
parSum-pos {e} {[]} p = ⊥-elim (Q.<-irrefl refl p)
parSum-pos {e} {g ∷ gs} p with cross e g Q.≟ 0ℚ
... | yes c = g , here refl , c
... | no _  with parSum-pos p
...   | g′ , m , c = g′ , there m , c

------------------------------------------------------------------------
-- Second difference of the absolute projections

A : Vec → List Vec → ℚ
A u L = absSum (map (dot u) L)

private
  abs-nonpos : ∀ {p} → p ≤ 0ℚ → ∣ p ∣ ≡ - p
  abs-nonpos {p} h = trans (sym (Q.∣-p∣≡∣p∣ p)) (Q.0≤p⇒∣p∣≡p (Q.neg-antimono-≤ h))

  p≤abs : ∀ p → p ≤ ∣ p ∣
  p≤abs p with Q.≤-total 0ℚ p
  ... | inj₁ 0≤p = Q.≤-reflexive (sym (Q.0≤p⇒∣p∣≡p 0≤p))
  ... | inj₂ p≤0 = Q.≤-trans p≤0 (Q.0≤∣p∣ p)

  -- |a + b| + |a − b| = 2|a| when |b| ≤ |a|.
  abs-pm : ∀ {a b} → ∣ b ∣ ≤ ∣ a ∣ → ∣ a + b ∣ + ∣ a - b ∣ ≡ ∣ a ∣ + ∣ a ∣
  abs-pm {a} {b} h with Q.≤-total 0ℚ a
  ... | inj₁ 0≤a = trans (cong₂ _+_ (Q.0≤p⇒∣p∣≡p p₊) (Q.0≤p⇒∣p∣≡p p₋))
      (trans (lem a b) (cong₂ _+_ (sym a≡) (sym a≡)))
    where
    a≡ = Q.0≤p⇒∣p∣≡p 0≤a
    b≤a : b ≤ a
    b≤a = Q.≤-trans (p≤abs b) (subst (∣ b ∣ ≤_) a≡ h)
    -b≤a : - b ≤ a
    -b≤a = Q.≤-trans (Q.≤-trans (p≤abs (- b)) (Q.≤-reflexive (Q.∣-p∣≡∣p∣ b))) (subst (∣ b ∣ ≤_) a≡ h)
    p₊ : 0ℚ ≤ a + b
    p₊ = Q.≤-trans (Q.≤-reflexive (sym (Q.+-inverseˡ b))) (Q.+-monoˡ-≤ b -b≤a)
    p₋ : 0ℚ ≤ a - b
    p₋ = Q.≤-trans (Q.≤-reflexive (sym (Q.+-inverseʳ b))) (Q.+-monoˡ-≤ (- b) b≤a)
    lem : ∀ a b → (a + b) + (a - b) ≡ a + a
    lem = solve-∀
  ... | inj₂ a≤0 = trans (cong₂ _+_ (abs-nonpos p₊) (abs-nonpos p₋))
      (trans (lem a b) (cong₂ _+_ (sym (abs-nonpos a≤0)) (sym (abs-nonpos a≤0))))
    where
    -a≡ : ∣ a ∣ ≡ - a
    -a≡ = abs-nonpos a≤0
    b≤-a : b ≤ - a
    b≤-a = Q.≤-trans (p≤abs b) (subst (∣ b ∣ ≤_) -a≡ h)
    -b≤-a : - b ≤ - a
    -b≤-a = Q.≤-trans (Q.≤-trans (p≤abs (- b)) (Q.≤-reflexive (Q.∣-p∣≡∣p∣ b))) (subst (∣ b ∣ ≤_) -a≡ h)
    p₊ : a + b ≤ 0ℚ
    p₊ = Q.≤-trans (Q.+-monoʳ-≤ a b≤-a) (Q.≤-reflexive (Q.+-inverseʳ a))
    p₋ : a - b ≤ 0ℚ
    p₋ = Q.≤-trans (Q.+-monoʳ-≤ a -b≤-a) (Q.≤-reflexive (Q.+-inverseʳ a))
    lem : ∀ a b → - (a + b) + - (a - b) ≡ - a + - a
    lem = solve-∀

U₀ U₊ U₋ : ℚ → Vec → Vec
U₀ l (e₁ , e₂) = l * (- e₂) , l * e₁
U₊ l (e₁ , e₂) = l * (- e₂) + e₁ , l * e₁ + e₂
U₋ l (e₁ , e₂) = l * (- e₂) - e₁ , l * e₁ - e₂

Good : ℚ → Vec → Vec → Set
Good l e g = (cross e g ≡ 0ℚ) ⊎ (∣ dot e g ∣ ≤ ∣ l * cross e g ∣)

dot-U₀ : ∀ l e g → dot (U₀ l e) g ≡ l * cross e g
dot-U₀ l (e₁ , e₂) (g₁ , g₂) = lem l e₁ e₂ g₁ g₂
  where
  lem : ∀ l e₁ e₂ g₁ g₂ → l * (- e₂) * g₁ + l * e₁ * g₂ ≡ l * (e₁ * g₂ - e₂ * g₁)
  lem = solve-∀

dot-U₊ : ∀ l e g → dot (U₊ l e) g ≡ l * cross e g + dot e g
dot-U₊ l (e₁ , e₂) (g₁ , g₂) = lem l e₁ e₂ g₁ g₂
  where
  lem : ∀ l e₁ e₂ g₁ g₂ → (l * (- e₂) + e₁) * g₁ + (l * e₁ + e₂) * g₂ ≡ l * (e₁ * g₂ - e₂ * g₁) + (e₁ * g₁ + e₂ * g₂)
  lem = solve-∀

dot-U₋ : ∀ l e g → dot (U₋ l e) g ≡ l * cross e g - dot e g
dot-U₋ l (e₁ , e₂) (g₁ , g₂) = lem l e₁ e₂ g₁ g₂
  where
  lem : ∀ l e₁ e₂ g₁ g₂ → (l * (- e₂) - e₁) * g₁ + (l * e₁ - e₂) * g₂ ≡ l * (e₁ * g₂ - e₂ * g₁) - (e₁ * g₁ + e₂ * g₂)
  lem = solve-∀

private
  sh : ∀ x X y Y → (x + X) + (y + Y) ≡ (x + y) + (X + Y)
  sh = solve-∀
  fin : ∀ s K P k m → s ≡ (k + k) + (m + m) →
    s + ((K + K) + (P + P)) ≡ ((k + K) + (k + K)) + ((m + P) + (m + P))
  fin s K P k m h = trans (cong (_+ ((K + K) + (P + P))) h) (lem k m K P)
    where
    lem : ∀ k m K P → ((k + k) + (m + m)) + ((K + K) + (P + P)) ≡ ((k + K) + (k + K)) + ((m + P) + (m + P))
    lem = solve-∀

  fin′ : ∀ s K P k → s ≡ k + k →
    s + ((K + K) + (P + P)) ≡ ((k + K) + (k + K)) + (P + P)
  fin′ s K P k h = trans (cong (_+ ((K + K) + (P + P))) h) (lem k K P)
    where
    lem : ∀ k K P → (k + k) + ((K + K) + (P + P)) ≡ ((k + K) + (k + K)) + (P + P)
    lem = solve-∀
  lem0 : ∀ x → x + x ≡ (0ℚ + 0ℚ) + (x + x)
  lem0 = solve-∀
  neg0 : ∀ d → 0ℚ - d ≡ - d
  neg0 = solve-∀

second-diff : ∀ l e L → All (Good l e) L →
  A (U₊ l e) L + A (U₋ l e) L ≡ (A (U₀ l e) L + A (U₀ l e) L) + (parSum e L + parSum e L)
second-diff l e [] [] = refl
second-diff l e (g ∷ L) (gd ∷ gds) with cross e g Q.≟ 0ℚ
... | yes c = trans (sh x₊ (A (U₊ l e) L) x₋ (A (U₋ l e) L))
    (trans (cong ((x₊ + x₋) +_) ih) (fin (x₊ + x₋ ) (A (U₀ l e) L) (parSum e L) (∣ dot (U₀ l e) g ∣) (∣ dot e g ∣) head))
  where
  ih = second-diff l e L gds
  x₊ x₋ : ℚ
  x₊ = ∣ dot (U₊ l e) g ∣
  x₋ = ∣ dot (U₋ l e) g ∣
  lc0 : l * cross e g ≡ 0ℚ
  lc0 = trans (cong (l *_) c) (Q.*-zeroʳ l)
  k0 : ∣ dot (U₀ l e) g ∣ ≡ 0ℚ
  k0 = trans (cong ∣_∣ (trans (dot-U₀ l e g) lc0)) refl
  eP : ∣ dot (U₊ l e) g ∣ ≡ ∣ dot e g ∣
  eP = cong ∣_∣ (trans (dot-U₊ l e g) (trans (cong (_+ dot e g) lc0) (Q.+-identityˡ _)))
  eM : ∣ dot (U₋ l e) g ∣ ≡ ∣ dot e g ∣
  eM = trans (cong ∣_∣ (trans (dot-U₋ l e g) (trans (cong (_- dot e g) lc0) (neg0 _)))) (Q.∣-p∣≡∣p∣ _)
  head : ∣ dot (U₊ l e) g ∣ + ∣ dot (U₋ l e) g ∣ ≡ (∣ dot (U₀ l e) g ∣ + ∣ dot (U₀ l e) g ∣) + (∣ dot e g ∣ + ∣ dot e g ∣)
  head = trans (cong₂ _+_ eP eM) (trans (lem0 ∣ dot e g ∣) (cong (λ z → (z + z) + (∣ dot e g ∣ + ∣ dot e g ∣)) (sym k0)))
... | no n with gd
...   | inj₁ c = ⊥-elim (n c)
...   | inj₂ le = trans (sh x₊ (A (U₊ l e) L) x₋ (A (U₋ l e) L))
    (trans (cong ((x₊ + x₋) +_) ih) (fin′ (x₊ + x₋) (A (U₀ l e) L) (parSum e L) (∣ dot (U₀ l e) g ∣) head))
  where
  ih = second-diff l e L gds
  x₊ x₋ : ℚ
  x₊ = ∣ dot (U₊ l e) g ∣
  x₋ = ∣ dot (U₋ l e) g ∣
  head : ∣ dot (U₊ l e) g ∣ + ∣ dot (U₋ l e) g ∣ ≡ ∣ dot (U₀ l e) g ∣ + ∣ dot (U₀ l e) g ∣
  head = trans (cong₂ _+_ (cong ∣_∣ (dot-U₊ l e g)) (cong ∣_∣ (dot-U₋ l e g)))
           (trans (abs-pm {l * cross e g} {dot e g} le) (cong₂ _+_ (cong ∣_∣ (sym (dot-U₀ l e g))) (cong ∣_∣ (sym (dot-U₀ l e g)))))

------------------------------------------------------------------------
-- Large enough scale

private
  good-mono : ∀ {l l′ e g} → 0ℚ ≤ l → l ≤ l′ → Good l e g → Good l′ e g
  good-mono {l} {l′} {e} {g} 0≤l l≤l′ (inj₁ c) = inj₁ c
  good-mono {l} {l′} {e} {g} 0≤l l≤l′ (inj₂ h) = inj₂
    (Q.≤-trans h (Q.≤-trans (Q.≤-reflexive (trans (Q.∣p*q∣≡∣p∣*∣q∣ l c) (cong (_* ∣ c ∣) (Q.0≤p⇒∣p∣≡p 0≤l))))
       (Q.≤-trans (Q.*-monoʳ-≤-nonNeg ∣ c ∣ {{nonNegative (Q.0≤∣p∣ c)}} l≤l′)
          (Q.≤-reflexive (sym (trans (Q.∣p*q∣≡∣p∣*∣q∣ l′ c) (cong (_* ∣ c ∣) (Q.0≤p⇒∣p∣≡p (Q.≤-trans 0≤l l≤l′)))))))))
    where c = cross e g

  good-single : ∀ e g → Σ ℚ λ r → 0ℚ ≤ r × Good r e g
  good-single e g with cross e g Q.≟ 0ℚ
  ... | yes c = 0ℚ , Q.≤-refl , inj₁ c
  ... | no n = ∣ s ∣ , Q.0≤∣p∣ s , inj₂ bound
    where
    c = cross e g
    0<∣c∣ : 0ℚ < ∣ c ∣
    0<∣c∣ = strict-abs
      where
      strict-abs : 0ℚ < ∣ c ∣
      strict-abs with Q.<-cmp 0ℚ ∣ c ∣
      ... | tri< lt _ _ = lt
      ... | tri≈ _ eq _ = ⊥-elim (n (Q.∣p∣≡0⇒p≡0 c (sym eq)))
      ... | tri> _ _ gt = ⊥-elim (Q.≤⇒≯ (Q.0≤∣p∣ c) gt)
    qs = quot 0<∣c∣ ∣ dot e g ∣
    s = proj₁ qs
    bound : ∣ dot e g ∣ ≤ ∣ ∣ s ∣ * c ∣
    bound = Q.≤-trans (Q.≤-reflexive (sym (proj₂ qs)))
      (Q.≤-trans (Q.*-monoʳ-≤-nonNeg ∣ c ∣ {{nonNegative (Q.0≤∣p∣ c)}} (p≤abs s))
        (Q.≤-reflexive (sym (trans (Q.∣p*q∣≡∣p∣*∣q∣ ∣ s ∣ c) (cong (_* ∣ c ∣) (Q.∣∣p∣∣≡∣p∣ s))))))

good-exists : ∀ e L → Σ ℚ λ l → 0ℚ ≤ l × All (Good l e) L
good-exists e [] = 0ℚ , Q.≤-refl , []
good-exists e (g ∷ L) with good-single e g | good-exists e L
... | r , 0≤r , gr | l , 0≤l , gl = r + l , nn+ , good-mono {r} {r + l} {e} {g} 0≤r r≤ gr ∷ All.map (λ {x} → good-mono {l} {r + l} {e} {x} 0≤l l≤) gl
  where
  nn+ : 0ℚ ≤ r + l
  nn+ = subst (_≤ r + l) (Q.+-identityˡ 0ℚ) (Q.+-mono-≤ 0≤r 0≤l)
  r≤ : r ≤ r + l
  r≤ = subst (r ≤_) (Q.+-comm l r) (subst (_≤ l + r) (Q.+-identityˡ r) (Q.+-monoˡ-≤ r 0≤l))
  l≤ : l ≤ r + l
  l≤ = subst (_≤ r + l) (Q.+-identityˡ l) (Q.+-monoˡ-≤ l 0≤r)

------------------------------------------------------------------------
-- Uniqueness

private
  strict-asym : ∀ {x y} → Strict x y → Strict y x → ⊥
  strict-asym {x} {y} a b = Q.<-asym (subst (0ℚ <_) (cross-flip x y) b) (Q.neg-antimono-< a)

cancelˡ : ∀ {x y z} → x + y ≡ x + z → y ≡ z
cancelˡ {x} {y} {z} h = trans (lem x y) (trans (cong ((- x) +_) h) (sym (lem x z)))
  where
  lem : ∀ x y → y ≡ (- x) + (x + y)
  lem = solve-∀

lk : ∀ {a xs y} → All (Strict a) xs → y ∈ xs → Strict a y
lk hs m = lookup hs m

strict-eq : ∀ {M N : List Vec} → AllPairs Strict M → AllPairs Strict N →
  (∀ {e} → e ∈ M → e ∈ N) → (∀ {e} → e ∈ N → e ∈ M) → M ≡ N
strict-eq {[]} {[]} _ _ _ _ = refl
strict-eq {[]} {h ∷ N} _ _ _ nm with nm (here refl)
... | ()
strict-eq {h ∷ M} {[]} _ _ mn _ with mn (here refl)
... | ()
strict-eq {h ∷ M} {h′ ∷ N} (hs ∷ tm) (hs′ ∷ tn) mn nm with mn (here refl) | nm (here refl)
... | here refl | _ = cong (h ∷_) (strict-eq tm tn
      (λ {x} m → tailN x m (mn (there m)))
      (λ {x} m → tailM x m (nm (there m))))
  where
  tailN : ∀ x → x ∈ M → x ∈ (h ∷ N) → x ∈ N
  tailN x m (here refl) = ⊥-elim (Q.<-irrefl (sym (cross-self x)) (lk {h} {M} {x} hs m))
  tailN x m (there m′) = m′
  tailM : ∀ x → x ∈ N → x ∈ (h ∷ M) → x ∈ M
  tailM x m (here refl) = ⊥-elim (Q.<-irrefl (sym (cross-self x)) (lk {h′} {N} {x} hs′ m))
  tailM x m (there m′) = m′
... | there m | here refl = ⊥-elim (Q.<-irrefl (sym (cross-self h′)) (lk {h′} {N} {h′} hs′ m))
... | there m | there m′ = ⊥-elim (strict-asym {h} {h′} (lk {h} {M} {h′} hs m′) (lk {h′} {N} {h} hs′ m))

-- Every vector of M is in N.
member-from-A : ∀ {M N e} → All Upper M → All Upper N → AllPairs Strict M → AllPairs Strict N →
  (∀ u → A u M ≡ A u N) → Upper e → e ∈ M → e ∈ N
member-from-A {M} {N} {e} uM uN sM sN h ue m with good-exists e (M ++ N)
... | l , 0≤l , gd with ++⁻ M gd
... | gdM , gdN = g∈N
  where
  sdM = second-diff l e M gdM
  sdN = second-diff l e N gdN
  two : (A (U₀ l e) M + A (U₀ l e) M) + (parSum e M + parSum e M) ≡ (A (U₀ l e) M + A (U₀ l e) M) + (parSum e N + parSum e N)
  two = trans (sym sdM) (trans (cong₂ _+_ (h (U₊ l e)) (h (U₋ l e)))
          (trans sdN (cong (λ t → (t + t) + (parSum e N + parSum e N)) (sym (h (U₀ l e))))))
  PM≡PN : parSum e M ≡ parSum e N
  PM≡PN = double-inj (cancelˡ {A (U₀ l e) M + A (U₀ l e) M} {parSum e M + parSum e M} {parSum e N + parSum e N} two)
  PM : parSum e M ≡ dot e e
  PM = trans (parSum-only ue uM sM m (cross-self e)) (Q.0≤p⇒∣p∣≡p (Q.<⇒≤ (norm-pos ue)))
  PN>0 : 0ℚ < parSum e N
  PN>0 = subst (0ℚ <_) (trans (sym PM) PM≡PN) (norm-pos ue)
  g∈N : e ∈ N
  g∈N with parSum-pos PN>0
  ... | g , mg , cg = subst (_∈ N) ge mg
    where
    ug = lookup uN mg
    dpos = par-dot-pos ue ug cg
    PNg : parSum e N ≡ dot e g
    PNg = trans (parSum-only ue uN sN mg cg) (Q.0≤p⇒∣p∣≡p (Q.<⇒≤ dpos))
    ge : g ≡ e
    ge = par-eq ue cg (trans (sym PNg) (trans (sym PM≡PN) PM))

strict-unique : ∀ {M N} → All Upper M → All Upper N → AllPairs Strict M → AllPairs Strict N →
  (∀ u → A u M ≡ A u N) → M ≡ N
strict-unique {M} {N} uM uN sM sN h = strict-eq sM sN
  (λ {e} m → member-from-A uM uN sM sN h (lookup uM m) m)
  (λ {e} m → member-from-A uN uM sN sM (λ u → sym (h u)) (lookup uN m) m)
