{-# OPTIONS --safe --without-K #-}
-- Finite matroids on `Fin n` given by a decidable independence predicate on masks.
--
-- A matroid is a hereditary family of independent sets containing ∅ and satisfying
-- the augmentation axiom: a larger independent set contributes a point that extends a
-- smaller one.  Independence is invariant under pointwise equality of masks.
--
-- Derived here:
--   `exchange`    (Schrijver, Combinatorial Optimization, Thm 39.12 setting):
--                 if A+z is independent, A ⊆ I, I independent and I+z dependent,
--                 then some y ∈ I∖A has I−y+z independent;
--   `step`        one swap of the unique-perfect-matching argument (Cor. 39.12a);
--   `IsRank`      a relational rank certificate, `rank A = k`.
module Combinatorics.Matroid where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _≤_; _<_; z≤n; s≤s)
open import Data.Nat.Properties using (≤-refl; ≤-trans; +-suc; +-comm; m<m+n; ≤-<-connex; suc-injective; ≤-reflexive)
open import Data.Fin.Base using (Fin)
open import Data.Bool.Base using (Bool; true; false)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Product.Base using (_×_; _,_; Σ; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Nullary using (yes; no; ¬_; Dec)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Combinatorics.FinSet

record Matroid (n : ℕ) : Set₁ where
  field
    Ind : Mask n → Set
    Ind? : ∀ A → Dec (Ind A)
    ext : ∀ {A B} → A ≈ B → Ind A → Ind B
    hered : ∀ {A B} → A ⊆ B → Ind B → Ind A
    empty : Ind (λ _ → false)
    augment : ∀ {A B} → Ind A → Ind B → cnt A < cnt B
            → Σ (Fin n) λ x → B x ≡ true × A x ≡ false × Ind (add A x)

-- Rank certificate: `k` is attained inside `A` and bounds every independent subset of `A`.
IsRank : ∀ {n} → Matroid n → Mask n → ℕ → Set
IsRank M A k =
  (Σ (Mask _) λ J → J ⊆ A × Matroid.Ind M J × cnt J ≡ k)
  × (∀ J → J ⊆ A → Matroid.Ind M J → cnt J ≤ k)

module Exchange {n : ℕ} (M : Matroid n) where
  open Matroid M

  diff : ∀ {a b} → a < b → Σ ℕ λ g → a + suc g ≡ b
  diff {a} {suc b} (s≤s a≤b) = go a b a≤b
    where
    go : ∀ a b → a ≤ b → Σ ℕ λ g → a + suc g ≡ suc b
    go zero b z≤n = b , refl
    go (suc a) (suc b) (s≤s h) with go a b h
    ... | g , e = g , cong suc e
    go (suc a) zero ()

  ⊆-false : ∀ {A I : Mask n} {z} → A ⊆ I → I z ≡ false → A z ≡ false
  ⊆-false {A = A} {z = z} h e = go (A z) refl
    where
    go : ∀ b → A z ≡ b → A z ≡ false
    go true p = ⊥-elim (false≢true (trans (sym e) (h z p)))
    go false p = p

  exchange-aux : ∀ g {I A : Mask n} {z} → Ind I → I z ≡ false → ¬ Ind (add I z) → A ⊆ I
    → Ind (add A z) → cnt A + suc g ≡ cnt I
    → Σ (Fin n) λ y → I y ≡ true × A y ≡ false × Ind (swap I y z)
  exchange-aux zero {I} {A} {z} hI iz nd AI hAz c with witness AI (subst (cnt A <_) c (m<m+n (cnt A) (s≤s z≤n)))
  ... | y , iy , ay = y , iy , ay , ext (≈-sym eq) hAz
    where
    cr : cnt (rem I y) ≡ cnt A
    cr = suc-injective (trans (sym (cnt-rem I y iy)) (trans (sym c) (trans (+-comm (cnt A) 1) refl)))
    A⊆r : A ⊆ rem I y
    A⊆r x p with eq? x y
    ... | inj₁ refl = ⊥-elim (false≢true (trans (sym ay) p))
    ... | inj₂ ne = trans (rem-other I y ne) (AI x p)
    r⊆A : rem I y ⊆ A
    r⊆A = cnt-eq⊆ A⊆r (≤-reflexive cr)
    eq : swap I y z ≈ add A z
    eq x = bool-ext f g'
      where
      f : swap I y z x ≡ true → add A z x ≡ true
      f p with swap-in I y z x p
      ... | inj₁ e = add-in⁻ A z (inj₁ e)
      ... | inj₂ (ne , q) = add-in⁻ A z (inj₂ (r⊆A x (rem-in⁻ I y ne q)))
      g' : add A z x ≡ true → swap I y z x ≡ true
      g' p with add-in A z x p
      ... | inj₁ e = swap-in⁻ I y z (inj₁ e)
      ... | inj₂ q with eq? x y
      ...   | inj₁ refl = ⊥-elim (false≢true (trans (sym ay) q))
      ...   | inj₂ ne = swap-in⁻ I y z (inj₂ (ne , AI x q))
  exchange-aux (suc g) {I} {A} {z} hI iz nd AI hAz c with
      augment hAz hI (subst (_< cnt I) (sym (cnt-add A z (⊆-false AI iz))) lt)
    where
    lt : suc (cnt A) < cnt I
    lt = subst (suc (cnt A) <_) c (subst (suc (cnt A) <_) (sym (+-suc (cnt A) (suc g))) (s≤s (m<m+n (cnt A) (s≤s z≤n))))
  ... | w , iw , nw , indw = rec
    where
    aw : A w ≡ false
    aw = go (A w) refl
      where go : ∀ b → A w ≡ b → A w ≡ false
            go true p = ⊥-elim (false≢true (trans (sym nw) (add-in⁻ A z (inj₂ p))))
            go false p = p
    A' : Mask n
    A' = add A w
    A'I : A' ⊆ I
    A'I x p with add-in A w x p
    ... | inj₁ refl = iw
    ... | inj₂ q = AI x q
    hA' : Ind (add A' z)
    hA' = ext (add-comm A z w) indw
    c' : cnt A' + suc g ≡ cnt I
    c' = trans (cong (_+ suc g) (cnt-add A w aw)) (trans (sym (+-suc (cnt A) (suc g))) c)
    rec : Σ (Fin n) λ y → I y ≡ true × A y ≡ false × Ind (swap I y z)
    rec with exchange-aux g hI iz nd A'I hA' c'
    ... | y , iy , a'y , ind' = y , iy , go (A y) refl a'y , ind'
      where go : ∀ b → A y ≡ b → A' y ≡ false → A y ≡ false
            go true p q = ⊥-elim (false≢true (trans (sym q) (add-⊆ A w y p)))
            go false p q = p

  -- Exchange lemma.
  exchange : ∀ {I A : Mask n} {z} → Ind I → I z ≡ false → ¬ Ind (add I z) → A ⊆ I → Ind (add A z)
    → Σ (Fin n) λ y → I y ≡ true × A y ≡ false × Ind (swap I y z)
  exchange {I} {A} {z} hI iz nd AI hAz with ≤-<-connex (cnt I) (cnt A)
  ... | inj₁ le = ⊥-elim (nd (ext e hAz))
    where
    I⊆A : I ⊆ A
    I⊆A = cnt-eq⊆ AI le
    e : add A z ≈ add I z
    e x = bool-ext f g
      where
      f : add A z x ≡ true → add I z x ≡ true
      f p with add-in A z x p
      ... | inj₁ q = add-in⁻ I z (inj₁ q)
      ... | inj₂ q = add-in⁻ I z (inj₂ (AI x q))
      g : add I z x ≡ true → add A z x ≡ true
      g p with add-in I z x p
      ... | inj₁ q = add-in⁻ A z (inj₁ q)
      ... | inj₂ q = add-in⁻ A z (inj₂ (I⊆A x q))
  ... | inj₂ lt with diff lt
  ...   | g , c = exchange-aux g hI iz nd AI hAz c

  -- One step of the matching argument: swapping y for z in J stays independent.
  step : ∀ {I J V : Mask n} {y z} → Ind I → Ind J → V ⊆ I → V ⊆ J → V y ≡ true
    → I z ≡ false → J z ≡ false → ¬ Ind (add I z) → Ind (swap I y z)
    → (∀ y' → I y' ≡ true → V y' ≡ false → ¬ Ind (swap I y' z))
    → Ind (swap J y z)
  step {I} {J} {V} {y} {z} hI hJ VI VJ vy iz jz nd a b with Ind? (add J z)
  ... | yes q = hered sub q
    where
    sub : swap J y z ⊆ add J z
    sub x p with swap-in J y z x p
    ... | inj₁ e = add-in⁻ J z (inj₁ e)
    ... | inj₂ (_ , r) = add-in⁻ J z (inj₂ r)
  ... | no n1 with exchange hJ jz n1 A'J hA'
    where
    A' : Mask n
    A' = rem V y
    A'J : A' ⊆ J
    A'J x p = VJ x (rem-⊆ V y x p)
    hA' : Ind (add A' z)
    hA' = hered sub a
      where
      sub : add A' z ⊆ swap I y z
      sub x p with add-in A' z x p
      ... | inj₁ e = swap-in⁻ I y z (inj₁ e)
      ... | inj₂ q with rem-in V y x q
      ...   | ne , r = swap-in⁻ I y z (inj₂ (ne , VI x r))
  ...   | w , jw , a'w , indw with eq? w y
  ...     | inj₁ refl = indw
  ...     | inj₂ ne = ⊥-elim (use (exchange hI iz nd VI hVz))
    where
    vw : V w ≡ false
    vw = trans (sym (rem-other V y ne)) a'w
    hVz : Ind (add V z)
    hVz = hered sub indw
      where
      sub : add V z ⊆ swap J w z
      sub x p with add-in V z x p
      ... | inj₁ e = swap-in⁻ J w z (inj₁ e)
      ... | inj₂ q = swap-in⁻ J w z (inj₂ (ne' , VJ x q))
        where ne' : ¬ (x ≡ w)
              ne' refl = false≢true (trans (sym vw) q)
    use : (Σ (Fin n) λ y' → I y' ≡ true × V y' ≡ false × Ind (swap I y' z)) → ⊥
    use (y' , iy' , vy' , ind') = b y' iy' vy' ind'
