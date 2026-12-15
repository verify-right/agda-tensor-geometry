{-# OPTIONS --safe --without-K #-}
-- A divisibility matching is an injection of positions.
--
-- `as ⇝′ S` (Arithmetic.HallGeneral) matches each target aᵢ to a distinct source b with b ≤ aᵢ.
-- Here it becomes an assignment σ of positions: σ is injective on the positions of `as`, lands in the
-- positions of `S`, and the exponent at σ i is at most the exponent at i. The proof is by induction on the
-- matching: remove the matched pair, assign the rest, and reinsert the pair with `Arithmetic.Positions.up`
-- (the ℕ-position form of `punchIn`).
module Arithmetic.MatchingInjection where

open import Data.Nat.Base using (ℕ; zero; suc; _<_; _≤_; _+_; s≤s; z≤n)
import Data.Nat.Properties as NP
open import Data.List.Base using (List; []; _∷_; _++_; length)
import Data.List.Properties as LP
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Product.Base using (Σ; ∃; _×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; subst)
open import Arithmetic.HallGeneral using (_⇝′_; done′; use′; len-split)
open import Arithmetic.Positions

-- The exponent at a position.
nth : List ℕ → ℕ → Maybe ℕ
nth [] i = nothing
nth (x ∷ xs) zero = just x
nth (x ∷ xs) (suc i) = nth xs i

-- Reinserting an element at position |xs|.
nth-here : ∀ xs a ys → nth (xs ++ a ∷ ys) (length xs) ≡ just a
nth-here [] a ys = refl
nth-here (x ∷ xs) a ys = nth-here xs a ys

nth-up : ∀ xs a ys j → nth (xs ++ a ∷ ys) (up (length xs) j) ≡ nth (xs ++ ys) j
nth-up [] a ys j = refl
nth-up (x ∷ xs) a ys zero = refl
nth-up (x ∷ xs) a ys (suc j) = trans (cong (nth (x ∷ xs ++ a ∷ ys)) (up-suc (length xs) j)) (nth-up xs a ys j)

nth-away : ∀ xs a ys i → i ≢ length xs → nth (xs ++ a ∷ ys) i ≡ nth (xs ++ ys) (down (length xs) i)
nth-away xs a ys i ne = trans (cong (nth (xs ++ a ∷ ys)) (sym (up-down (length xs) i ne)))
                              (trans (nth-up xs a ys (down (length xs) i)) refl)

length-≤ : ∀ (xs ys : List ℕ) → length xs ≤ length (xs ++ ys)
length-≤ xs ys = NP.≤-trans (NP.m≤m+n (length xs) (length ys)) (NP.≤-reflexive (sym (LP.length-++ xs)))

record Assign (as S : List ℕ) : Set where
  field
    σ : ℕ → ℕ
    range : ∀ i → i < length as → σ i < length S
    inj : ∀ i j → i < length as → j < length as → σ i ≡ σ j → i ≡ j
    dec : ∀ i x → nth as i ≡ just x → ∃ λ y → nth S (σ i) ≡ just y × y ≤ x
open Assign public

-- Reinsert a matched pair (a, b) with b ≤ a.
step : ∀ {as₁ as₂ a b S₁ S₂} → b ≤ a → Assign (as₁ ++ as₂) (S₁ ++ S₂) → Assign (as₁ ++ a ∷ as₂) (S₁ ++ b ∷ S₂)
step {as₁} {as₂} {a} {b} {S₁} {S₂} le A = record { σ = σ″ ; range = rng ; inj = injective ; dec = decr }
  where
  open Assign A renaming (σ to σ′; range to rng′; inj to inj′; dec to dec′)
  KA = length as₁
  KB = length S₁
  σ″ : ℕ → ℕ
  σ″ i with i NP.≟ KA
  ... | yes _ = KB
  ... | no _ = up KB (σ′ (down KA i))

  σ-here : σ″ KA ≡ KB
  σ-here with KA NP.≟ KA
  ... | yes _ = refl
  ... | no ¬e = ⊥-elim (¬e refl)

  σ-away : ∀ i → i ≢ KA → σ″ i ≡ up KB (σ′ (down KA i))
  σ-away i ne with i NP.≟ KA
  ... | yes e = ⊥-elim (ne e)
  ... | no _ = refl

  split : ∀ i → i ≡ KA ⊎ i ≢ KA
  split i with i NP.≟ KA
  ... | yes e = inj₁ e
  ... | no ne = inj₂ ne

  lenA : length (as₁ ++ a ∷ as₂) ≡ suc (length (as₁ ++ as₂))
  lenA = len-split as₁ a as₂
  lenS : length (S₁ ++ b ∷ S₂) ≡ suc (length (S₁ ++ S₂))
  lenS = len-split S₁ b S₂

  rng : ∀ i → i < length (as₁ ++ a ∷ as₂) → σ″ i < length (S₁ ++ b ∷ S₂)
  rng i lt with split i
  ... | inj₁ refl = subst (λ z → z < length (S₁ ++ b ∷ S₂)) (sym σ-here) (subst′ (sym lenS) (s≤s (length-≤ S₁ S₂)))
    where subst′ : ∀ {x y z} → y ≡ z → x < y → x < z
          subst′ refl h = h
  ... | inj₂ ne = subst (λ z → z < length (S₁ ++ b ∷ S₂)) (sym (σ-away i ne)) (subst″ (sym lenS) (up-< KB _ _ (rng′ (down KA i) (down-< KA i _ (length-≤ as₁ as₂) (subst″ lenA lt) ne))))
    where subst″ : ∀ {x y z} → y ≡ z → x < y → x < z
          subst″ refl h = h

  injective : ∀ i j → i < length (as₁ ++ a ∷ as₂) → j < length (as₁ ++ a ∷ as₂) → σ″ i ≡ σ″ j → i ≡ j
  injective i j li lj e with split i | split j
  ... | inj₁ refl | inj₁ refl = refl
  ... | inj₁ refl | inj₂ nj = ⊥-elim (up≢ KB (σ′ (down KA j)) (trans (sym (σ-away j nj)) (trans (sym e) σ-here)))
  ... | inj₂ ni | inj₁ refl = ⊥-elim (up≢ KB (σ′ (down KA i)) (trans (sym (σ-away i ni)) (trans e σ-here)))
  ... | inj₂ ni | inj₂ nj = trans (sym (up-down KA i ni)) (trans (cong (up KA) dd) (up-down KA j nj))
    where
    eq-up : σ′ (down KA i) ≡ σ′ (down KA j)
    eq-up = up-inj KB _ _ (trans (sym (σ-away i ni)) (trans e (σ-away j nj)))
    dd : down KA i ≡ down KA j
    dd = inj′ _ _ (down-< KA i _ (length-≤ as₁ as₂) (subst″ lenA li) ni) (down-< KA j _ (length-≤ as₁ as₂) (subst″ lenA lj) nj) eq-up
      where subst″ : ∀ {x y z} → y ≡ z → x < y → x < z
            subst″ refl h = h

  decr : ∀ i x → nth (as₁ ++ a ∷ as₂) i ≡ just x → ∃ λ y → nth (S₁ ++ b ∷ S₂) (σ″ i) ≡ just y × y ≤ x
  decr i x h with split i
  ... | inj₁ refl = b , trans (cong (nth (S₁ ++ b ∷ S₂)) σ-here) (nth-here S₁ b S₂) , subst (b ≤_) (just-inj (trans (sym (nth-here as₁ a as₂)) h)) le
    where just-inj : ∀ {x y : ℕ} → just x ≡ just y → x ≡ y
          just-inj refl = refl
  ... | inj₂ ne with dec′ (down KA i) x (trans (sym (nth-away as₁ a as₂ i ne)) h)
  ...   | y , hy , yx = y , trans (cong (nth (S₁ ++ b ∷ S₂)) (σ-away i ne)) (trans (nth-up S₁ b S₂ (σ′ (down KA i))) hy) , yx

assign : ∀ {as S} → as ⇝′ S → Assign as S
assign done′ = record { σ = λ i → i ; range = λ i ()  ; inj = λ i j () ; dec = λ i x () }
assign (use′ le m) = step le (assign m)
