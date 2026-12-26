{-# OPTIONS --safe --without-K #-}

-- Dedekind–Artin independence of characters, in positive (apartness) form.
--
-- Let K be a field (every x ≉ 0 is invertible) with decidable equality and let
-- χ₀, …, χ_{n-1} : K → K be multiplicative maps that are pairwise apart:
-- for i < j < n some x has χ i x ≉ χ j x.  If some coefficient c j ≉ 0
-- (j < n), then some y has Σ_{i<n} c i * χ i y ≉ 0.
--
-- Proof (Artin's induction on n, no minimal counterexample needed).  Let
-- S_n y = Σ_{i<n} c_i χ_i y.  If every c_i with i < n vanishes, then S_{n+1} 1 = c_n.
-- Otherwise pick i < n with c_i ≉ 0 and x with χ_i x ≉ χ_n x.  For
-- d_i = c_i (χ_i x - χ_n x) one has the identity
--     S_{n+1} (x y) = χ_n x * S_{n+1} y + Σ_{i<n} d_i χ_i y,
-- the induction hypothesis makes the last sum nonzero at some y, and
-- decidability picks a point where S_{n+1} is nonzero: x y or y.
--
-- Sources: E. Artin, Galois Theory (Notre Dame, 1944), Thm. 12;
-- S. Lang, Algebra, GTM 211, Ch. VI, Thm. 4.1.
-- Mathlib: linearIndependent_monoidHom (classical counterpart).

open import Algebra using (CommutativeRing)
open import Data.Empty using (⊥-elim)
open import Data.Nat using (ℕ; zero; suc; _<_)
open import Data.Nat.Properties using (m<1+n⇒m<n∨m≡n; m<n⇒m<1+n; n<1+n)
open import Data.Product using (Σ; _×_; _,_)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary using (Decidable)
open import Relation.Binary.PropositionalEquality as ≡ using (_≡_)
open import Relation.Nullary using (¬_; yes; no)

module Algebra.Galois.CharacterIndependence {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R
open import Relation.Binary.Reasoning.Setoid setoid

sub-add : ∀ p q → q + (p - q) ≈ p
sub-add p q = begin
  q + (p + - q)  ≈⟨ +-congˡ (+-comm p (- q)) ⟩
  q + (- q + p)  ≈⟨ sym (+-assoc q (- q) p) ⟩
  (q + - q) + p  ≈⟨ +-congʳ (-‿inverseʳ q) ⟩
  0# + p         ≈⟨ +-identityˡ p ⟩
  p              ∎

-- (x + D) + (T + U) ≈ (x + T) + (D + U)
+-interchange : ∀ x D T U → (x + D) + (T + U) ≈ (x + T) + (D + U)
+-interchange x D T U = begin
  (x + D) + (T + U) ≈⟨ +-assoc x D (T + U) ⟩
  x + (D + (T + U)) ≈⟨ +-congˡ (sym (+-assoc D T U)) ⟩
  x + ((D + T) + U) ≈⟨ +-congˡ (+-congʳ (+-comm D T)) ⟩
  x + ((T + D) + U) ≈⟨ +-congˡ (+-assoc T D U) ⟩
  x + (T + (D + U)) ≈⟨ sym (+-assoc x T (D + U)) ⟩
  (x + T) + (D + U) ∎

-- q * (a * r) ≈ a * (q * r)
*-swap : ∀ q a r → q * (a * r) ≈ a * (q * r)
*-swap q a r = begin
  q * (a * r) ≈⟨ sym (*-assoc q a r) ⟩
  (q * a) * r ≈⟨ *-congʳ (*-comm q a) ⟩
  (a * q) * r ≈⟨ *-assoc a q r ⟩
  a * (q * r) ∎

reg0 : ∀ q Sm D a e r →
       (q * Sm + D) + a * ((q + e) * r) ≈ q * (Sm + a * r) + (D + (a * e) * r)
reg0 q Sm D a e r = begin
  (q * Sm + D) + a * ((q + e) * r)
    ≈⟨ +-congˡ (*-congˡ (distribʳ r q e)) ⟩
  (q * Sm + D) + a * (q * r + e * r)
    ≈⟨ +-congˡ (distribˡ a (q * r) (e * r)) ⟩
  (q * Sm + D) + (a * (q * r) + a * (e * r))
    ≈⟨ +-interchange (q * Sm) D _ _ ⟩
  (q * Sm + a * (q * r)) + (D + a * (e * r))
    ≈⟨ +-cong (+-congˡ (sym (*-swap q a r))) (+-congˡ (sym (*-assoc a e r))) ⟩
  (q * Sm + q * (a * r)) + (D + (a * e) * r)
    ≈⟨ +-congʳ (sym (distribˡ q Sm (a * r))) ⟩
  q * (Sm + a * r) + (D + (a * e) * r) ∎

reg2 : ∀ q s D a r → (q * s + D) + a * (q * r) ≈ q * (s + a * r) + D
reg2 q s D a r = begin
  (q * s + D) + a * (q * r) ≈⟨ +-assoc _ _ _ ⟩
  q * s + (D + a * (q * r)) ≈⟨ +-congˡ (+-comm _ _) ⟩
  q * s + (a * (q * r) + D) ≈⟨ sym (+-assoc _ _ _) ⟩
  (q * s + a * (q * r)) + D ≈⟨ +-congʳ (+-congˡ (sym (*-swap q a r))) ⟩
  (q * s + q * (a * r)) + D ≈⟨ +-congʳ (sym (distribˡ q s (a * r))) ⟩
  q * (s + a * r) + D ∎

-- S c χ n y = Σ_{i<n} c i * χ i y
S : (ℕ → Carrier) → (ℕ → Carrier → Carrier) → ℕ → Carrier → Carrier
S c χ zero    y = 0#
S c χ (suc n) y = S c χ n y + c n * χ n y

module _ (_≟_ : Decidable _≈_)
         (inv : ∀ {x} → x ≉ 0# → Σ Carrier (λ w → x * w ≈ 1#)) where

  *-nz : ∀ {x y} → x ≉ 0# → y ≉ 0# → x * y ≉ 0#
  *-nz {x} {y} x0 y0 xy with inv x0
  ... | w , xw = y0 (begin
    y           ≈⟨ sym (*-identityˡ y) ⟩
    1# * y      ≈⟨ *-congʳ (sym (trans (*-comm w x) xw)) ⟩
    (w * x) * y ≈⟨ *-assoc w x y ⟩
    w * (x * y) ≈⟨ *-congˡ xy ⟩
    w * 0#      ≈⟨ zeroʳ w ⟩
    0#          ∎)

  sub-≉ : ∀ {a b} → a ≉ b → (a - b) ≉ 0#
  sub-≉ {a} {b} ab s = ab (begin
    a            ≈⟨ sym (sub-add a b) ⟩
    b + (a - b)  ≈⟨ +-comm _ _ ⟩
    (a - b) + b  ≈⟨ +-congʳ s ⟩
    0# + b       ≈⟨ +-identityˡ b ⟩
    b            ∎)

  -- finite search for a nonzero coefficient
  find : ∀ n (c : ℕ → Carrier) →
         (Σ ℕ (λ i → i < n × c i ≉ 0#)) ⊎ (∀ i → i < n → c i ≈ 0#)
  find zero c = inj₂ (λ i ())
  find (suc n) c with find n c
  ... | inj₁ (i , i<n , ci) = inj₁ (i , m<n⇒m<1+n i<n , ci)
  ... | inj₂ all0 with c n ≟ 0#
  ...   | no cn  = inj₁ (n , n<1+n n , cn)
  ...   | yes cn = inj₂ step
    where
    step : ∀ i → i < suc n → c i ≈ 0#
    step i i<sn with m<1+n⇒m<n∨m≡n i<sn
    ... | inj₁ i<n      = all0 i i<n
    ... | inj₂ ≡.refl   = cn

  zero-S : ∀ (c : ℕ → Carrier) (χ : ℕ → Carrier → Carrier) n →
           (∀ i → i < n → c i ≈ 0#) → ∀ y → S c χ n y ≈ 0#
  zero-S c χ zero    h y = refl
  zero-S c χ (suc n) h y = begin
    S c χ n y + c n * χ n y ≈⟨ +-cong (zero-S c χ n (λ i i<n → h i (m<n⇒m<1+n i<n)) y)
                                     (*-congʳ (h n (n<1+n n))) ⟩
    0# + 0# * χ n y         ≈⟨ +-congˡ (zeroˡ _) ⟩
    0# + 0#                 ≈⟨ +-identityˡ 0# ⟩
    0#                      ∎

  module _ (χ : ℕ → Carrier → Carrier)
           (χ-* : ∀ i x y → χ i (x * y) ≈ χ i x * χ i y)
           (χ-1 : ∀ i → χ i 1# ≈ 1#) where

    -- S_m (x y) = q * S_m y + Σ_{i<m} c_i (χ_i x - q) χ_i y, where q = χ_n x
    split : ∀ (c : ℕ → Carrier) x q m y →
            S c χ m (x * y) ≈
            q * S c χ m y + S (λ i → c i * (χ i x - q)) χ m y
    split c x q zero y = sym (trans (+-identityʳ _) (zeroʳ q))
    split c x q (suc m) y = begin
      S c χ m (x * y) + c m * χ m (x * y)
        ≈⟨ +-cong (split c x q m y) (*-congˡ (χ-* m x y)) ⟩
      (q * Sm + D) + c m * (χ m x * χ m y)
        ≈⟨ +-congˡ (*-congˡ (*-congʳ (sym (sub-add (χ m x) q)))) ⟩
      (q * Sm + D) + c m * ((q + (χ m x - q)) * χ m y)
        ≈⟨ reg0 q Sm D (c m) (χ m x - q) (χ m y) ⟩
      q * (Sm + c m * χ m y) + (D + (c m * (χ m x - q)) * χ m y) ∎
      where
      Sm = S c χ m y
      D  = S (λ i → c i * (χ i x - q)) χ m y

    independence :
      ∀ n (c : ℕ → Carrier) →
      (∀ i j → i < j → j < n → Σ Carrier (λ x → χ i x ≉ χ j x)) →
      Σ ℕ (λ j → j < n × c j ≉ 0#) →
      Σ Carrier (λ y → S c χ n y ≉ 0#)
    independence zero c apart (j , () , _)
    independence (suc n) c apart (j , j<sn , cj) with find n c
    independence (suc n) c apart (j , j<sn , cj) | inj₁ (i , i<n , ci) = go
      where
      x : Carrier
      x = Σ.proj₁ (apart i n i<n (n<1+n n))
      xap : χ i x ≉ χ n x
      xap = Σ.proj₂ (apart i n i<n (n<1+n n))
      q : Carrier
      q = χ n x
      d : ℕ → Carrier
      d k = c k * (χ k x - q)
      di : d i ≉ 0#
      di = *-nz ci (sub-≉ xap)
      ih : Σ Carrier (λ y → S d χ n y ≉ 0#)
      ih = independence n d
             (λ a b a<b b<n → apart a b a<b (m<n⇒m<1+n b<n)) (i , i<n , di)
      go : Σ Carrier (λ y → S c χ (suc n) y ≉ 0#)
      go = pick (Σ.proj₁ ih) (Σ.proj₂ ih)
        where
        -- S_{n+1} (x y) = q * S_{n+1} y + S d n y
        key : ∀ y → S c χ (suc n) (x * y) ≈ q * S c χ (suc n) y + S d χ n y
        key y = begin
          S c χ n (x * y) + c n * χ n (x * y)
            ≈⟨ +-cong (split c x q n y) (*-congˡ (χ-* n x y)) ⟩
          (q * S c χ n y + S d χ n y) + c n * (q * χ n y)
            ≈⟨ reg2 q (S c χ n y) (S d χ n y) (c n) (χ n y) ⟩
          q * (S c χ n y + c n * χ n y) + S d χ n y ∎
        pick : ∀ y → S d χ n y ≉ 0# → Σ Carrier (λ y → S c χ (suc n) y ≉ 0#)
        pick y Dy with S c χ (suc n) (x * y) ≟ 0#
        ... | no  ne = x * y , ne
        ... | yes e0 = y , λ s0 → Dy (begin
          S d χ n y ≈⟨ sym (+-identityˡ _) ⟩
          0# + S d χ n y ≈⟨ +-congʳ (sym (zeroʳ q)) ⟩
          q * 0# + S d χ n y ≈⟨ +-congʳ (*-congˡ (sym s0)) ⟩
          q * S c χ (suc n) y + S d χ n y ≈⟨ sym (key y) ⟩
          S c χ (suc n) (x * y) ≈⟨ e0 ⟩
          0# ∎)
    independence (suc n) c apart (j , j<sn , cj) | inj₂ all0 =
      1# , λ s → cn (trans (sym fin) s)
      where
      cn : c n ≉ 0#
      cn with m<1+n⇒m<n∨m≡n j<sn
      ... | inj₁ j<n    = ⊥-elim (cj (all0 j j<n))
      ... | inj₂ ≡.refl = cj
      fin : S c χ (suc n) 1# ≈ c n
      fin = begin
        S c χ n 1# + c n * χ n 1# ≈⟨ +-cong (zero-S c χ n all0 1#) (*-congˡ (χ-1 n)) ⟩
        0# + c n * 1#             ≈⟨ +-identityˡ _ ⟩
        c n * 1#                  ≈⟨ *-identityʳ _ ⟩
        c n                       ∎
