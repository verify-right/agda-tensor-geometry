{-# OPTIONS --safe --without-K #-}
-- The Grothendieck ring of a commutative semiring R (additive group completion), without any
-- cancellation or decidability assumption on R.  A pair (a , b) stands for a − b; two pairs are equal when
-- they agree after adding a common slack:  (a , b) ≈ (c , d)  iff  a + d + s = c + b + s  for some s.
-- The slack makes ≈ transitive without cancellation in R.  R embeds by r ↦ (r , 0).
-- Used by `Algebra.PolyCertEval` to read a cone identity over a ring as an identity of semiring
-- elements with no subtraction.
-- Reference: Grothendieck group of a commutative monoid, e.g. Weibel, The K-book, II.1.
module Algebra.GrothendieckRing where

open import Algebra.Bundles using (CommutativeSemiring; CommutativeRing)
open import Algebra.Structures using (IsCommutativeRing; IsRing; IsAbelianGroup; IsGroup; IsMonoid; IsSemigroup; IsMagma)
open import Data.Maybe.Base using (nothing)
open import Data.Product.Base using (_×_; _,_; Σ; proj₁; proj₂)
open import Level using (_⊔_)
open import Relation.Binary.Core using (Rel)
open import Relation.Binary.Structures using (IsEquivalence)
open import Tactic.RingSolver.Core.AlmostCommutativeRing using (fromCommutativeSemiring)

module _ {c ℓ} (R : CommutativeSemiring c ℓ) where
  open CommutativeSemiring R renaming (Carrier to A)
  open import Relation.Binary.Reasoning.Setoid setoid
  open import Tactic.RingSolver.NonReflective (fromCommutativeSemiring R (λ _ → nothing)) using (solve; _⊜_; _⊗_; _⊕_)

  G : Set c
  G = A × A

  infix 4 _≈ᴳ_
  _≈ᴳ_ : Rel G (c ⊔ ℓ)
  (a , b) ≈ᴳ (c′ , d) = Σ A λ s → ((a + d) + s) ≈ ((c′ + b) + s)

  _+ᴳ_ _*ᴳ_ : G → G → G
  (a , b) +ᴳ (c′ , d) = (a + c′) , (b + d)
  (a , b) *ᴳ (c′ , d) = (a * c′ + b * d) , (a * d + b * c′)

  -ᴳ_ : G → G
  -ᴳ (a , b) = b , a

  0ᴳ 1ᴳ : G
  0ᴳ = 0# , 0#
  1ᴳ = 1# , 0#

  -- embedding
  ι : A → G
  ι r = r , 0#

  private
    -- equality without slack
    lift : ∀ {a b c′ d} → (a + d) ≈ (c′ + b) → (a , b) ≈ᴳ (c′ , d)
    lift h = 0# , trans (+-identityʳ _) (trans h (sym (+-identityʳ _)))

    addEq : ∀ {x y x′ y′} → x ≈ y → x′ ≈ y′ → (x + x′) ≈ (y + y′)
    addEq = +-cong

  ≈ᴳ-refl : ∀ {x} → x ≈ᴳ x
  ≈ᴳ-refl {a , b} = lift refl

  ≈ᴳ-sym : ∀ {x y} → x ≈ᴳ y → y ≈ᴳ x
  ≈ᴳ-sym {a , b} {c′ , d} (s , h) = s , sym h

  ≈ᴳ-trans : ∀ {x y z} → x ≈ᴳ y → y ≈ᴳ z → x ≈ᴳ z
  ≈ᴳ-trans {a , b} {c′ , d} {e , f} (s , h) (t , k) = (d + c′ + s + t) , (begin
    (a + f) + (d + c′ + s + t)                      ≈⟨ solve 6 (λ a f d c s t → ((a ⊕ f) ⊕ (d ⊕ c ⊕ s ⊕ t)) ⊜ (((a ⊕ d) ⊕ s) ⊕ ((c ⊕ f) ⊕ t))) refl a f d c′ s t ⟩
    ((a + d) + s) + ((c′ + f) + t)                  ≈⟨ addEq h k ⟩
    ((c′ + b) + s) + ((e + d) + t)                  ≈⟨ solve 6 (λ e b d c s t → ((((c ⊕ b) ⊕ s) ⊕ ((e ⊕ d) ⊕ t))) ⊜ ((e ⊕ b) ⊕ (d ⊕ c ⊕ s ⊕ t))) refl e b d c′ s t ⟩
    (e + b) + (d + c′ + s + t)                      ∎)

  isEquivalenceᴳ : IsEquivalence _≈ᴳ_
  isEquivalenceᴳ = record { refl = ≈ᴳ-refl ; sym = ≈ᴳ-sym ; trans = ≈ᴳ-trans }

  +ᴳ-cong : ∀ {x y u v} → x ≈ᴳ y → u ≈ᴳ v → (x +ᴳ u) ≈ᴳ (y +ᴳ v)
  +ᴳ-cong {a , b} {c′ , d} {a′ , b′} {c″ , d′} (s , h) (t , k) = (s + t) , (begin
    ((a + a′) + (d + d′)) + (s + t)   ≈⟨ solve 6 (λ a a′ d d′ s t → ((((a ⊕ a′) ⊕ (d ⊕ d′)) ⊕ (s ⊕ t))) ⊜ ((((a ⊕ d) ⊕ s) ⊕ ((a′ ⊕ d′) ⊕ t)))) refl a a′ d d′ s t ⟩
    ((a + d) + s) + ((a′ + d′) + t)   ≈⟨ addEq h k ⟩
    ((c′ + b) + s) + ((c″ + b′) + t)  ≈⟨ solve 6 (λ c c″ b b′ s t → ((((c ⊕ b) ⊕ s) ⊕ ((c″ ⊕ b′) ⊕ t))) ⊜ ((((c ⊕ c″) ⊕ (b ⊕ b′)) ⊕ (s ⊕ t)))) refl c′ c″ b b′ s t ⟩
    ((c′ + c″) + (b + b′)) + (s + t)  ∎)

  neg-cong : ∀ {x y} → x ≈ᴳ y → (-ᴳ x) ≈ᴳ (-ᴳ y)
  neg-cong {a , b} {c′ , d} (s , h) = s , trans (+-congʳ (+-comm b c′)) (trans (sym h) (+-congʳ (+-comm a d)))

  *ᴳ-comm : ∀ x y → (x *ᴳ y) ≈ᴳ (y *ᴳ x)
  *ᴳ-comm (a , b) (c′ , d) = lift (solve 4 (λ a b c d → ((a ⊗ c ⊕ b ⊗ d) ⊕ (c ⊗ b ⊕ d ⊗ a)) ⊜ ((c ⊗ a ⊕ d ⊗ b) ⊕ (a ⊗ d ⊕ b ⊗ c))) refl a b c′ d)

  -- congruence of multiplication in the left factor
  *ᴳ-congˡ : ∀ {x y} z → x ≈ᴳ y → (x *ᴳ z) ≈ᴳ (y *ᴳ z)
  *ᴳ-congˡ {a , b} {c′ , d} (p , q) (s , h) = (s * (p + q)) , (begin
    ((a * p + b * q) + (c′ * q + d * p)) + s * (p + q)
      ≈⟨ solve 7 (λ a b c d s p q → ((a ⊗ p ⊕ b ⊗ q) ⊕ (c ⊗ q ⊕ d ⊗ p)) ⊕ s ⊗ (p ⊕ q) ⊜ (((a ⊕ d) ⊕ s) ⊗ p ⊕ ((c ⊕ b) ⊕ s) ⊗ q))
               refl a b c′ d s p q ⟩
    X * p + Y * q   ≈⟨ +-cong (*-congʳ h) refl ⟩
    Y * p + Y * q   ≈⟨ +-cong refl (*-congʳ (sym h)) ⟩
    Y * p + X * q   ≈⟨ solve 7 (λ a b c d s p q → (((c ⊕ b) ⊕ s) ⊗ p ⊕ ((a ⊕ d) ⊕ s) ⊗ q) ⊜ (((c ⊗ p ⊕ d ⊗ q) ⊕ (a ⊗ q ⊕ b ⊗ p)) ⊕ s ⊗ (p ⊕ q)))
                         refl a b c′ d s p q ⟩
    ((c′ * p + d * q) + (a * q + b * p)) + s * (p + q) ∎)
    where
      X Y : A
      X = (a + d) + s
      Y = (c′ + b) + s

  *ᴳ-congʳ : ∀ x {y z} → y ≈ᴳ z → (x *ᴳ y) ≈ᴳ (x *ᴳ z)
  *ᴳ-congʳ x {y} {z} h = ≈ᴳ-trans (*ᴳ-comm x y) (≈ᴳ-trans (*ᴳ-congˡ x h) (*ᴳ-comm z x))

  *ᴳ-cong : ∀ {x y u v} → x ≈ᴳ y → u ≈ᴳ v → (x *ᴳ u) ≈ᴳ (y *ᴳ v)
  *ᴳ-cong {x} {y} {u} {v} h k = ≈ᴳ-trans (*ᴳ-congˡ u h) (*ᴳ-congʳ y k)

  +ᴳ-assoc : ∀ x y z → ((x +ᴳ y) +ᴳ z) ≈ᴳ (x +ᴳ (y +ᴳ z))
  +ᴳ-assoc (a , b) (c′ , d) (e , f) = lift (solve 6 (λ a b c d e f → (((a ⊕ c) ⊕ e) ⊕ (b ⊕ (d ⊕ f))) ⊜ ((a ⊕ (c ⊕ e)) ⊕ ((b ⊕ d) ⊕ f))) refl a b c′ d e f)

  +ᴳ-comm : ∀ x y → (x +ᴳ y) ≈ᴳ (y +ᴳ x)
  +ᴳ-comm (a , b) (c′ , d) = lift (solve 4 (λ a b c d → ((a ⊕ c) ⊕ (d ⊕ b)) ⊜ ((c ⊕ a) ⊕ (b ⊕ d))) refl a b c′ d)

  +ᴳ-identityˡ : ∀ x → (0ᴳ +ᴳ x) ≈ᴳ x
  +ᴳ-identityˡ (a , b) = lift (trans (+-congʳ (+-identityˡ a)) (+-congˡ (sym (+-identityˡ b))))

  +ᴳ-identityʳ : ∀ x → (x +ᴳ 0ᴳ) ≈ᴳ x
  +ᴳ-identityʳ x = ≈ᴳ-trans (+ᴳ-comm x 0ᴳ) (+ᴳ-identityˡ x)

  +ᴳ-inverseˡ : ∀ x → ((-ᴳ x) +ᴳ x) ≈ᴳ 0ᴳ
  +ᴳ-inverseˡ (a , b) = lift (trans (+-identityʳ (b + a)) (trans (+-comm b a) (sym (+-identityˡ (a + b)))))

  +ᴳ-inverseʳ : ∀ x → (x +ᴳ (-ᴳ x)) ≈ᴳ 0ᴳ
  +ᴳ-inverseʳ x = ≈ᴳ-trans (+ᴳ-comm x (-ᴳ x)) (+ᴳ-inverseˡ x)

  private
    one-mul : ∀ a b → (1# * a + 0# * b) ≈ a
    one-mul a b = trans (+-cong (*-identityˡ a) (zeroˡ b)) (+-identityʳ a)

  *ᴳ-identityˡ : ∀ x → (1ᴳ *ᴳ x) ≈ᴳ x
  *ᴳ-identityˡ (a , b) = lift (trans (+-congʳ (one-mul a b)) (+-congˡ (sym (trans (+-cong (*-identityˡ b) (zeroˡ a)) (+-identityʳ b)))))

  *ᴳ-identityʳ : ∀ x → (x *ᴳ 1ᴳ) ≈ᴳ x
  *ᴳ-identityʳ x = ≈ᴳ-trans (*ᴳ-comm x 1ᴳ) (*ᴳ-identityˡ x)

  *ᴳ-distribˡ : ∀ x y z → (x *ᴳ (y +ᴳ z)) ≈ᴳ ((x *ᴳ y) +ᴳ (x *ᴳ z))
  *ᴳ-distribˡ (a , b) (c′ , d) (e , f) = lift (solve 6 (λ a b c d e f →
    ((a ⊗ (c ⊕ e) ⊕ b ⊗ (d ⊕ f)) ⊕ ((a ⊗ d ⊕ b ⊗ c) ⊕ (a ⊗ f ⊕ b ⊗ e))) ⊜
    (((a ⊗ c ⊕ b ⊗ d) ⊕ (a ⊗ e ⊕ b ⊗ f)) ⊕ (a ⊗ (d ⊕ f) ⊕ b ⊗ (c ⊕ e)))) refl a b c′ d e f)

  *ᴳ-distribʳ : ∀ x y z → ((y +ᴳ z) *ᴳ x) ≈ᴳ ((y *ᴳ x) +ᴳ (z *ᴳ x))
  *ᴳ-distribʳ x y z = ≈ᴳ-trans (*ᴳ-comm (y +ᴳ z) x) (≈ᴳ-trans (*ᴳ-distribˡ x y z) (+ᴳ-cong (*ᴳ-comm x y) (*ᴳ-comm x z)))

  -- the certified solver of the standard library handles triple products
  *ᴳ-assoc : ∀ x y z → ((x *ᴳ y) *ᴳ z) ≈ᴳ (x *ᴳ (y *ᴳ z))
  *ᴳ-assoc (a , b) (c′ , d) (e , f) = lift (assocS a b c′ d e f)
    where
      open import Algebra.Solver.Ring.NaturalCoefficients.Default R using () renaming (solve to solveᴺ; _:+_ to _⊞_; _:*_ to _⊠_; _:=_ to _≔_)
      assocS : ∀ a b c d e f →
        (((a * c + b * d) * e + (a * d + b * c) * f) + (a * (c * f + d * e) + b * (c * e + d * f))) ≈
        ((a * (c * e + d * f) + b * (c * f + d * e)) + ((a * c + b * d) * f + (a * d + b * c) * e))
      assocS = solveᴺ 6 (λ a b c d e f →
        (((a ⊠ c ⊞ b ⊠ d) ⊠ e ⊞ (a ⊠ d ⊞ b ⊠ c) ⊠ f) ⊞ (a ⊠ (c ⊠ f ⊞ d ⊠ e) ⊞ b ⊠ (c ⊠ e ⊞ d ⊠ f))) ≔
        ((a ⊠ (c ⊠ e ⊞ d ⊠ f) ⊞ b ⊠ (c ⊠ f ⊞ d ⊠ e)) ⊞ ((a ⊠ c ⊞ b ⊠ d) ⊠ f ⊞ (a ⊠ d ⊞ b ⊠ c) ⊠ e))) refl

  grothendieck : CommutativeRing c (c ⊔ ℓ)
  grothendieck = record
    { Carrier = G ; _≈_ = _≈ᴳ_ ; _+_ = _+ᴳ_ ; _*_ = _*ᴳ_ ; -_ = -ᴳ_ ; 0# = 0ᴳ ; 1# = 1ᴳ
    ; isCommutativeRing = record
      { isRing = record
        { +-isAbelianGroup = record
          { isGroup = record
            { isMonoid = record
              { isSemigroup = record
                { isMagma = record { isEquivalence = isEquivalenceᴳ ; ∙-cong = +ᴳ-cong }
                ; assoc = +ᴳ-assoc }
              ; identity = +ᴳ-identityˡ , +ᴳ-identityʳ }
            ; inverse = +ᴳ-inverseˡ , +ᴳ-inverseʳ
            ; ⁻¹-cong = neg-cong }
          ; comm = +ᴳ-comm }
        ; *-cong = *ᴳ-cong
        ; *-assoc = *ᴳ-assoc
        ; *-identity = *ᴳ-identityˡ , *ᴳ-identityʳ
        ; distrib = *ᴳ-distribˡ , *ᴳ-distribʳ }
      ; *-comm = *ᴳ-comm } }
