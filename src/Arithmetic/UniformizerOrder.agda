{-# OPTIONS --safe --without-K #-}
-- The order of an element with respect to a uniformizer, and its valuation laws.
--
-- Let R be a commutative ring and π ∈ R a non-zero non-unit in a ring without zero divisors.
-- `Order k x` says x = π^k · u with u a unit.  Then
--   * the exponent is unique:  Order k x, Order l x ⇒ k = l                (`order-unique`),
--   * orders add under multiplication:  Order k x, Order l y ⇒ Order (k+l) (xy)     (`order-*`),
--   * the order of a sum is at least the minimum: Order k x, Order l y, Order j (x+y)
--     ⇒ min(k,l) ≤ j                                                       (`order-+-min`),
--   * an element of order k ≥ b+1 is π^(b+1) times an element of R        (`order-divides`).
-- With R = ℤ_(p), π = p this is the p-adic valuation v_p on ℤ_(p) (`Arithmetic.LocalValuation`);
-- the same laws hold for any discrete valuation ring.  The hypotheses are used in `cancel`
-- (no zero divisors, π ≠ 0) and `no-shift` (π is not a unit).
-- Reference: Atiyah–Macdonald, Introduction to Commutative Algebra, Ch. 9 (discrete valuation rings).
open import Algebra.Bundles using (CommutativeRing)
open import Data.Empty using (⊥)
open import Data.Sum.Base using (_⊎_)
module Arithmetic.UniformizerOrder {c ℓ} (R : CommutativeRing c ℓ) (π : CommutativeRing.Carrier R)
  (π≉0 : CommutativeRing._≈_ R π (CommutativeRing.0# R) → ⊥)
  (nonunit : ∀ x → CommutativeRing._≈_ R (CommutativeRing._*_ R π x) (CommutativeRing.1# R) → ⊥)
  (domain : ∀ x y → CommutativeRing._≈_ R (CommutativeRing._*_ R x y) (CommutativeRing.0# R)
            → CommutativeRing._≈_ R x (CommutativeRing.0# R) ⊎ CommutativeRing._≈_ R y (CommutativeRing.0# R)) where

open CommutativeRing R hiding (zero)
open import Data.Empty using (⊥-elim)
open import Data.Sum.Base using (inj₁; inj₂)
open import Level using (_⊔_)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality as ≡ using (_≡_)
open import Relation.Binary.Reasoning.Setoid setoid
open import Ring.IntegerSolver R using (solve; _:=_; _:+_; _:*_; :-_)
open import Tensor.PowerWeightedDiagonal R π using (pow; pow-+; OrderLe)

Order : ℕ → Carrier → Set (c ⊔ ℓ)
Order k x = Σ[ u ∈ Carrier ] Σ[ u′ ∈ Carrier ] (u * u′ ≈ 1# × x ≈ pow k * u)

private
  -- π^k is not zero.
  pow≉0 : ∀ k → pow k ≈ 0# → ⊥
  pow≉0 zero e = nonunit 0# (trans (zeroʳ π) (trans (sym e) refl))
  pow≉0 (suc k) e with domain π (pow k) e
  ... | inj₁ p0 = π≉0 p0
  ... | inj₂ pk0 = pow≉0 k pk0

  -- Cancellation of π^k.
  cancel : ∀ k {x y} → pow k * x ≈ pow k * y → x ≈ y
  cancel k {x} {y} e with domain (pow k) (x + - y) (begin
      pow k * (x + - y)           ≈⟨ solve 3 (λ p a b → p :* (a :+ :- b) := p :* a :+ :- (p :* b)) refl (pow k) x y ⟩
      pow k * x + - (pow k * y)   ≈⟨ +-congˡ (-‿cong (sym e)) ⟩
      pow k * x + - (pow k * x)   ≈⟨ -‿inverseʳ _ ⟩
      0#                          ∎)
  ... | inj₁ pk0 = ⊥-elim (pow≉0 k pk0)
  ... | inj₂ d = begin
      x                    ≈⟨ solve 2 (λ a b → a := (a :+ :- b) :+ b) refl x y ⟩
      (x + - y) + y        ≈⟨ +-congʳ d ⟩
      0# + y               ≈⟨ +-identityˡ y ⟩
      y                    ∎

  -- A unit cannot equal π^(j+1) times anything.
  no-shift : ∀ k j {u u′ v} → u * v ≈ 1# → pow k * u ≈ pow (k ℕ.+ suc j) * u′ → ⊥
  no-shift k j {u} {u′} {v} uv e = nonunit (pow j * u′ * v) (begin
      π * (pow j * u′ * v)    ≈⟨ solve 4 (λ p a b c → p :* (a :* b :* c) := (p :* a) :* b :* c) refl π (pow j) u′ v ⟩
      pow (suc j) * u′ * v    ≈⟨ *-congʳ (sym u≈) ⟩
      u * v                   ≈⟨ uv ⟩
      1#                      ∎)
    where
    u≈ : u ≈ pow (suc j) * u′
    u≈ = cancel k (trans e (trans (*-congʳ (pow-+ k (suc j))) (*-assoc (pow k) (pow (suc j)) u′)))

  suc-shift : ∀ {k l} → k ℕ.< l → Σ[ j ∈ ℕ ] l ≡ k ℕ.+ suc j
  suc-shift {k} {l} k<l with ℕP.m≤n⇒∃[o]m+o≡n k<l
  ... | o , e = o , ≡.trans (≡.sym e) (≡.sym (ℕP.+-suc k o))

  -- Order k x with m ≤ k gives π^m ∣ x.
  order-divides : ∀ {m k x} → Order k x → m ≤ k → Σ[ t ∈ Carrier ] x ≈ pow m * t
  order-divides {m} {k} {x} (u , u′ , uu′ , ex) m≤k with ℕP.m≤n⇒∃[o]m+o≡n m≤k
  ... | a , m+a≡k = pow a * u , calc m+a≡k
    where
    calc : m ℕ.+ a ≡ k → x ≈ pow m * (pow a * u)
    calc ≡.refl = trans ex (trans (*-congʳ (pow-+ m a)) (*-assoc (pow m) (pow a) u))

order-unique : ∀ {k l x} → Order k x → Order l x → k ≡ l
order-unique {k} {l} (u , u′ , uu′ , ex) (v , v′ , vv′ , ey) with ℕP.<-cmp k l
... | tri< k<l _ _ with suc-shift k<l
...   | j , ≡.refl = ⊥-elim (no-shift k j uu′ (trans (sym ex) ey))
order-unique _ _ | tri≈ _ k≡l _ = k≡l
order-unique {k} {l} (u , u′ , uu′ , ex) (v , v′ , vv′ , ey) | tri> _ _ l<k with suc-shift l<k
... | j , ≡.refl = ⊥-elim (no-shift l j vv′ (trans (sym ey) ex))

order-* : ∀ {k l x y} → Order k x → Order l y → Order (k ℕ.+ l) (x * y)
order-* {k} {l} {x} {y} (u , u′ , uu′ , ex) (v , v′ , vv′ , ey) = u * v , u′ * v′ ,
  trans (solve 4 (λ a b c d → (a :* b) :* (c :* d) := (a :* c) :* (b :* d)) refl u v u′ v′)
        (trans (*-cong uu′ vv′) (*-identityˡ 1#)) ,
  trans (*-cong ex ey)
    (trans (solve 4 (λ a b c d → (a :* b) :* (c :* d) := (a :* c) :* (b :* d)) refl (pow k) u (pow l) v)
           (*-congʳ (sym (pow-+ k l))))

-- The order of a sum is at least any common lower bound of the orders of the summands.
order-+-min : ∀ {m k l j x y} → Order k x → Order l y → Order j (x + y) → m ≤ k → m ≤ l → m ≤ j
order-+-min {m} {k} {l} {j} {x} {y} ox oy (w , w′ , ww′ , exy) m≤k m≤l with ℕP.<-cmp j m
... | tri≈ _ ≡.refl _ = ℕP.≤-refl
... | tri> _ _ m<j = ℕP.<⇒≤ m<j
... | tri< j<m _ _ with order-divides ox m≤k | order-divides oy m≤l | suc-shift j<m
...   | a , ea | b , eb | o , ≡.refl = ⊥-elim (no-shift j o ww′ (trans (sym exy)
        (trans (+-cong ea eb) (sym (distribˡ (pow (j ℕ.+ suc o)) a b)))))
