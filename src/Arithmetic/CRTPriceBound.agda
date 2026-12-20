{-# OPTIONS --safe --without-K #-}
-- The Chinese remainder step: Eto, The Integers We Thought We Knew, v1, Lemma 6.3 (p. 29),
-- proof in Appendix B.4 (p. 55). https://arxiv.org/abs/2612.04265v1
--
-- Setting. Moduli m₀,…,mₙ₋₁ in a commutative ring, CRT multipliers e₀,…,eₙ₋₁ with
--     e_p ≡ 1 (mod m_p),   e_q ≡ 0 (mod m_p) for q ≠ p,
-- tensors Y_p ≡ X (mod m_p), and Z = Σ_p e_p Y_p.
--
-- * Congruence (`combine-congruent`, `step-congruent`): Z ≡ X modulo each m_p and modulo ∏ m_p.
--   The multipliers themselves certify that the moduli are pairwise comaximal
--   (`multipliers-comaximal`): from e_p − 1 = s m_p and e_p = t m_q we get t m_q − s m_p = 1.
--   No coprimality hypothesis and no gcd computation is needed.
-- * Price (`step-price`): if R is subadditive with R(0) ≤ 0, does not increase under the scalars
--   e_p, and R(Y_p) ≤ B for all p, then R(Z) ≤ n · B = B + ⋯ + B. This is the finite form of the
--   sum law (`finite-sum-law`): congruence alone says nothing about R(Z); subadditivity does.
--
-- In Eto's lemma R(T) = exp(F(T; y)/w(y)) for a functional F invariant under nonzero rational scalars,
-- the ring is ℤ, m_p = p^{b_p,m}, the target is X^{⊗m} and B = exp(m s / w(y)); the conclusion
-- R(Z_m) ≤ |P| exp(m s / w(y)) is `step-price` with n = |P|. Here the codomain of R is any preorder
-- with a monotone addition, so the statement needs neither real numbers nor logarithms.
-- Direct port, generalized from ℤ to commutative rings and from ℝ to preordered additions.
-- Not formalized: the lemma's corollary that the condition of A1 is equivalent to its one-modulus
-- form, which needs F, logarithms and the limit m → ∞.
module Arithmetic.CRTPriceBound where

open import Level using (_⊔_)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Fin.Properties using (suc-injective)
open import Data.Vec.Functional using (Vector; foldr)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₂)
open import Function.Base using (_∘_)
open import Relation.Binary.Bundles using (Preorder)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; cong) renaming (sym to ≡-sym; refl to ≡-refl)
open import Data.Integer.Base using (0ℤ; 1ℤ)
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Core using (Op₂)

------------------------------------------------------------------------
-- The finite sum law. V needs no laws at all; W needs a preorder and a monotone addition.

module SumLaw
  {a} {V : Set a} (_+_ : Op₂ V) (0V : V)
  {c ℓ₁ ℓ₂} (W : Preorder c ℓ₁ ℓ₂)
  (_⊕_ : Op₂ (Preorder.Carrier W)) (0W : Preorder.Carrier W)
  (⊕-mono : ∀ {u u′ v v′} → Preorder._≲_ W u u′ → Preorder._≲_ W v v′ →
            Preorder._≲_ W (u ⊕ v) (u′ ⊕ v′))
  where

  open Preorder W using (_≲_) renaming (refl to ≲-refl; trans to ≲-trans)

  ∑ : ∀ {n} → Vector V n → V
  ∑ = foldr _+_ 0V

  ∑ᵂ : ∀ {n} → Vector (Preorder.Carrier W) n → Preorder.Carrier W
  ∑ᵂ = foldr _⊕_ 0W

  -- n · B = B ⊕ (B ⊕ ⋯ ⊕ (B ⊕ 0)).
  _·_ : ℕ → Preorder.Carrier W → Preorder.Carrier W
  n · B = ∑ᵂ {n} (λ _ → B)

  record Subadditive (R : V → Preorder.Carrier W) : Set (a ⊔ ℓ₂) where
    field
      zero-law : R 0V ≲ 0W
      sum-law  : ∀ x y → R (x + y) ≲ (R x ⊕ R y)
  open Subadditive public

  finite-sum-law : ∀ {R} → Subadditive R → ∀ {n} (x : Vector V n) →
                   R (∑ x) ≲ ∑ᵂ (R ∘ x)
  finite-sum-law s {zero} x = zero-law s
  finite-sum-law s {suc n} x = ≲-trans (sum-law s _ _) (⊕-mono ≲-refl (finite-sum-law s (x ∘ suc)))

  ∑ᵂ-mono : ∀ {n} {u v : Vector (Preorder.Carrier W) n} → (∀ i → u i ≲ v i) → ∑ᵂ u ≲ ∑ᵂ v
  ∑ᵂ-mono {zero} h = ≲-refl
  ∑ᵂ-mono {suc n} h = ⊕-mono (h zero) (∑ᵂ-mono (h ∘ suc))

  uniform-sum-law : ∀ {R} → Subadditive R → ∀ {n} (x : Vector V n) {B} →
                    (∀ i → R (x i) ≲ B) → R (∑ x) ≲ (n · B)
  uniform-sum-law s x h = ≲-trans (finite-sum-law s x) (∑ᵂ-mono h)

------------------------------------------------------------------------
-- CRT multipliers in a commutative ring.

module Combination {c ℓ} (𝓡 : CommutativeRing c ℓ) where

  open CommutativeRing 𝓡 hiding (zero) renaming (Carrier to A)
  open import Algebra.Definitions.RawMagma *-rawMagma using (_∣_; _,_) public
  open import Relation.Binary.Reasoning.Setoid setoid
  import Polynomial.IntegerSolver 𝓡 as S
  open S using (_:=_; _:+_; _:*_; _:-_; :-_)

  ∑ : ∀ {n} → Vector A n → A
  ∑ = foldr _+_ 0#

  ∏ : ∀ {n} → Vector A n → A
  ∏ = foldr _*_ 1#

  ∣-resp : ∀ {m x y} → x ≈ y → m ∣ x → m ∣ y
  ∣-resp e (q , h) = q , trans h e

  ∣-+ : ∀ {m x y} → m ∣ x → m ∣ y → m ∣ (x + y)
  ∣-+ {m} (q , h) (r , k) = q + r , trans (distribʳ m q r) (+-cong h k)

  ∣-*ˡ : ∀ {m} x {y} → m ∣ y → m ∣ (x * y)
  ∣-*ˡ {m} x (q , h) = x * q , trans (*-assoc x q m) (*-cong refl h)

  ∣-*ʳ : ∀ {m x} y → m ∣ x → m ∣ (x * y)
  ∣-*ʳ {x = x} y h = ∣-resp (*-comm y x) (∣-*ˡ y h)

  ∣-∑ : ∀ {m n} (f : Vector A n) → (∀ i → m ∣ f i) → m ∣ ∑ f
  ∣-∑ {m} {zero} f h = 0# , zeroˡ m
  ∣-∑ {n = suc n} f h = ∣-+ (h zero) (∣-∑ (f ∘ suc) (h ∘ suc))

  -- If m divides f q for q ≠ p and divides f p − x, it divides ∑ f − x.
  isolate : ∀ {m n} (f : Vector A n) x p → m ∣ (f p - x) → (∀ q → p ≢ q → m ∣ f q) →
            m ∣ (∑ f - x)
  isolate {n = suc n} f x zero h others =
    ∣-resp (S.solve 3 (λ a b x → (a :- x) :+ b := (a :+ b) :- x) refl (f zero) (∑ (f ∘ suc)) x)
      (∣-+ h (∣-∑ (f ∘ suc) (λ j → others (suc j) λ ())))
  isolate {n = suc n} f x (suc p) h others =
    ∣-resp (S.solve 3 (λ a b x → a :+ (b :- x) := (a :+ b) :- x) refl (f zero) (∑ (f ∘ suc)) x)
      (∣-+ (others zero λ ()) (isolate (f ∘ suc) x p h (λ q ne → others (suc q) (ne ∘ suc-injective))))

  -- CRT multipliers for the moduli m: e_p ≡ 1 (mod m_p) and e_q ≡ 0 (mod m_p) for q ≠ p.
  record Multipliers {n} (m : Vector A n) : Set (c ⊔ ℓ) where
    field
      e      : Vector A n
      unit   : ∀ p → m p ∣ (e p - 1#)
      vanish : ∀ p q → p ≢ q → m p ∣ e q
  open Multipliers public

  combine : ∀ {n} → Vector A n → Vector A n → A
  combine e y = ∑ (λ q → e q * y q)

  -- Z ≡ X modulo each m_p.
  combine-congruent : ∀ {n} {m : Vector A n} (M : Multipliers m) (y : Vector A n) x →
                      (∀ p → m p ∣ (y p - x)) → ∀ p → m p ∣ (combine (e M) y - x)
  combine-congruent M y x h p = isolate (λ q → e M q * y q) x p own (λ q ne → ∣-*ʳ (y q) (vanish M p q ne))
    where
    own : _ ∣ (e M p * y p - x)
    own = ∣-resp (S.solve 3 (λ e y x → (e :- S.con 1ℤ) :* y :+ (y :- x) := e :* y :- x) refl (e M p) (y p) x)
            (∣-+ (∣-*ʳ (y p) (unit M p)) (h p))

  -- Comaximality with an explicit Bézout certificate u a + v b = 1.
  Comaximal : A → A → Set (c ⊔ ℓ)
  Comaximal a b = Σ[ u ∈ A ] Σ[ v ∈ A ] (u * a + v * b ≈ 1#)

  multipliers-comaximal : ∀ {n} {m : Vector A n} → Multipliers m → ∀ p q → p ≢ q → Comaximal (m p) (m q)
  multipliers-comaximal {m = m} M p q ne with unit M p | vanish M q p (ne ∘ ≡-sym)
  ... | s , hs | t , ht = - s , t , (begin
    - s * m p + t * m q        ≈⟨ S.solve 4 (λ s a t b → :- s :* a :+ t :* b := t :* b :- s :* a) refl s (m p) t (m q) ⟩
    t * m q - s * m p          ≈⟨ +-cong ht (-‿cong hs) ⟩
    e M p - (e M p - 1#)       ≈⟨ S.solve 1 (λ e → e :- (e :- S.con 1ℤ) := S.con 1ℤ) refl (e M p) ⟩
    1#                         ∎)

  comaximal-1 : ∀ a → Comaximal a 1#
  comaximal-1 a = 0# , 1# , S.solve 1 (λ a → S.con 0ℤ :* a :+ S.con 1ℤ :* S.con 1ℤ := S.con 1ℤ) refl a

  comaximal-* : ∀ {a b c} → Comaximal a b → Comaximal a c → Comaximal a (b * c)
  comaximal-* {a} {b} {c} (u , v , h) (u′ , v′ , h′) =
    u * u′ * a + u * v′ * c + v * b * u′ , v * v′ , (begin
      (u * u′ * a + u * v′ * c + v * b * u′) * a + v * v′ * (b * c)
        ≈⟨ S.solve 7 (λ u v u′ v′ a b c →
             (u :* u′ :* a :+ u :* v′ :* c :+ v :* b :* u′) :* a :+ v :* v′ :* (b :* c)
             := (u :* a :+ v :* b) :* (u′ :* a :+ v′ :* c)) refl u v u′ v′ a b c ⟩
      (u * a + v * b) * (u′ * a + v′ * c)
        ≈⟨ *-cong h h′ ⟩
      1# * 1#
        ≈⟨ *-identityˡ 1# ⟩
      1# ∎)

  comaximal-∏ : ∀ a {n} (b : Vector A n) → (∀ i → Comaximal a (b i)) → Comaximal a (∏ b)
  comaximal-∏ a {zero} b h = comaximal-1 a
  comaximal-∏ a {suc n} b h = comaximal-* (h zero) (comaximal-∏ a (b ∘ suc) (h ∘ suc))

  -- Comaximal divisors of x: their product divides x.
  ∣-product : ∀ {a b x} → Comaximal a b → a ∣ x → b ∣ x → (a * b) ∣ x
  ∣-product {a} {b} {x} (u , v , h) (q , hq) (r , hr) = u * r + v * q , (begin
    (u * r + v * q) * (a * b)    ≈⟨ S.solve 6 (λ u v q r a b →
                                      (u :* r :+ v :* q) :* (a :* b) := u :* a :* (r :* b) :+ v :* b :* (q :* a))
                                      refl u v q r a b ⟩
    u * a * (r * b) + v * b * (q * a) ≈⟨ +-cong (*-cong refl hr) (*-cong refl hq) ⟩
    u * a * x + v * b * x        ≈⟨ distribʳ x (u * a) (v * b) ⟨
    (u * a + v * b) * x          ≈⟨ *-cong h refl ⟩
    1# * x                       ≈⟨ *-identityˡ x ⟩
    x                            ∎)

  ∏-divides : ∀ {n} (m : Vector A n) → (∀ p q → p ≢ q → Comaximal (m p) (m q)) →
              ∀ {x} → (∀ p → m p ∣ x) → ∏ m ∣ x
  ∏-divides {zero} m cm {x} h = x , *-identityʳ x
  ∏-divides {suc n} m cm h =
    ∣-product (comaximal-∏ (m zero) (m ∘ suc) (λ i → cm zero (suc i) λ ()))
      (h zero) (∏-divides (m ∘ suc) (λ p q ne → cm (suc p) (suc q) (ne ∘ suc-injective)) (h ∘ suc))

  -- Z ≡ X modulo ∏ m_p.
  combine-congruent-∏ : ∀ {n} {m : Vector A n} (M : Multipliers m) (y : Vector A n) x →
                        (∀ p → m p ∣ (y p - x)) → ∏ m ∣ (combine (e M) y - x)
  combine-congruent-∏ {m = m} M y x h =
    ∏-divides m (multipliers-comaximal M) (combine-congruent M y x h)

------------------------------------------------------------------------
-- The Chinese remainder step for tensors with entries in 𝓡, indexed by an arbitrary type I.

module ChineseRemainderStep
  {c ℓ} (𝓡 : CommutativeRing c ℓ) {i} (I : Set i)
  {w ℓ₁ ℓ₂} (W : Preorder w ℓ₁ ℓ₂)
  (_⊕_ : Op₂ (Preorder.Carrier W)) (0W : Preorder.Carrier W)
  (⊕-mono : ∀ {u u′ v v′} → Preorder._≲_ W u u′ → Preorder._≲_ W v v′ →
            Preorder._≲_ W (u ⊕ v) (u′ ⊕ v′))
  where

  open CommutativeRing 𝓡 using (_+_; _*_; _-_; 0#) renaming (Carrier to A)
  open Combination 𝓡 using (_∣_; Multipliers; e; combine; combine-congruent; combine-congruent-∏; ∏; ∣-resp)
  open Preorder W using (_≲_) renaming (trans to ≲-trans)

  Tensor : Set (c ⊔ i)
  Tensor = I → A

  _+ᵀ_ : Op₂ Tensor
  (X +ᵀ Y) j = X j + Y j

  0ᵀ : Tensor
  0ᵀ _ = 0#

  _•_ : A → Tensor → Tensor
  (k • X) j = k * X j

  -- X ≡ Y modulo m, entrywise.
  _≡_[mod_] : Tensor → Tensor → A → Set (c ⊔ ℓ ⊔ i)
  X ≡ Y [mod m ] = ∀ j → m ∣ (X j - Y j)

  open SumLaw _+ᵀ_ 0ᵀ W _⊕_ 0W ⊕-mono public using (∑; _·_; Subadditive; zero-law; sum-law; uniform-sum-law)

  -- Z = Σ_p e_p Y_p.
  crt : ∀ {n} → Vector A n → Vector Tensor n → Tensor
  crt e Y = ∑ (λ q → e q • Y q)

  crt-entry : ∀ {n} (e : Vector A n) (Y : Vector Tensor n) j → crt e Y j ≡ combine e (λ q → Y q j)
  crt-entry {zero} e Y j = ≡-refl
  crt-entry {suc n} e Y j = cong (e zero * Y zero j +_) (crt-entry (e ∘ suc) (Y ∘ suc) j)

  private
    entry : ∀ {n} (e : Vector A n) (Y : Vector Tensor n) j x {k} → k ∣ (combine e (λ q → Y q j) - x) →
            k ∣ (crt e Y j - x)
    entry e Y j x = ∣-resp (CommutativeRing.reflexive 𝓡 (cong (_- x) (≡-sym (crt-entry e Y j))))

  step-congruent : ∀ {n} {m : Vector A n} (M : Multipliers m) (Y : Vector Tensor n) (X : Tensor) →
                   (∀ p → Y p ≡ X [mod m p ]) →
                   (∀ p → crt (e M) Y ≡ X [mod m p ]) × (crt (e M) Y ≡ X [mod ∏ m ])
  step-congruent M Y X h =
    (λ p j → entry (e M) Y j (X j) (combine-congruent M (λ q → Y q j) (X j) (λ q → h q j) p)) ,
    (λ j → entry (e M) Y j (X j) (combine-congruent-∏ M (λ q → Y q j) (X j) (λ q → h q j)))

  -- Hypotheses: R subadditive with R 0 ≤ 0, R(e_p Y_p) ≤ R(Y_p), R(Y_p) ≤ B.
  -- The second holds when R is invariant under the nonzero scalars e_p, as in Eto's lemma.
  step-price : ∀ {n} (e : Vector A n) (Y : Vector Tensor n) (R : Tensor → Preorder.Carrier W) →
               Subadditive R → (∀ p → R (e p • Y p) ≲ R (Y p)) →
               ∀ {B} → (∀ p → R (Y p) ≲ B) → R (crt e Y) ≲ (n · B)
  step-price e Y R s inv bound = uniform-sum-law s (λ q → e q • Y q) (λ p → ≲-trans (inv p) (bound p))

  -- Eto, Lemma 6.3: the combined tensor is congruent to X modulo every m_p and modulo ∏ m_p,
  -- and its price is at most n · B.
  chinese-remainder-step :
    ∀ {n} {m : Vector A n} (M : Multipliers m) (Y : Vector Tensor n) (X : Tensor) →
    (∀ p → Y p ≡ X [mod m p ]) →
    (R : Tensor → Preorder.Carrier W) → Subadditive R → (∀ p → R (e M p • Y p) ≲ R (Y p)) →
    ∀ {B} → (∀ p → R (Y p) ≲ B) →
    (crt (e M) Y ≡ X [mod ∏ m ]) × (R (crt (e M) Y) ≲ (n · B))
  chinese-remainder-step M Y X h R s inv bound =
    proj₂ (step-congruent M Y X h) , step-price (e M) Y R s inv bound
