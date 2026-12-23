{-# OPTIONS --safe --without-K #-}
-- The order principle NoInfinitesimals.
--
-- For an ordered abelian group G with a map ι : ℚ → G,
--
--   NoInfinitesimals G ι  :=  ∀ x → (∀ q > 0 → x ≤ ι q) → x ≤ 0.
--
-- It is weaker than the Archimedean property for groups and cannot be derived
-- from the ordered-group axioms: in ℚ × ℚ with the lexicographic order and
-- ι q = (q , 0), the element (0 , 1) lies below every ι q with q > 0 and above 0
-- (`lex-counterexample`). Positive instances: ℚ here, and the radical tower in
-- Arithmetic.NoInfinitesimalsTower.
module Arithmetic.NoInfinitesimals where

open import Arithmetic.OrderedGroup using (OrderedAbelianGroup)
open import Data.Empty using (⊥-elim)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; 1ℚ) renaming (_+_ to _+ℚ_; -_ to -ℚ_; _≤_ to _≤ℚ_; _<_ to _<ℚ_)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Level using (Level)
import Level
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst; subst₂)
open import Relation.Nullary using (¬_)

module _ {c ℓ : Level} (G : OrderedAbelianGroup c ℓ) where
  open OrderedAbelianGroup G

  NoInfinitesimals : (ι : ℚ → Carrier) → Set (c Level.⊔ ℓ)
  NoInfinitesimals ι = ∀ x → (∀ q → 0ℚ <ℚ q → x ≤ ι q) → x ≤ 0#

------------------------------------------------------------------------
-- ℚ

ℚ-group : OrderedAbelianGroup _ _
ℚ-group = record
  { Carrier = ℚ ; _≤_ = _≤ℚ_ ; _+_ = _+ℚ_ ; 0# = 0ℚ ; -_ = -ℚ_
  ; +-assoc = Q.+-assoc ; +-comm = Q.+-comm ; +-identityˡ = Q.+-identityˡ
  ; +-inverseʳ = Q.+-inverseʳ ; ≤-reflexive = Q.≤-reflexive
  ; ≤-trans = Q.≤-trans ; ≤-antisym = Q.≤-antisym ; +-mono-≤ = Q.+-mono-≤ }

private
  half : ℚ → ℚ
  half x = ℚ.½ ℚ.* x

  half+half : ∀ x → half x +ℚ half x ≡ x
  half+half x = trans (sym (Q.*-distribʳ-+ x ℚ.½ ℚ.½)) (Q.*-identityˡ x)

  half-pos : ∀ x → 0ℚ <ℚ x → 0ℚ <ℚ half x
  half-pos x 0<x = subst (_<ℚ half x) (Q.*-zeroʳ ℚ.½) (Q.*-monoʳ-<-pos ℚ.½ 0<x)

  half<self : ∀ x → 0ℚ <ℚ x → half x <ℚ x
  half<self x 0<x = subst₂ _<ℚ_ (Q.+-identityʳ (half x)) (half+half x)
    (Q.+-monoʳ-< (half x) (half-pos x 0<x))

ℚ-noinf : NoInfinitesimals ℚ-group (λ q → q)
ℚ-noinf x h with Q.<-cmp x 0ℚ
... | tri< x<0 _ _ = Q.<⇒≤ x<0
... | tri≈ _ x≡0 _ = Q.≤-reflexive x≡0
... | tri> _ _ 0<x = ⊥-elim (Q.<-irrefl refl (Q.<-≤-trans (half<self x 0<x) (h (half x) (half-pos x 0<x))))

------------------------------------------------------------------------
-- Counterexample: ℚ × ℚ with the lexicographic order

infix 4 _≤lex_
_≤lex_ : ℚ × ℚ → ℚ × ℚ → Set
(a , b) ≤lex (c , d) = a <ℚ c ⊎ (a ≡ c × b ≤ℚ d)

private
  lex-trans : ∀ {x y z} → x ≤lex y → y ≤lex z → x ≤lex z
  lex-trans {_ , _} {_ , _} {_ , _} (inj₁ a<c) (inj₁ c<e) = inj₁ (Q.<-trans a<c c<e)
  lex-trans (inj₁ a<c) (inj₂ (c≡e , _)) = inj₁ (subst (_ <ℚ_) c≡e a<c)
  lex-trans (inj₂ (a≡c , _)) (inj₁ c<e) = inj₁ (subst (_<ℚ _) (sym a≡c) c<e)
  lex-trans (inj₂ (a≡c , b≤d)) (inj₂ (c≡e , d≤f)) = inj₂ (trans a≡c c≡e , Q.≤-trans b≤d d≤f)

  lex-antisym : ∀ {x y} → x ≤lex y → y ≤lex x → x ≡ y
  lex-antisym {_ , _} {_ , _} (inj₁ a<c) (inj₁ c<a) = ⊥-elim (Q.<-asym a<c c<a)
  lex-antisym (inj₁ a<c) (inj₂ (c≡a , _)) = ⊥-elim (Q.<-irrefl (sym c≡a) a<c)
  lex-antisym (inj₂ (a≡c , _)) (inj₁ c<a) = ⊥-elim (Q.<-irrefl (sym a≡c) c<a)
  lex-antisym (inj₂ (a≡c , b≤d)) (inj₂ (_ , d≤b)) = cong₂ _,_ a≡c (Q.≤-antisym b≤d d≤b)

  lex-mono : ∀ {x y u v} → x ≤lex y → u ≤lex v →
    (proj₁ x +ℚ proj₁ u , proj₂ x +ℚ proj₂ u) ≤lex (proj₁ y +ℚ proj₁ v , proj₂ y +ℚ proj₂ v)
  lex-mono {_ , _} {_ , _} {_ , _} {_ , _} (inj₁ a<c) (inj₁ u<w) = inj₁ (Q.+-mono-< a<c u<w)
  lex-mono (inj₁ a<c) (inj₂ (u≡w , _)) = inj₁ (Q.+-mono-<-≤ a<c (Q.≤-reflexive u≡w))
  lex-mono (inj₂ (a≡c , _)) (inj₁ u<w) = inj₁ (Q.+-mono-≤-< (Q.≤-reflexive a≡c) u<w)
  lex-mono (inj₂ (a≡c , b≤d)) (inj₂ (u≡w , v≤z)) = inj₂ (cong₂ _+ℚ_ a≡c u≡w , Q.+-mono-≤ b≤d v≤z)

lex-group : OrderedAbelianGroup _ _
lex-group = record
  { Carrier = ℚ × ℚ ; _≤_ = _≤lex_
  ; _+_ = λ { (a , b) (c , d) → a +ℚ c , b +ℚ d } ; 0# = 0ℚ , 0ℚ
  ; -_ = λ { (a , b) → -ℚ a , -ℚ b }
  ; +-assoc = λ { (a , b) (c , d) (e , f) → cong₂ _,_ (Q.+-assoc a c e) (Q.+-assoc b d f) }
  ; +-comm = λ { (a , b) (c , d) → cong₂ _,_ (Q.+-comm a c) (Q.+-comm b d) }
  ; +-identityˡ = λ { (a , b) → cong₂ _,_ (Q.+-identityˡ a) (Q.+-identityˡ b) }
  ; +-inverseʳ = λ { (a , b) → cong₂ _,_ (Q.+-inverseʳ a) (Q.+-inverseʳ b) }
  ; ≤-reflexive = λ { refl → inj₂ (refl , Q.≤-refl) }
  ; ≤-trans = lex-trans ; ≤-antisym = lex-antisym ; +-mono-≤ = lex-mono }

lex-ι : ℚ → ℚ × ℚ
lex-ι q = q , 0ℚ

-- ι is an order embedding.
lex-ι-≤ : ∀ {p q} → p ≤ℚ q → lex-ι p ≤lex lex-ι q
lex-ι-≤ {p} {q} h with Q.<-cmp p q
... | tri< p<q _ _ = inj₁ p<q
... | tri≈ _ p≡q _ = inj₂ (p≡q , Q.≤-refl)
... | tri> _ _ q<p = ⊥-elim (Q.≤⇒≯ h q<p)

lex-ι-reflects : ∀ {p q} → lex-ι p ≤lex lex-ι q → p ≤ℚ q
lex-ι-reflects (inj₁ p<q) = Q.<⇒≤ p<q
lex-ι-reflects (inj₂ (p≡q , _)) = Q.≤-reflexive p≡q

-- x = (0 , 1) is positive and below every positive rational.
lex-x : ℚ × ℚ
lex-x = 0ℚ , 1ℚ

lex-x-below : ∀ q → 0ℚ <ℚ q → lex-x ≤lex lex-ι q
lex-x-below q 0<q = inj₁ 0<q

lex-x-not≤0 : ¬ (lex-x ≤lex (0ℚ , 0ℚ))
lex-x-not≤0 (inj₁ 0<0) = Q.<-irrefl refl 0<0
lex-x-not≤0 (inj₂ (_ , 1≤0)) = Q.≤⇒≯ 1≤0 (Q.positive⁻¹ 1ℚ)

lex-counterexample : ¬ NoInfinitesimals lex-group lex-ι
lex-counterexample ni = lex-x-not≤0 (ni lex-x lex-x-below)
