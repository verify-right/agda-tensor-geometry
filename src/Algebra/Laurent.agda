{-# OPTIONS --safe --without-K #-}
-- The ring ℤ[T, T⁻¹] of Laurent polynomials.
--
-- A Laurent polynomial is a finite list of terms (a , c), meaning c·T^a. Two lists
-- are equal when they have the same coefficient at every exponent (`_≈_`), so a list
-- is a representative of the finitely supported function `coef : ℤ → ℤ`, i.e. of an
-- element of the group ring ℤ[ℤ]. Addition is concatenation. Multiplication is
--
--   (a , c) · ys = [ (a + b , c·d) | (b , d) ∈ ys ],   (x ∷ xs) · ys = x · ys ++ xs · ys.
--
-- The coefficient of a product is a finite convolution (`coef-⊛`):
--
--   coef (xs ⊛ ys) w = Σ_{(a,c) ∈ xs} c · coef ys (w − a).
--
-- Commutativity follows by exchanging the two sums (`cvl-comm`). Congruence of the product
-- in each factor follows from this formula and commutativity, because the right-hand side
-- depends on the list ys only through `coef ys`.
--
-- `monomial a c` is c·T^a. `coef-monomial` computes its coefficients and
-- `monomial-mul` states that monomials multiply as c·T^a · d·T^b = c·d·T^(a+b).
--
-- Reference: the group ring of an abelian group, N. Bourbaki, Algebra I, III §2.6;
-- the Lean counterpart is Mathlib `LaurentPolynomial` (`AddMonoidAlgebra ℤ ℤ`).
module Algebra.Laurent where

open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Structures using (IsCommutativeRing; IsRing; IsAbelianGroup; IsGroup; IsMonoid; IsSemigroup; IsMagma)
open import Data.Empty using (⊥-elim)
open import Data.Integer.Base using (ℤ; _+_; _-_; -_; _*_; 0ℤ; 1ℤ)
import Data.Integer.Properties as ℤP
open import Data.Integer.Solver using (module +-*-Solver)
open import Data.List.Base using (List; []; _∷_; _++_; map)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; isEquivalence)
open import Relation.Nullary.Decidable.Core using (yes; no)
open +-*-Solver

Laurent : Set
Laurent = List (ℤ × ℤ)

------------------------------------------------------------------------
-- Coefficients

-- c·T^a read at exponent w.
δ : ℤ → ℤ → ℤ → ℤ
δ a c w with a ℤP.≟ w
... | yes _ = c
... | no  _ = 0ℤ

coef : Laurent → ℤ → ℤ
coef []              w = 0ℤ
coef ((a , c) ∷ xs)  w = δ a c w + coef xs w

monomial : ℤ → ℤ → Laurent
monomial a c = (a , c) ∷ []

private
  b-from : ∀ a b w → a + b ≡ w → b ≡ w - a
  b-from a b w p = trans (solve 2 (λ a b → b := (a :+ b) :- a) refl a b) (cong (_- a) p)

  b-to : ∀ a b w → b ≡ w - a → a + b ≡ w
  b-to a b w q = trans (cong (a +_) q) (solve 2 (λ a w → a :+ (w :- a) := w) refl a w)

δ-shift : ∀ a b c w → δ (a + b) c w ≡ δ b c (w - a)
δ-shift a b c w with a + b ℤP.≟ w | b ℤP.≟ w - a
... | yes _ | yes _ = refl
... | yes p | no  q = ⊥-elim (q (b-from a b w p))
... | no  p | yes q = ⊥-elim (p (b-to a b w q))
... | no  _ | no  _ = refl

δ-scale : ∀ a c d w → δ a (c * d) w ≡ c * δ a d w
δ-scale a c d w with a ℤP.≟ w
... | yes _ = refl
... | no  _ = sym (ℤP.*-zeroʳ c)

δ-add : ∀ a c d w → δ a (c + d) w ≡ δ a c w + δ a d w
δ-add a c d w with a ℤP.≟ w
... | yes _ = refl
... | no  _ = refl

δ-neg : ∀ a c w → δ a (- c) w ≡ - δ a c w
δ-neg a c w with a ℤP.≟ w
... | yes _ = refl
... | no  _ = refl

swap-eq : ∀ a b w → a ≡ w - b → b ≡ w - a
swap-eq a b w p = b-from a b w
  (trans (cong (_+ b) p) (solve 2 (λ w b → (w :- b) :+ b := w) refl w b))

-- The terms c·T^a and d·T^b meet at the exponent w in the same way from both sides.
δ-swap : ∀ a b c d w → d * δ a c (w - b) ≡ c * δ b d (w - a)
δ-swap a b c d w with a ℤP.≟ w - b | b ℤP.≟ w - a
... | yes _ | yes _ = ℤP.*-comm d c
... | yes p | no  q = ⊥-elim (q (swap-eq a b w p))
... | no  p | yes q = ⊥-elim (p (swap-eq b a w q))
... | no  _ | no  _ = trans (ℤP.*-zeroʳ d) (sym (ℤP.*-zeroʳ c))

------------------------------------------------------------------------
-- Operations

negL : Laurent → Laurent
negL = map (λ { (a , c) → (a , - c) })

mulTerm : ℤ × ℤ → Laurent → Laurent
mulTerm (a , c) = map (λ { (b , d) → (a + b , c * d) })

infixl 7 _⊛_
_⊛_ : Laurent → Laurent → Laurent
[]       ⊛ ys = []
(x ∷ xs) ⊛ ys = mulTerm x ys ++ (xs ⊛ ys)

oneL : Laurent
oneL = monomial 0ℤ 1ℤ

coef-++ : ∀ xs ys w → coef (xs ++ ys) w ≡ coef xs w + coef ys w
coef-++ []            ys w = sym (ℤP.+-identityˡ _)
coef-++ ((a , c) ∷ xs) ys w =
  trans (cong (δ a c w +_) (coef-++ xs ys w)) (sym (ℤP.+-assoc (δ a c w) (coef xs w) (coef ys w)))

coef-neg : ∀ xs w → coef (negL xs) w ≡ - coef xs w
coef-neg []            w = refl
coef-neg ((a , c) ∷ xs) w =
  trans (cong₂ _+_ (δ-neg a c w) (coef-neg xs w)) (sym (ℤP.neg-distrib-+ (δ a c w) (coef xs w)))

coef-mulTerm : ∀ a c ys w → coef (mulTerm (a , c) ys) w ≡ c * coef ys (w - a)
coef-mulTerm a c []            w = sym (ℤP.*-zeroʳ c)
coef-mulTerm a c ((b , d) ∷ ys) w =
  trans (cong₂ _+_ (trans (δ-shift a b (c * d) w) (δ-scale b c d (w - a))) (coef-mulTerm a c ys w))
        (sym (ℤP.*-distribˡ-+ c (δ b d (w - a)) (coef ys (w - a))))

-- Σ_{(a,c) ∈ xs} c · g (w − a).
cvl : Laurent → (ℤ → ℤ) → ℤ → ℤ
cvl []              g w = 0ℤ
cvl ((a , c) ∷ xs)  g w = c * g (w - a) + cvl xs g w

coef-⊛ : ∀ xs ys w → coef (xs ⊛ ys) w ≡ cvl xs (coef ys) w
coef-⊛ []              ys w = refl
coef-⊛ ((a , c) ∷ xs) ys w =
  trans (coef-++ (mulTerm (a , c) ys) (xs ⊛ ys) w)
        (cong₂ _+_ (coef-mulTerm a c ys w) (coef-⊛ xs ys w))

cvl-cong : ∀ xs {g h : ℤ → ℤ} → (∀ u → g u ≡ h u) → ∀ w → cvl xs g w ≡ cvl xs h w
cvl-cong []             e w = refl
cvl-cong ((a , c) ∷ xs) e w = cong₂ _+_ (cong (c *_) (e (w - a))) (cvl-cong xs e w)

cvl-+ : ∀ xs (g h : ℤ → ℤ) w → cvl xs (λ u → g u + h u) w ≡ cvl xs g w + cvl xs h w
cvl-+ []             g h w = refl
cvl-+ ((a , c) ∷ xs) g h w =
  trans (cong (c * (g (w - a) + h (w - a)) +_) (cvl-+ xs g h w))
        (solve 5 (λ c x y A B → c :* (x :+ y) :+ (A :+ B) := (c :* x :+ A) :+ (c :* y :+ B)) refl
          c (g (w - a)) (h (w - a)) (cvl xs g w) (cvl xs h w))

cvl-scale : ∀ xs k (g : ℤ → ℤ) w → cvl xs (λ u → k * g u) w ≡ k * cvl xs g w
cvl-scale []             k g w = sym (ℤP.*-zeroʳ k)
cvl-scale ((a , c) ∷ xs) k g w =
  trans (cong (c * (k * g (w - a)) +_) (cvl-scale xs k g w))
        (solve 4 (λ c k x A → c :* (k :* x) :+ k :* A := k :* (c :* x :+ A)) refl c k (g (w - a)) (cvl xs g w))

cvl-++ : ∀ xs ys (g : ℤ → ℤ) w → cvl (xs ++ ys) g w ≡ cvl xs g w + cvl ys g w
cvl-++ []             ys g w = sym (ℤP.+-identityˡ _)
cvl-++ ((a , c) ∷ xs) ys g w =
  trans (cong (c * g (w - a) +_) (cvl-++ xs ys g w)) (sym (ℤP.+-assoc (c * g (w - a)) (cvl xs g w) (cvl ys g w)))

cvl-mulTerm : ∀ a c ys (g : ℤ → ℤ) w → cvl (mulTerm (a , c) ys) g w ≡ c * cvl ys g (w - a)
cvl-mulTerm a c []             g w = sym (ℤP.*-zeroʳ c)
cvl-mulTerm a c ((b , d) ∷ ys) g w =
  trans (cong₂ _+_ (cong (c * d *_) (cong g (solve 3 (λ w a b → w :- (a :+ b) := (w :- a) :- b) refl w a b)))
                   (cvl-mulTerm a c ys g w))
        (solve 4 (λ c d x A → c :* d :* x :+ c :* A := c :* (d :* x :+ A)) refl c d (g ((w - a) - b)) (cvl ys g (w - a)))

cvl-⊛ : ∀ xs ys (g : ℤ → ℤ) w → cvl (xs ⊛ ys) g w ≡ cvl xs (λ u → cvl ys g u) w
cvl-⊛ []             ys g w = refl
cvl-⊛ ((a , c) ∷ xs) ys g w =
  trans (cvl-++ (mulTerm (a , c) ys) (xs ⊛ ys) g w)
        (cong₂ _+_ (cvl-mulTerm a c ys g w) (cvl-⊛ xs ys g w))

cvl-zero : ∀ ys w → cvl ys (coef []) w ≡ 0ℤ
cvl-zero []             w = refl
cvl-zero ((b , d) ∷ ys) w = trans (cong₂ _+_ (ℤP.*-zeroʳ d) (cvl-zero ys w)) refl

cvl-δ : ∀ ys a c w → cvl ys (δ a c) w ≡ c * coef ys (w - a)
cvl-δ []             a c w = sym (ℤP.*-zeroʳ c)
cvl-δ ((b , d) ∷ ys) a c w =
  trans (cong₂ _+_ (δ-swap a b c d w) (cvl-δ ys a c w)) (sym (ℤP.*-distribˡ-+ c (δ b d (w - a)) (coef ys (w - a))))

cvl-comm : ∀ xs ys w → cvl xs (coef ys) w ≡ cvl ys (coef xs) w
cvl-comm []             ys w = sym (cvl-zero ys w)
cvl-comm ((a , c) ∷ xs) ys w =
  trans (cong₂ _+_ (sym (cvl-δ ys a c w)) (cvl-comm xs ys w))
        (sym (cvl-+ ys (δ a c) (coef xs) w))

------------------------------------------------------------------------
-- The commutative ring

infix 4 _≈_
_≈_ : Laurent → Laurent → Set
xs ≈ ys = ∀ w → coef xs w ≡ coef ys w

≈-refl : ∀ {xs} → xs ≈ xs
≈-refl w = refl

≈-sym : ∀ {xs ys} → xs ≈ ys → ys ≈ xs
≈-sym e w = sym (e w)

≈-trans : ∀ {xs ys zs} → xs ≈ ys → ys ≈ zs → xs ≈ zs
≈-trans e f w = trans (e w) (f w)

⊕-cong : ∀ {xs xs' ys ys'} → xs ≈ xs' → ys ≈ ys' → xs ++ ys ≈ xs' ++ ys'
⊕-cong {xs} {xs'} {ys} {ys'} e f w =
  trans (coef-++ xs ys w) (trans (cong₂ _+_ (e w) (f w)) (sym (coef-++ xs' ys' w)))

negL-cong : ∀ {xs ys} → xs ≈ ys → negL xs ≈ negL ys
negL-cong {xs} {ys} e w = trans (coef-neg xs w) (trans (cong -_ (e w)) (sym (coef-neg ys w)))

⊛-comm : ∀ xs ys → xs ⊛ ys ≈ ys ⊛ xs
⊛-comm xs ys w = trans (coef-⊛ xs ys w) (trans (cvl-comm xs ys w) (sym (coef-⊛ ys xs w)))

-- The value of the product in the first factor depends only on its coefficients.
⊛-congʳ : ∀ {ys ys'} xs → ys ≈ ys' → xs ⊛ ys ≈ xs ⊛ ys'
⊛-congʳ {ys} {ys'} xs e w = trans (coef-⊛ xs ys w) (trans (cvl-cong xs e w) (sym (coef-⊛ xs ys' w)))

⊛-cong : ∀ {xs xs' ys ys'} → xs ≈ xs' → ys ≈ ys' → xs ⊛ ys ≈ xs' ⊛ ys'
⊛-cong {xs} {xs'} {ys} {ys'} e f =
  λ w → trans (⊛-congʳ {ys} {ys'} xs f w)
    (trans (⊛-comm xs ys' w) (trans (⊛-congʳ {xs} {xs'} ys' e w) (⊛-comm ys' xs' w)))

⊛-assoc : ∀ xs ys zs → (xs ⊛ ys) ⊛ zs ≈ xs ⊛ (ys ⊛ zs)
⊛-assoc xs ys zs w =
  trans (coef-⊛ (xs ⊛ ys) zs w)
    (trans (cvl-⊛ xs ys (coef zs) w)
      (trans (cvl-cong xs (λ u → sym (coef-⊛ ys zs u)) w) (sym (coef-⊛ xs (ys ⊛ zs) w))))

⊛-identityˡ : ∀ xs → oneL ⊛ xs ≈ xs
⊛-identityˡ xs w =
  trans (coef-⊛ oneL xs w)
    (trans (ℤP.+-identityʳ _) (trans (ℤP.*-identityˡ _) (cong (coef xs) (ℤP.+-identityʳ w))))

⊛-distribˡ : ∀ xs ys zs → xs ⊛ (ys ++ zs) ≈ (xs ⊛ ys) ++ (xs ⊛ zs)
⊛-distribˡ xs ys zs w =
  trans (coef-⊛ xs (ys ++ zs) w)
    (trans (cvl-cong xs (λ u → coef-++ ys zs u) w)
      (trans (cvl-+ xs (coef ys) (coef zs) w)
        (trans (cong₂ _+_ (sym (coef-⊛ xs ys w)) (sym (coef-⊛ xs zs w))) (sym (coef-++ (xs ⊛ ys) (xs ⊛ zs) w)))))

⊕-assoc : ∀ xs ys zs → (xs ++ ys) ++ zs ≈ xs ++ (ys ++ zs)
⊕-assoc xs ys zs w =
  trans (coef-++ (xs ++ ys) zs w) (trans (cong (_+ coef zs w) (coef-++ xs ys w))
    (trans (ℤP.+-assoc (coef xs w) (coef ys w) (coef zs w))
      (trans (cong (coef xs w +_) (sym (coef-++ ys zs w))) (sym (coef-++ xs (ys ++ zs) w)))))

⊕-comm : ∀ xs ys → xs ++ ys ≈ ys ++ xs
⊕-comm xs ys w = trans (coef-++ xs ys w) (trans (ℤP.+-comm (coef xs w) (coef ys w)) (sym (coef-++ ys xs w)))

⊕-identityˡ : ∀ xs → [] ++ xs ≈ xs
⊕-identityˡ xs w = refl

⊕-inverseʳ : ∀ xs → xs ++ negL xs ≈ []
⊕-inverseʳ xs w = trans (coef-++ xs (negL xs) w) (trans (cong (coef xs w +_) (coef-neg xs w)) (ℤP.+-inverseʳ (coef xs w)))

⊕-inverseˡ : ∀ xs → negL xs ++ xs ≈ []
⊕-inverseˡ xs w = trans (⊕-comm (negL xs) xs w) (⊕-inverseʳ xs w)

laurentRing : CommutativeRing _ _
laurentRing = record
  { Carrier = Laurent ; _≈_ = _≈_ ; _+_ = _++_ ; _*_ = _⊛_ ; -_ = negL ; 0# = [] ; 1# = oneL
  ; isCommutativeRing = record
    { isRing = record
      { +-isAbelianGroup = record
        { isGroup = record
          { isMonoid = record
            { isSemigroup = record
              { isMagma = record { isEquivalence = record { refl = λ {x} → ≈-refl {x} ; sym = λ {x} {y} → ≈-sym {x} {y} ; trans = λ {x} {y} {z} → ≈-trans {x} {y} {z} }
                                 ; ∙-cong = λ {x} {y} {u} {v} → ⊕-cong {x} {y} {u} {v} }
              ; assoc = ⊕-assoc }
            ; identity = ⊕-identityˡ , (λ xs w → trans (coef-++ xs [] w) (ℤP.+-identityʳ (coef xs w))) }
          ; inverse = ⊕-inverseˡ , ⊕-inverseʳ
          ; ⁻¹-cong = λ {x} {y} → negL-cong {x} {y} }
        ; comm = ⊕-comm }
      ; *-cong = λ {x} {y} {u} {v} → ⊛-cong {x} {y} {u} {v}
      ; *-assoc = ⊛-assoc
      ; *-identity = ⊛-identityˡ , (λ xs w → trans (⊛-comm xs oneL w) (⊛-identityˡ xs w))
      ; distrib = ⊛-distribˡ' , ⊛-distribʳ' }
    ; *-comm = ⊛-comm }
  }
  where
  ⊛-distribˡ' : ∀ xs ys zs → xs ⊛ (ys ++ zs) ≈ (xs ⊛ ys) ++ (xs ⊛ zs)
  ⊛-distribˡ' = ⊛-distribˡ
  ⊛-distribʳ' : ∀ xs ys zs → (ys ++ zs) ⊛ xs ≈ (ys ⊛ xs) ++ (zs ⊛ xs)
  ⊛-distribʳ' xs ys zs w = trans (⊛-comm (ys ++ zs) xs w)
    (trans (⊛-distribˡ xs ys zs w)
      (⊕-cong {xs ⊛ ys} {ys ⊛ xs} {xs ⊛ zs} {zs ⊛ xs} (⊛-comm xs ys) (⊛-comm xs zs) w))

------------------------------------------------------------------------
-- Monomials

coef-monomial : ∀ a c w → coef (monomial a c) w ≡ δ a c w
coef-monomial a c w = ℤP.+-identityʳ _

-- c·T^a · d·T^b = (c·d)·T^(a+b).
monomial-mul : ∀ a b c d → monomial a c ⊛ monomial b d ≈ monomial (a + b) (c * d)
monomial-mul a b c d w = refl
