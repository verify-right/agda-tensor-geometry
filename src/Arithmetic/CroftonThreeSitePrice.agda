{-# OPTIONS --safe --without-K #-}
-- The finite Crofton price of three sites whose cuts all have rank r.
--
-- Sites p, q, s; gaps e₁ = p − q, e₂ = q − s, e₃ = p − s (the pair differences
-- of Arithmetic.CroftonSectors.pairDiffs). On a sector (A , B) the sites are
-- ordered a, b, c by ⟨A+B,·⟩ (Arithmetic.CroftonOrder3). The two cuts of the
-- sector have weights x = wt (b−a) and y = wt (c−b), and wt is additive in the
-- gap (Arithmetic.CroftonWeightAlgebra), so wt (c−a) ≈ x ⊞ y. The three signed
-- weights signedW e₁, signedW e₂, signedW e₃ are wt of b−a, c−b, c−a in some
-- order, because a tie ⟨A+B,e⟩ = 0 is resolved by the sort and by `signedW` in
-- the same direction (the earlier site of p, q, s comes first, and each eᵢ is
-- earlier minus later). Hence on every sector
--
--   (x ⊞ y) ⊞ (x ⊞ y) ≈ signedW e₁ ⊞ (signedW e₂ ⊞ signedW e₃).
--
-- Summing over the sectors and applying the wire law
-- (Arithmetic.CroftonTwoSite.wire-quarter) to each eᵢ gives, with ℓ₁, ℓ₂, ℓ₃
-- the lengths of e₁, e₂, e₃ and Q the calibrated sum of all x ⊞ y,
--
--   Q ⊞ Q ≈ fr ℓ₁ ⊞ (fr ℓ₂ ⊞ fr ℓ₃).
--
-- Theorem `three-site-price`. If p, q, s are distinct and every cut of the
-- sectors has rank r (`Ranks`), then
--
--   price rk (p ∷ q ∷ s ∷ []) ≋ (r , half (fr ℓ₁ ⊞ (fr ℓ₂ ⊞ fr ℓ₃))) ∷ [],
--
-- that is ‖p−q‖+‖q−s‖+‖p−s‖ over 2, times log₂ r. `half W` is num W / (2 · den W).
-- The equality is of formal sums (Arithmetic.CroftonTwoSitePrice.≋). It is not an
-- evaluation of logarithms. That a tensor network has the ranks `Ranks` is an
-- assumption.
module Arithmetic.CroftonThreeSitePrice where

open import Arithmetic.ConvexSplit using (Point)
import Arithmetic.CroftonOrder3 as O3
import Arithmetic.CroftonPrice as CP
open CP using (LogSum; cutTerms)
open import Arithmetic.CroftonSectors using (_⊟_; sectors; orderOn) renaming (_⊞_ to _⊞v_)
import Arithmetic.CroftonSum as CS
import Arithmetic.CroftonTwoSite as CT
import Arithmetic.CroftonTwoSitePrice as TS
import Arithmetic.CroftonWeightAlgebra as WA
import Arithmetic.CroftonWire as CW
open import Arithmetic.OrderedDomain using (OrderedDomain; module Lemmas)
open import Arithmetic.OrderedDomainLength using (Embedding; module Lengths)
open import Arithmetic.ProjectionChain using (Vec; dot; neg)
open import Data.Integer.Base using (+_)
open import Data.List.Base using (List; []; _∷_; _++_; concatMap)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Nat.Base using (ℕ)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _≤_; _<_) renaming (_+_ to _+ℚ_; _-_ to _-ℚ_)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Empty using (⊥-elim)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary.Negation.Core using (¬_)

-- (b − a) + (c − b) = c − a
vec-add : ∀ a b c → (b ⊟ a) ⊞v (c ⊟ b) ≡ c ⊟ a
vec-add (a₁ , a₂) (b₁ , b₂) (c₁ , c₂) = cong₂ _,_ (go a₁ b₁ c₁) (go a₂ b₂ c₂)
  where go : ∀ a b c → (b -ℚ a) +ℚ (c -ℚ b) ≡ c -ℚ a
        go = solve-∀

-- The ranks of the cuts that occur: the three single sites and six ordered pairs.
open import Data.Empty using (⊥-elim)

-- The ranks of the cuts that occur: the three single sites and six ordered pairs.
record Ranks (rk : List Point → ℕ) (p q s : Point) (r : ℕ) : Set where
  field
    r-p : rk (p ∷ []) ≡ r
    r-q : rk (q ∷ []) ≡ r
    r-s : rk (s ∷ []) ≡ r
    r-pq : rk (p ∷ q ∷ []) ≡ r
    r-qp : rk (q ∷ p ∷ []) ≡ r
    r-qs : rk (q ∷ s ∷ []) ≡ r
    r-ps : rk (p ∷ s ∷ []) ≡ r
    r-sp : rk (s ∷ p ∷ []) ≡ r
    r-sq : rk (s ∷ q ∷ []) ≡ r

------------------------------------------------------------------------
-- Arithmetic of fractions

module _ (K : OrderedDomain) (E : Embedding K) where
  open OrderedDomain K using (Carrier; 0#; 1#; _+_; _*_; -_; no-zero-divisors)
  open Lemmas K
  open S using (solve; _:+_; _:*_; :-_; _:=_; con)
  open Embedding E
  open Lengths K E using (IsLenK)
  open CP.Frac
  private
    Frac = CP.Frac K E
    fr = CP.fr K E
    infix 4 _≈_
    infixl 6 _⊞_
    _≈_ : Frac → Frac → Set
    _≈_ = CP._≈_ K E
    _⊞_ : Frac → Frac → Frac
    _⊞_ = CP._⊞_ K E
    ≈-refl : ∀ {x} → x ≈ x
    ≈-refl {x} = CP.≈-refl K E {x}
    ≈-sym : ∀ {x y} → x ≈ y → y ≈ x
    ≈-sym {x} {y} = CP.≈-sym K E {x} {y}
    ≈-trans : ∀ {x y z} → x ≈ y → y ≈ z → x ≈ z
    ≈-trans {x} {y} {z} = CP.≈-trans K E {x} {y} {z}
    ⊞-cong : ∀ {x x′ y y′} → x ≈ x′ → y ≈ y′ → x ⊞ y ≈ x′ ⊞ y′
    ⊞-cong {x} {x′} {y} {y′} = CS.⊞F-cong K E {x} {x′} {y} {y′}
    ⊞-congʳ : ∀ {c a b} → a ≈ b → c ⊞ a ≈ c ⊞ b
    ⊞-congʳ {c} {a} {b} = CP.⊞-congʳ K E {c} {a} {b}
    ⊞-comm : ∀ x y → x ⊞ y ≈ y ⊞ x
    ⊞-comm = CS.⊞F-comm K E
    ⊞-assoc : ∀ x y z → (x ⊞ y) ⊞ z ≈ x ⊞ (y ⊞ z)
    ⊞-assoc = CS.⊞F-assoc K E
    quarter = CW.quarter K E

  -- a ⊞ (b ⊞ c)
  Q3 : Frac → Frac → Frac → Frac
  Q3 a b c = a ⊞ (b ⊞ c)

  -- (a ⊞ b) ⊞ (c ⊞ d) ≈ (a ⊞ c) ⊞ (b ⊞ d)
  ⊞-interchange : ∀ a b c d → (a ⊞ b) ⊞ (c ⊞ d) ≈ (a ⊞ c) ⊞ (b ⊞ d)
  ⊞-interchange a b c d = go (num a) (num b) (num c) (num d) (den a) (den b) (den c) (den d)
    where
    go : ∀ na nb nc nd da db dc dd →
      ((na * db + nb * da) * (dc * dd) + (nc * dd + nd * dc) * (da * db)) * ((da * dc) * (db * dd))
      ≡ ((na * dc + nc * da) * (db * dd) + (nb * dd + nd * db) * (da * dc)) * ((da * db) * (dc * dd))
    go = λ na nb nc nd da db dc dd → solve 8 (λ na nb nc nd da db dc dd →
      ((((na :* db) :+ (nb :* da)) :* (dc :* dd)) :+ (((nc :* dd) :+ (nd :* dc)) :* (da :* db))) :* ((da :* dc) :* (db :* dd))
      := ((((na :* dc) :+ (nc :* da)) :* (db :* dd)) :+ (((nb :* dd) :+ (nd :* db)) :* (da :* dc))) :* ((da :* db) :* (dc :* dd)))
      refl na nb nc nd da db dc dd

  Q3-⊞ : ∀ a₁ a₂ a₃ b₁ b₂ b₃ → Q3 a₁ a₂ a₃ ⊞ Q3 b₁ b₂ b₃ ≈ Q3 (a₁ ⊞ b₁) (a₂ ⊞ b₂) (a₃ ⊞ b₃)
  Q3-⊞ a₁ a₂ a₃ b₁ b₂ b₃ =
    ≈-trans {Q3 a₁ a₂ a₃ ⊞ Q3 b₁ b₂ b₃} {(a₁ ⊞ b₁) ⊞ ((a₂ ⊞ a₃) ⊞ (b₂ ⊞ b₃))} {Q3 (a₁ ⊞ b₁) (a₂ ⊞ b₂) (a₃ ⊞ b₃)}
      (⊞-interchange a₁ (a₂ ⊞ a₃) b₁ (b₂ ⊞ b₃))
      (⊞-congʳ {a₁ ⊞ b₁} {(a₂ ⊞ a₃) ⊞ (b₂ ⊞ b₃)} {(a₂ ⊞ b₂) ⊞ (a₃ ⊞ b₃)} (⊞-interchange a₂ a₃ b₂ b₃))

  -- (x ⊞ (y ⊞ t)) doubled splits as (x ⊞ y) doubled and t doubled
  double-split : ∀ x y t → (x ⊞ (y ⊞ t)) ⊞ (x ⊞ (y ⊞ t)) ≈ ((x ⊞ y) ⊞ (x ⊞ y)) ⊞ (t ⊞ t)
  double-split x y t =
    ≈-trans {(x ⊞ (y ⊞ t)) ⊞ (x ⊞ (y ⊞ t))} {(x ⊞ x) ⊞ ((y ⊞ t) ⊞ (y ⊞ t))} {((x ⊞ y) ⊞ (x ⊞ y)) ⊞ (t ⊞ t)}
      (⊞-interchange x (y ⊞ t) x (y ⊞ t))
      (≈-trans {(x ⊞ x) ⊞ ((y ⊞ t) ⊞ (y ⊞ t))} {(x ⊞ x) ⊞ ((y ⊞ y) ⊞ (t ⊞ t))} {((x ⊞ y) ⊞ (x ⊞ y)) ⊞ (t ⊞ t)}
        (⊞-congʳ {x ⊞ x} {(y ⊞ t) ⊞ (y ⊞ t)} {(y ⊞ y) ⊞ (t ⊞ t)} (⊞-interchange y t y t))
        (≈-trans {(x ⊞ x) ⊞ ((y ⊞ y) ⊞ (t ⊞ t))} {((x ⊞ x) ⊞ (y ⊞ y)) ⊞ (t ⊞ t)} {((x ⊞ y) ⊞ (x ⊞ y)) ⊞ (t ⊞ t)}
          (≈-sym {((x ⊞ x) ⊞ (y ⊞ y)) ⊞ (t ⊞ t)} {(x ⊞ x) ⊞ ((y ⊞ y) ⊞ (t ⊞ t))} (⊞-assoc (x ⊞ x) (y ⊞ y) (t ⊞ t)))
          (⊞-cong {(x ⊞ x) ⊞ (y ⊞ y)} {(x ⊞ y) ⊞ (x ⊞ y)} {t ⊞ t} {t ⊞ t}
            (≈-sym {(x ⊞ y) ⊞ (x ⊞ y)} {(x ⊞ x) ⊞ (y ⊞ y)} (⊞-interchange x y x y)) (≈-refl {t ⊞ t}))))

  ----------------------------------------------------------------
  -- Permutations of Q3 when F ≈ U ⊞ V

  Q3-sw₁₂ : ∀ a b c → Q3 a b c ≈ Q3 b a c
  Q3-sw₁₂ a b c =
    ≈-trans {a ⊞ (b ⊞ c)} {(a ⊞ b) ⊞ c} {b ⊞ (a ⊞ c)}
      (≈-sym {(a ⊞ b) ⊞ c} {a ⊞ (b ⊞ c)} (⊞-assoc a b c))
      (≈-trans {(a ⊞ b) ⊞ c} {(b ⊞ a) ⊞ c} {b ⊞ (a ⊞ c)}
        (⊞-cong {a ⊞ b} {b ⊞ a} {c} {c} (⊞-comm a b) (≈-refl {c})) (⊞-assoc b a c))

  Q3-sw₂₃ : ∀ a b c → Q3 a b c ≈ Q3 a c b
  Q3-sw₂₃ a b c = ⊞-congʳ {a} {b ⊞ c} {c ⊞ b} (⊞-comm b c)

  module Perms (U V F : Frac) (h : F ≈ U ⊞ V) where
    T = (U ⊞ V) ⊞ (U ⊞ V)
    P1 : Q3 U V F ≈ T
    P1 = ≈-trans {U ⊞ (V ⊞ F)} {U ⊞ (V ⊞ (U ⊞ V))} {T}
      (⊞-congʳ {U} {V ⊞ F} {V ⊞ (U ⊞ V)} (⊞-congʳ {V} {F} {U ⊞ V} h))
      (≈-sym {T} {U ⊞ (V ⊞ (U ⊞ V))} (⊞-assoc U V (U ⊞ V)))
    P2 : Q3 U F V ≈ T
    P2 = ≈-trans {Q3 U F V} {Q3 U V F} {T} (≈-sym {Q3 U V F} {Q3 U F V} (Q3-sw₂₃ U V F)) P1
    P3 : Q3 F U V ≈ T
    P3 = ≈-trans {Q3 F U V} {Q3 U F V} {T} (Q3-sw₁₂ F U V) P2
    P4 : Q3 F V U ≈ T
    P4 = ≈-trans {Q3 F V U} {Q3 F U V} {T} (≈-sym {Q3 F U V} {Q3 F V U} (Q3-sw₂₃ F U V)) P3
    P5 : Q3 V F U ≈ T
    P5 = ≈-trans {Q3 V F U} {Q3 F V U} {T} (Q3-sw₁₂ V F U) P4
    P6 : Q3 V U F ≈ T
    P6 = ≈-trans {Q3 V U F} {Q3 V F U} {T} (Q3-sw₂₃ V U F) P5

  -- Rewrite three arguments of Q3 along equalities.
  close : ∀ {g₁ g₂ g₃ h₁ h₂ h₃ Z} → h₁ ≡ g₁ → h₂ ≡ g₂ → h₃ ≡ g₃ → Q3 g₁ g₂ g₃ ≈ Z → Z ≈ Q3 h₁ h₂ h₃
  close {g₁} {g₂} {g₃} {Z = Z} refl refl refl h = ≈-sym {Q3 g₁ g₂ g₃} {Z} h

  ----------------------------------------------------------------
  -- Halving

  two : Carrier
  two = 1# + 1#

  two≢0 : two ≢ 0#
  two≢0 h = 2≢0ℚ (ι-inj0 (trans ι2 h))
    where
    2≢0ℚ : 1ℚ +ℚ 1ℚ ≢ 0ℚ
    2≢0ℚ ()
    ι2 : ι (1ℚ +ℚ 1ℚ) ≡ two
    ι2 = trans (ι-+ _ _) (cong₂ _+_ ι-1 ι-1)

  mul≢0 : ∀ {a b} → a ≢ 0# → b ≢ 0# → a * b ≢ 0#
  mul≢0 a≠0 b≠0 p with no-zero-divisors p
  ... | inj₁ z = a≠0 z
  ... | inj₂ z = b≠0 z

  half : Frac → Frac
  half W = CP._/_[_] (num W) (den W * two) (mul≢0 (den≢0 W) two≢0)

  cancel : ∀ {c x y} → c ≢ 0# → c * x ≡ c * y → x ≡ y
  cancel {c} {x} {y} c≠0 h with no-zero-divisors {c} {x + - y} (trans (dist c x y) (trans (cong (λ t → t + - (c * y)) h) (inv (c * y))))
    where dist : ∀ c x y → c * (x + - y) ≡ c * x + - (c * y)
          dist = λ c x y → solve 3 (λ c x y → (c :* (x :+ (:- y))) := ((c :* x) :+ (:- (c :* y)))) refl c x y
          inv : ∀ a → a + - a ≡ 0#
          inv = λ a → solve 1 (λ a → (a :+ (:- a)) := con (+ 0)) refl a
  ... | inj₁ z = ⊥-elim (c≠0 z)
  ... | inj₂ z = trans (sym (cb x y)) (trans (cong (_+ y) z) (+-identityˡ y))
    where cb : ∀ x y → x + - y + y ≡ x
          cb = λ x y → solve 2 (λ x y → (((x :+ (:- y)) :+ y)) := x) refl x y

  -- Q ⊞ Q ≈ W implies Q ≈ W/2
  half-of : ∀ Q W → Q ⊞ Q ≈ W → Q ≈ half W
  half-of Q W h = cancel (den≢0 Q) (trans (lhs (num Q) (den Q) (den W)) (trans h′ (sym (rhs (num W) (den Q)))))
    where
    h′ : (num Q * den Q + num Q * den Q) * den W ≡ num W * (den Q * den Q)
    h′ = h
    lhs : ∀ n d w → d * (n * (w * two)) ≡ (n * d + n * d) * w
    lhs = λ n d w → solve 3 (λ n d w → (d :* (n :* (w :* ((con (+ 1)) :+ (con (+ 1)))))) := (((n :* d) :+ (n :* d)) :* w)) refl n d w
    rhs : ∀ w d → d * (w * d) ≡ w * (d * d)
    rhs = λ w d → solve 2 (λ w d → (d :* (w :* d)) := (w :* (d :* d))) refl w d
