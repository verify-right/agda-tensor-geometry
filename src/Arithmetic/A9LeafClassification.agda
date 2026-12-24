{-# OPTIONS --safe --without-K #-}
-- Leaf classification for the Lemma A.9 cut tree (Eto, The Integers We Thought We Knew, Lemma A.9,
-- https://hexagonmath.org/pdf/2612.04265v1#page=45).
--
-- A finite point list Z with no A.9 node (Arithmetic.A9Node.NoNode: no line through two points
-- of Z has points of Z strictly on both sides) is collinear or has at most three points.
--
-- Proof. If Z is not collinear, pick x y z ∈ Z with orient x y z > 0 (swap y, z if needed). For
-- w ∈ Z put A = orient y z w, B = orient z x w, C = orient x y w. Absence of a node on the lines
-- yz, zx, xy (each has the opposite vertex strictly on the positive side) gives A, B, C ≥ 0.
-- If two of them are positive, the line through the vertex common to the two corresponding
-- triangles and w separates the other two vertices. Otherwise two of them vanish, and
-- orient x y z ≠ 0 forces w to be the common vertex (`pin`).
module Arithmetic.A9LeafClassification where

open import Arithmetic.A9Node using (NoNode; Collinear; AtMost3; Leaf)
open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.Orientation
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product.Base using (_×_; _,_; ∃)
open import Data.Rational.Base using (ℚ; 0ℚ; _+_; _-_; _*_; -_) renaming (_<_ to _<ℚ_)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)

private
  _⁺ : ℚ → Set
  q ⁺ = 0ℚ <ℚ q

  neg< : ∀ {q} → 0ℚ <ℚ q → - q <ℚ 0ℚ
  neg< h = Q.neg-antimono-< h

  sub-zero : ∀ {x y} → x - y ≡ 0ℚ → x ≡ y
  sub-zero {x} {y} h = trans (go x y) (trans (cong (_+ y) h) (Q.+-identityˡ y))
    where
    go : ∀ x y → x ≡ (x - y) + y
    go = solve-∀

  irr : ∀ {q} → q ≡ 0ℚ → q ⁺ → ⊥
  irr h pos = Q.<-irrefl (sym h) pos


  cancel′ : ∀ {T d} → (T ≡ 0ℚ → ⊥) → T * d ≡ 0ℚ → d ≡ 0ℚ
  cancel′ ne h with Q.p*q≡0⇒p≡0∨q≡0 h
  ... | inj₁ t = ⊥-elim (ne t)
  ... | inj₂ d = d

  zero-comb : ∀ {H P} u v → H ≡ 0ℚ → P ≡ 0ℚ → H * u + P * v ≡ 0ℚ
  zero-comb {H} {P} u v hH hP =
    trans (cong₂ _+_ (trans (cong (_* u) hH) (Q.*-zeroˡ u)) (trans (cong (_* v) hP) (Q.*-zeroˡ v)))
          (Q.+-identityˡ 0ℚ)

-- If orient a b c ≠ 0 and w lies on the lines (c,a) and (a,b), then w = a.
pin : ∀ a b c w → 0ℚ <ℚ orient a b c → orient c a w ≡ 0ℚ → orient a b w ≡ 0ℚ → w ≡ a
pin (a₁ , a₂) (b₁ , b₂) (c₁ , c₂) (w₁ , w₂) T>0 H P =
  cong₂ _,_ (sub-zero (cancel′ Tne (trans (go₁ a₁ a₂ b₁ b₂ c₁ c₂ w₁ w₂) (zero-comb _ _ H P))))
            (sub-zero (cancel′ Tne (trans (go₂ a₁ a₂ b₁ b₂ c₁ c₂ w₁ w₂) (zero-comb _ _ H P))))
  where
  Tne : (orient (a₁ , a₂) (b₁ , b₂) (c₁ , c₂) ≡ 0ℚ) → ⊥
  Tne e = irr e T>0
  go₁ : ∀ a₁ a₂ b₁ b₂ c₁ c₂ w₁ w₂ →
    (((b₁ - a₁) * (c₂ - a₂) - (b₂ - a₂) * (c₁ - a₁)) * (w₁ - a₁)) ≡
    ((((a₁ - c₁) * (w₂ - c₂) - (a₂ - c₂) * (w₁ - c₁)) * (b₁ - a₁)) +
     (((b₁ - a₁) * (w₂ - a₂) - (b₂ - a₂) * (w₁ - a₁)) * (c₁ - a₁)))
  go₁ = solve-∀
  go₂ : ∀ a₁ a₂ b₁ b₂ c₁ c₂ w₁ w₂ →
    (((b₁ - a₁) * (c₂ - a₂) - (b₂ - a₂) * (c₁ - a₁)) * (w₂ - a₂)) ≡
    ((((a₁ - c₁) * (w₂ - c₂) - (a₂ - c₂) * (w₁ - c₁)) * (b₂ - a₂)) +
     (((b₁ - a₁) * (w₂ - a₂) - (b₂ - a₂) * (w₁ - a₁)) * (c₂ - a₂)))
  go₂ = solve-∀

-- Sign analysis for a point w of Z relative to a positive triangle x y z of Z.
module Three {Z : List Point} (nn : NoNode Z) {x y z : Point} (x∈ : x ∈ Z) (y∈ : y ∈ Z) (z∈ : z ∈ Z)
  (T>0 : 0ℚ <ℚ orient x y z) where

  zxy : 0ℚ <ℚ orient z x y
  zxy = subst (0ℚ <ℚ_) (sym (orient-cyclic z x y)) T>0

  yzx : 0ℚ <ℚ orient y z x
  yzx = subst (0ℚ <ℚ_) (sym (trans (orient-cyclic y z x) (orient-cyclic z x y))) T>0

  x≢y : x ≡ y → ⊥
  x≢y eq = irr (subst (λ t → orient x t z ≡ 0ℚ) eq (orient-same₁ x z)) T>0

  y≢z : y ≡ z → ⊥
  y≢z eq = irr (subst (λ t → orient y t x ≡ 0ℚ) eq (orient-same₁ y x)) yzx

  z≢x : z ≡ x → ⊥
  z≢x eq = irr (subst (λ t → orient z t y ≡ 0ℚ) eq (orient-same₁ z y)) zxy

  module _ {w : Point} (w∈ : w ∈ Z) where

    Sign : ℚ → Set
    Sign q = 0ℚ <ℚ q ⊎ q ≡ 0ℚ

    C-sign : Sign (orient x y w)
    C-sign with orientation x y w
    ... | ccw h = inj₁ h
    ... | collinear h = inj₂ h
    ... | cw h = ⊥-elim (nn x∈ y∈ z∈ w∈ x≢y T>0 h)

    B-sign : Sign (orient z x w)
    B-sign with orientation z x w
    ... | ccw h = inj₁ h
    ... | collinear h = inj₂ h
    ... | cw h = ⊥-elim (nn z∈ x∈ y∈ w∈ z≢x zxy h)

    A-sign : Sign (orient y z w)
    A-sign with orientation y z w
    ... | ccw h = inj₁ h
    ... | collinear h = inj₂ h
    ... | cw h = ⊥-elim (nn y∈ z∈ x∈ w∈ y≢z yzx h)

    -- two positive orientations give a node
    BC : 0ℚ <ℚ orient z x w → 0ℚ <ℚ orient x y w → ⊥
    BC B C = nn x∈ w∈ z∈ y∈ x≢w
      (subst (0ℚ <ℚ_) (orient-cyclic z x w) B)
      (subst (_<ℚ 0ℚ) (sym (orient-swap′ x y w)) (neg< C))
      where
      x≢w : x ≡ w → ⊥
      x≢w eq = irr (subst (λ t → orient z x t ≡ 0ℚ) eq (orient-same₃ z x)) B

    AC : 0ℚ <ℚ orient y z w → 0ℚ <ℚ orient x y w → ⊥
    AC A C = nn y∈ w∈ x∈ z∈ y≢w
      (subst (0ℚ <ℚ_) (orient-cyclic x y w) C)
      (subst (_<ℚ 0ℚ) (sym (orient-swap′ y z w)) (neg< A))
      where
      y≢w : y ≡ w → ⊥
      y≢w eq = irr (subst (λ t → orient y z t ≡ 0ℚ) eq (orient-same₂ y z)) A

    AB : 0ℚ <ℚ orient y z w → 0ℚ <ℚ orient z x w → ⊥
    AB A B = nn z∈ w∈ y∈ x∈ z≢w
      (subst (0ℚ <ℚ_) (orient-cyclic y z w) A)
      (subst (_<ℚ 0ℚ) (sym (orient-swap′ z x w)) (neg< B))
      where
      z≢w : z ≡ w → ⊥
      z≢w eq = irr (subst (λ t → orient y z t ≡ 0ℚ) eq (orient-same₃ y z)) A

    pin-x : orient z x w ≡ 0ℚ → orient x y w ≡ 0ℚ → w ≡ x
    pin-x = pin x y z w T>0
    pin-y : orient x y w ≡ 0ℚ → orient y z w ≡ 0ℚ → w ≡ y
    pin-y = pin y z x w yzx
    pin-z : orient y z w ≡ 0ℚ → orient z x w ≡ 0ℚ → w ≡ z
    pin-z = pin z x y w zxy

    cases : Sign (orient y z w) → Sign (orient z x w) → Sign (orient x y w) → w ≡ x ⊎ w ≡ y ⊎ w ≡ z
    cases (inj₁ A) (inj₁ B) _ = ⊥-elim (AB A B)
    cases (inj₁ A) _ (inj₁ C) = ⊥-elim (AC A C)
    cases _ (inj₁ B) (inj₁ C) = ⊥-elim (BC B C)
    cases (inj₁ A) (inj₂ B) (inj₂ C) = inj₁ (pin-x B C)
    cases (inj₂ A) (inj₁ B) (inj₂ C) = inj₂ (inj₁ (pin-y C A))
    cases (inj₂ A) (inj₂ B) (inj₁ C) = inj₂ (inj₂ (pin-z A B))
    cases (inj₂ A) (inj₂ B) (inj₂ C) = inj₁ (pin-x B C)

    three : w ≡ x ⊎ w ≡ y ⊎ w ≡ z
    three = cases A-sign B-sign C-sign

-- Decide ∀ x ∈ Z, P x, with a counterexample otherwise.
∀∈ : (Point → Set) → List Point → Set
∀∈ P Z = ∀ {x} → x ∈ Z → P x

dec∀∈ : ∀ {P : Point → Set} → (∀ x → Dec (P x)) → ∀ Z → ∀∈ P Z ⊎ ∃ λ x → x ∈ Z × ¬ P x
dec∀∈ d [] = inj₁ λ ()
dec∀∈ d (y ∷ Z) with d y | dec∀∈ d Z
... | no ¬P | _ = inj₂ (y , here refl , ¬P)
... | yes P | inj₁ f = inj₁ λ { (here refl) → P ; (there m) → f m }
... | yes _ | inj₂ (x , m , n) = inj₂ (x , there m , n)

private
  toDec : ∀ {P : Point → Set} {Z} → ∀∈ P Z ⊎ ∃ (λ x → x ∈ Z × ¬ P x) → Dec (∀∈ P Z)
  toDec (inj₁ f) = yes f
  toDec (inj₂ (x , m , n)) = no λ f → n (f m)

-- A finite list is collinear or contains a non-collinear triple.
collinear-dec : ∀ Z → Collinear Z ⊎ ∃ λ x → ∃ λ y → ∃ λ z → x ∈ Z × y ∈ Z × z ∈ Z × ¬ (orient x y z ≡ 0ℚ)
collinear-dec Z with dec∀∈ {λ x → ∀∈ (λ y → ∀∈ (λ z → orient x y z ≡ 0ℚ) Z) Z}
                       (λ x → toDec (dec∀∈ {λ y → ∀∈ (λ z → orient x y z ≡ 0ℚ) Z}
                                        (λ y → toDec (dec∀∈ (λ z → orient x y z Q.≟ 0ℚ) Z)) Z)) Z
... | inj₁ f = inj₁ (λ x∈ y∈ z∈ → f x∈ y∈ z∈)
... | inj₂ (x , x∈ , n) = inj₂ (go x x∈ n)
  where
  go : ∀ x → x ∈ Z → ¬ ∀∈ (λ y → ∀∈ (λ z → orient x y z ≡ 0ℚ) Z) Z →
       ∃ λ x → ∃ λ y → ∃ λ z → x ∈ Z × y ∈ Z × z ∈ Z × ¬ (orient x y z ≡ 0ℚ)
  go x x∈ n with dec∀∈ {λ y → ∀∈ (λ z → orient x y z ≡ 0ℚ) Z} (λ y → toDec (dec∀∈ (λ z → orient x y z Q.≟ 0ℚ) Z)) Z
  ... | inj₁ f = ⊥-elim (n f)
  ... | inj₂ (y , y∈ , m) with dec∀∈ (λ z → orient x y z Q.≟ 0ℚ) Z
  ...   | inj₁ f = ⊥-elim (m f)
  ...   | inj₂ (z , z∈ , k) = x , y , z , x∈ , y∈ , z∈ , k

-- The three points of a leaf with three points are members of Z.
Triangle : List Point → Set
Triangle Z = ∃ λ x → ∃ λ y → ∃ λ z → x ∈ Z × y ∈ Z × z ∈ Z × (∀ {w} → w ∈ Z → w ≡ x ⊎ w ≡ y ⊎ w ≡ z)

-- A list without an A.9 node is collinear or its points are among three of its members.
leaf-classification⁺ : ∀ Z → NoNode Z → Collinear Z ⊎ Triangle Z
leaf-classification⁺ Z nn with collinear-dec Z
... | inj₁ col = inj₁ col
... | inj₂ (x , y , z , x∈ , y∈ , z∈ , ne) with orientation x y z
...   | collinear h = ⊥-elim (ne h)
...   | ccw h = inj₂ (x , y , z , x∈ , y∈ , z∈ , λ m → Three.three nn x∈ y∈ z∈ h m)
...   | cw h = inj₂ (x , z , y , x∈ , z∈ , y∈ , λ m → Three.three nn x∈ z∈ y∈ (flip h) m)
  where
  flip : orient x y z <ℚ 0ℚ → 0ℚ <ℚ orient x z y
  flip h = subst (0ℚ <ℚ_) (sym (orient-swap′ x y z)) (Q.neg-antimono-< h)

-- A nonempty list without an A.9 node is collinear or has at most three points.
leaf-classification : ∀ {Z x} → x ∈ Z → NoNode Z → Leaf Z
leaf-classification {Z} _ nn with leaf-classification⁺ Z nn
... | inj₁ col = inj₁ col
... | inj₂ (x , y , z , _ , _ , _ , cover) = inj₂ (x , y , z , cover)
