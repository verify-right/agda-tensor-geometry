{-# OPTIONS --safe --without-K #-}
-- Clipping a finite convex hull by a halfspace, by proportional transport.
--
-- Let M be a module over ℚ (a "rational vector space": any dimension),
-- f = ℓ - b an affine form, and V a set of points.  A convex combination of
-- V is a list of weighted points of V (nonnegative weights, total mass 1).
-- Put
--   V₊ = (V ∩ {f ≥ 0}) ∪ { κ·(−f v · u + f u · v) | u, v ∈ V, f u > 0 > f v,
--                           κ·(f u − f v) = 1 }.
-- Then  conv V ∩ {f ≥ 0} = conv V₊,  with explicit weights in both directions.
--
-- Proof of ⊆ ("proportional transport").  Split the weights of x by the sign
-- of f into a zero part Z, a positive part P and a negative part N.  Put
--   a = Σ_P w f(u) ≥ b = Σ_N w (−f v),   α = 1/a   (a > 0).
-- Pair every u ∈ P (weight w) with every v ∈ N (weight w′) and give the
-- crossing of u, v the weight  α w w′ (f u − f v).  Keep u with weight
-- w (1 − α b).  Then the crossing weights times the crossings equal
--   (α w b) · u  +  (α w f u) · (the combination N),
-- so summing over u ∈ P returns  P + N.  No division by f u or f v occurs,
-- there is no recursion over a matching, and a = 0 is a separate branch
-- in which P and N have weight zero.
--
-- The identity is standard in polyhedral computation (clipping the vertex
-- list of a polytope by a halfspace); it is stated here for all rational
-- modules, for any set V of generators, with explicit rational weights in both
-- directions.  The transport argument is a direct proof; no source for this
-- exact formulation has been checked.  Planar precedent: the Sutherland-Hodgman
-- clipping step; for the hull operator see Arithmetic.CutGeometryClipping,
-- which proves the planar case by induction on the hull (a different proof).
module Arithmetic.ConvexClipTransport where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List; []; _∷_; _++_; map)
open import Data.Product.Base using (_×_; _,_; ∃; Σ; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _-_; _*_; -_; _≤_; _<_; 1/_;
  nonNegative; positive)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.Definitions using (Tri; tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; trans; sym; subst; subst₂)

------------------------------------------------------------------------
-- Rational modules and linear forms

record QModule : Set₁ where
  infixr 6 _⊕_
  infixr 7 _⊙_
  field
    P : Set
    𝟎 : P
    _⊕_ : P → P → P
    _⊙_ : ℚ → P → P
    ⊕-assoc : ∀ x y z → (x ⊕ y) ⊕ z ≡ x ⊕ (y ⊕ z)
    ⊕-comm : ∀ x y → x ⊕ y ≡ y ⊕ x
    ⊕-identityˡ : ∀ x → 𝟎 ⊕ x ≡ x
    ⊙-zero : ∀ x → 0ℚ ⊙ x ≡ 𝟎
    ⊙-one : ∀ x → 1ℚ ⊙ x ≡ x
    ⊙-assoc : ∀ s t x → (s * t) ⊙ x ≡ s ⊙ (t ⊙ x)
    ⊙-distribʳ : ∀ s t x → (s + t) ⊙ x ≡ s ⊙ x ⊕ t ⊙ x
    ⊙-distribˡ : ∀ s x y → s ⊙ (x ⊕ y) ≡ s ⊙ x ⊕ s ⊙ y

record Linear (M : QModule) : Set where
  open QModule M
  field
    ℓ : P → ℚ
    ℓ-⊕ : ∀ x y → ℓ (x ⊕ y) ≡ ℓ x + ℓ y
    ℓ-⊙ : ∀ s x → ℓ (s ⊙ x) ≡ s * ℓ x
    ℓ-𝟎 : ℓ 𝟎 ≡ 0ℚ

------------------------------------------------------------------------
-- Rational arithmetic used below

private
  nn+ : ∀ {a b} → 0ℚ ≤ a → 0ℚ ≤ b → 0ℚ ≤ a + b
  nn+ {a} {b} x y = Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityˡ 0ℚ))) (Q.+-mono-≤ x y)

  nn* : ∀ {a b} → 0ℚ ≤ a → 0ℚ ≤ b → 0ℚ ≤ a * b
  nn* {a} {b} x y = Q.nonNegative⁻¹ (a * b) {{Q.nonNeg*nonNeg⇒nonNeg a {{nonNegative x}} b {{nonNegative y}}}}

  neg-pos : ∀ {a} → a < 0ℚ → 0ℚ < - a
  neg-pos = Q.neg-antimono-<

  -- the difference of a positive and a negative number is positive
  gap : ∀ {a b} → 0ℚ < a → b < 0ℚ → 0ℚ < a - b
  gap {a} {b} pa nb = Q.+-mono-≤-< (Q.<⇒≤ pa) (neg-pos nb)

  -- inverse of a positive number
  inv : ∀ {d} → 0ℚ < d → Σ ℚ λ κ → κ * d ≡ 1ℚ × 0ℚ ≤ κ
  inv {d} pd = (1/ d) {{nz}} , Q.*-inverseˡ d {{nz}} ,
    Q.nonNegative⁻¹ ((1/ d) {{nz}}) {{Q.pos⇒nonNeg ((1/ d) {{nz}}) {{Q.1/pos⇒pos d {{positive pd}}}}}}
    where nz = Q.pos⇒nonZero d {{positive pd}}

------------------------------------------------------------------------

module Clip (M : QModule) (L : Linear M) (b : ℚ) where
  open QModule M
  open Linear L

  f : P → ℚ
  f x = ℓ x - b

  ---------------------------------------------------------------------
  -- Vector identities

  swap : ∀ a c d → a ⊕ (c ⊕ d) ≡ c ⊕ (a ⊕ d)
  swap a c d = trans (sym (⊕-assoc a c d)) (trans (cong (_⊕ d) (⊕-comm a c)) (⊕-assoc c a d))

  interchange : ∀ a c d e → (a ⊕ c) ⊕ (d ⊕ e) ≡ (a ⊕ d) ⊕ (c ⊕ e)
  interchange a c d e = trans (⊕-assoc a c (d ⊕ e))
    (trans (cong (a ⊕_) (swap c d e)) (sym (⊕-assoc a d (c ⊕ e))))

  lc : ∀ s t x → s ⊙ x ⊕ t ⊙ x ≡ (s + t) ⊙ x
  lc s t x = sym (⊙-distribʳ s t x)

  ---------------------------------------------------------------------
  -- Weighted points, combinations and sums

  record Item (W : P → Set) : Set where
    constructor item
    field
      w : ℚ
      nn : 0ℚ ≤ w
      pt : P
      mem : W pt
  open Item

  ⟦_⟧ : ∀ {W} → List (Item W) → P
  ⟦ [] ⟧ = 𝟎
  ⟦ i ∷ r ⟧ = w i ⊙ pt i ⊕ ⟦ r ⟧

  mass : ∀ {W} → List (Item W) → ℚ
  mass [] = 0ℚ
  mass (i ∷ r) = w i + mass r

  hsum : ∀ {W} → (P → ℚ) → List (Item W) → ℚ
  hsum h [] = 0ℚ
  hsum h (i ∷ r) = w i * h (pt i) + hsum h r

  -- convex combinations with Σ-witnesses
  Conv : (P → Set) → P → Set
  Conv W x = Σ (List (Item W)) λ ws → mass ws ≡ 1ℚ × ⟦ ws ⟧ ≡ x

  ⟦++⟧ : ∀ {W} (xs ys : List (Item W)) → ⟦ xs ++ ys ⟧ ≡ ⟦ xs ⟧ ⊕ ⟦ ys ⟧
  ⟦++⟧ [] ys = sym (⊕-identityˡ _)
  ⟦++⟧ (i ∷ xs) ys = trans (cong (w i ⊙ pt i ⊕_) (⟦++⟧ xs ys)) (sym (⊕-assoc _ _ _))

  mass++ : ∀ {W} (xs ys : List (Item W)) → mass (xs ++ ys) ≡ mass xs + mass ys
  mass++ [] ys = sym (Q.+-identityˡ _)
  mass++ (i ∷ xs) ys = trans (cong (w i +_) (mass++ xs ys)) (sym (Q.+-assoc (w i) (mass xs) (mass ys)))

  mapItem : ∀ {W W′} → (∀ {p} → W p → W′ p) → Item W → Item W′
  mapItem g (item w nn p m) = item w nn p (g m)

  ⟦map⟧ : ∀ {W W′} (g : ∀ {p} → W p → W′ p) (ws : List (Item W)) → ⟦ map (mapItem {W} {W′} g) ws ⟧ ≡ ⟦ ws ⟧
  ⟦map⟧ g [] = refl
  ⟦map⟧ g (i ∷ ws) = cong (w i ⊙ pt i ⊕_) (⟦map⟧ g ws)

  mass-map : ∀ {W W′} (g : ∀ {p} → W p → W′ p) (ws : List (Item W)) → mass (map (mapItem {W} {W′} g) ws) ≡ mass ws
  mass-map g [] = refl
  mass-map g (i ∷ ws) = cong (w i +_) (mass-map g ws)

  -- ℓ on a combination
  ℓ-comb : ∀ {W} (ws : List (Item W)) → ℓ ⟦ ws ⟧ ≡ hsum ℓ ws
  ℓ-comb [] = ℓ-𝟎
  ℓ-comb (i ∷ ws) = trans (ℓ-⊕ _ _) (cong₂ _+_ (ℓ-⊙ _ _) (ℓ-comb ws))

  hsum-f : ∀ {W} (ws : List (Item W)) → hsum f ws ≡ hsum ℓ ws - b * mass ws
  hsum-f [] = z b
    where z : ∀ b → 0ℚ ≡ 0ℚ - b * 0ℚ
          z = solve-∀
  hsum-f (i ∷ ws) = trans (cong (w i * f (pt i) +_) (hsum-f ws)) (step b (w i) (ℓ (pt i)) (hsum ℓ ws) (mass ws))
    where
    step : ∀ b w l h m → w * (l - b) + (h - b * m) ≡ (w * l + h) - b * (w + m)
    step = solve-∀

  f-comb : ∀ {W} (ws : List (Item W)) → mass ws ≡ 1ℚ → f ⟦ ws ⟧ ≡ hsum f ws
  f-comb ws m1 = trans (cong (_- b) (ℓ-comb ws))
    (trans (cong (λ t → hsum ℓ ws - t) (sym (trans (cong (b *_) m1) (Q.*-identityʳ b))))
      (sym (hsum-f ws)))

  ⊙-𝟎 : ∀ s → s ⊙ 𝟎 ≡ 𝟎
  ⊙-𝟎 s = trans (cong (s ⊙_) (sym (⊙-zero 𝟎))) (trans (sym (⊙-assoc s 0ℚ 𝟎))
    (trans (cong (_⊙ 𝟎) (Q.*-zeroʳ s)) (⊙-zero 𝟎)))

  ---------------------------------------------------------------------
  -- Nonnegative sums

  hsum-nn : ∀ {W h} → (∀ {p} → W p → 0ℚ ≤ h p) → (ws : List (Item W)) → 0ℚ ≤ hsum h ws
  hsum-nn hp [] = Q.≤-refl
  hsum-nn hp (i ∷ ws) = nn+ (nn* (nn i) (hp (mem i))) (hsum-nn hp ws)

  hsum-neg : ∀ {W} (ws : List (Item W)) → hsum (λ p → - f p) ws ≡ - hsum f ws
  hsum-neg [] = refl
  hsum-neg (i ∷ ws) = trans (cong₂ _+_ (neg-mul (w i) (f (pt i))) (hsum-neg ws)) (neg-add (w i * f (pt i)) (hsum f ws))
    where
    neg-mul : ∀ a c → a * (- c) ≡ - (a * c)
    neg-mul = solve-∀
    neg-add : ∀ a c → (- a) + (- c) ≡ - (a + c)
    neg-add = solve-∀

  -- a vanishing positive-height sum has no mass
  vanish : ∀ {W h} → (∀ {p} → W p → 0ℚ < h p) → (ws : List (Item W)) →
    hsum h ws ≡ 0ℚ → ⟦ ws ⟧ ≡ 𝟎 × mass ws ≡ 0ℚ
  vanish hp [] _ = refl , refl
  vanish {h = h} hp (i ∷ ws) e with both-zero t≥0 r≥0 e
    where
    t≥0 = nn* (nn i) (Q.<⇒≤ (hp (mem i)))
    r≥0 = hsum-nn (λ m → Q.<⇒≤ (hp m)) ws
    both-zero : ∀ {a c} → 0ℚ ≤ a → 0ℚ ≤ c → a + c ≡ 0ℚ → a ≡ 0ℚ × c ≡ 0ℚ
    both-zero {a} {c} a≥ c≥ s = Q.≤-antisym (Q.≤-trans (Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityʳ a)))
        (Q.+-monoʳ-≤ a c≥)) (Q.≤-reflexive s)) a≥ ,
      Q.≤-antisym (Q.≤-trans (Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityˡ c))) (Q.+-monoˡ-≤ c a≥))
        (Q.≤-reflexive s)) c≥
  ... | tz , rz with vanish hp ws rz
  ...   | c0 , m0 = trans (cong₂ _⊕_ (trans (cong (_⊙ pt i) w0) (⊙-zero _)) c0) (⊕-identityˡ 𝟎) ,
                    trans (cong₂ _+_ w0 m0) (Q.+-identityˡ 0ℚ)
    where
    w0 : w i ≡ 0ℚ
    w0 with Q.<-cmp 0ℚ (w i)
    ... | tri< p _ _ = ⊥-elim (Q.<-irrefl (sym tz) (pos-mul p (hp (mem i))))
      where pos-mul : ∀ {a c} → 0ℚ < a → 0ℚ < c → 0ℚ < a * c
            pos-mul {a} {c} pa pc = Q.positive⁻¹ (a * c) {{Q.pos*pos⇒pos a {{positive pa}} c {{positive pc}}}}
    ... | tri≈ _ e _ = sym e
    ... | tri> _ _ n = ⊥-elim (Q.≤⇒≯ (nn i) n)

  ---------------------------------------------------------------------
  -- Clipping data

  module Transport (V : P → Set) where
    Pos Neg Zer : P → Set
    Pos p = V p × 0ℚ < f p
    Neg p = V p × f p < 0ℚ
    Zer p = V p × f p ≡ 0ℚ

    -- the point where the segment u v meets f = 0; κ is 1/(f u − f v)
    Cross : P → Set
    Cross x = ∃ λ u → ∃ λ v → V u × V v × 0ℚ < f u × f v < 0ℚ ×
      Σ ℚ λ κ → κ * (f u - f v) ≡ 1ℚ × x ≡ κ ⊙ ((- f v) ⊙ u ⊕ f u ⊙ v)

    V₊ : P → Set
    V₊ x = (V x × 0ℚ ≤ f x) ⊎ Cross x

    -- splitting a combination by the sign of f
    record Split3 (ws : List (Item V)) : Set where
      constructor s3
      field
        Z : List (Item Zer)
        Pp : List (Item Pos)
        Nn : List (Item Neg)
        comb : ⟦ ws ⟧ ≡ ⟦ Z ⟧ ⊕ (⟦ Pp ⟧ ⊕ ⟦ Nn ⟧)
        tot : mass ws ≡ mass Z + (mass Pp + mass Nn)
        fs : hsum f ws ≡ hsum f Pp + hsum f Nn

    private
      ext : ∀ {r} (i : Item V) → Split3 r → Tri (f (pt i) < 0ℚ) (f (pt i) ≡ 0ℚ) (0ℚ < f (pt i)) → Split3 (i ∷ r)
      ext i (s3 Z Pp Nn c t s) (tri< n _ _) = s3 Z Pp (item (w i) (nn i) (pt i) (mem i , n) ∷ Nn)
        (trans (cong (w i ⊙ pt i ⊕_) c) (trans (swap _ _ _) (cong (⟦ Z ⟧ ⊕_) (swap _ _ _))))
        (trans (cong (w i +_) t) (re1 (w i) (mass Z) (mass Pp) (mass Nn)))
        (trans (cong (w i * f (pt i) +_) s) (re2 (w i * f (pt i)) (hsum f Pp) (hsum f Nn)))
        where
        re1 : ∀ a z p n → a + (z + (p + n)) ≡ z + (p + (a + n))
        re1 = solve-∀
        re2 : ∀ a p n → a + (p + n) ≡ p + (a + n)
        re2 = solve-∀
      ext i (s3 Z Pp Nn c t s) (tri≈ _ e _) = s3 (item (w i) (nn i) (pt i) (mem i , e) ∷ Z) Pp Nn
        (trans (cong (w i ⊙ pt i ⊕_) c) (sym (⊕-assoc _ _ _)))
        (trans (cong (w i +_) t) (sym (Q.+-assoc (w i) _ _)))
        (trans (cong (w i * f (pt i) +_) s)
          (trans (cong (_+ (hsum f Pp + hsum f Nn)) (trans (cong (w i *_) e) (Q.*-zeroʳ (w i))))
            (Q.+-identityˡ _)))
      ext i (s3 Z Pp Nn c t s) (tri> _ _ p) = s3 Z (item (w i) (nn i) (pt i) (mem i , p) ∷ Pp) Nn
        (trans (cong (w i ⊙ pt i ⊕_) c) (trans (swap _ _ _) (cong (⟦ Z ⟧ ⊕_) (sym (⊕-assoc _ _ _)))))
        (trans (cong (w i +_) t) (re1 (w i) (mass Z) (mass Pp) (mass Nn)))
        (trans (cong (w i * f (pt i) +_) s) (sym (Q.+-assoc (w i * f (pt i)) _ _)))
        where
        re1 : ∀ a z p n → a + (z + (p + n)) ≡ z + ((a + p) + n)
        re1 = solve-∀

    split-sign : (ws : List (Item V)) → Split3 ws
    split-sign [] = s3 [] [] [] (sym (trans (cong (𝟎 ⊕_) (⊕-identityˡ 𝟎)) (⊕-identityˡ 𝟎))) refl refl
    split-sign (i ∷ r) = ext i (split-sign r) (Q.<-cmp (f (pt i)) 0ℚ)

    ---------------------------------------------------------------------
    -- Transport of one positive point u against the negative part N

    -- the crossing of u with a negative point, weighted β w (f u − f v)
    crossItem : (u : P) → V u → 0ℚ < f u → (β : ℚ) → 0ℚ ≤ β → Item Neg → Item V₊
    crossItem u Vu pu β β≥ n = item (β * w n * (f u - f (pt n)))
      (nn* (nn* β≥ (nn n)) (Q.<⇒≤ dpos)) (κ ⊙ ((- f (pt n)) ⊙ u ⊕ f u ⊙ pt n))
      (inj₂ (u , pt n , Vu , proj₁ (mem n) , pu , proj₂ (mem n) , κ , κd , refl))
      where
      dpos = gap pu (proj₂ (mem n))
      κ = proj₁ (inv dpos)
      κd = proj₁ (proj₂ (inv dpos))

    crossItem-comb : ∀ u Vu pu β β≥ (n : Item Neg) →
      w (crossItem u Vu pu β β≥ n) ⊙ pt (crossItem u Vu pu β β≥ n)
        ≡ (β * w n * (- f (pt n))) ⊙ u ⊕ (β * w n * f u) ⊙ pt n
    crossItem-comb u Vu pu β β≥ n =
      trans (sym (⊙-assoc (β * w n * (f u - f v)) κ A))
      (trans (cong (_⊙ A) (trans (cancel (β * w n) (f u - f v) κ) (trans (cong (β * w n *_) κd) (Q.*-identityʳ (β * w n)))))
      (trans (⊙-distribˡ (β * w n) _ _)
        (cong₂ _⊕_ (sym (⊙-assoc (β * w n) (- f v) u)) (sym (⊙-assoc (β * w n) (f u) v)))))
      where
      v = pt n
      A = (- f v) ⊙ u ⊕ f u ⊙ v
      dpos = gap pu (proj₂ (mem n))
      κ = proj₁ (inv dpos)
      κd = proj₁ (proj₂ (inv dpos))
      cancel : ∀ s d k → s * d * k ≡ s * (k * d)
      cancel = solve-∀

    tail : ∀ u Vu pu β β≥ → List (Item Neg) → List (Item V₊)
    tail u Vu pu β β≥ = map (crossItem u Vu pu β β≥)

    tail-comb : ∀ u Vu pu β β≥ (N : List (Item Neg)) →
      ⟦ tail u Vu pu β β≥ N ⟧ ≡ (β * hsum (λ p → - f p) N) ⊙ u ⊕ (β * f u) ⊙ ⟦ N ⟧
    tail-comb u Vu pu β β≥ [] = trans (sym (⊕-identityˡ 𝟎))
      (cong₂ _⊕_ (sym (trans (cong (_⊙ u) (Q.*-zeroʳ β)) (⊙-zero u))) (sym (⊙-𝟎 (β * f u))))
    tail-comb u Vu pu β β≥ (n ∷ N) =
      trans (cong₂ _⊕_ (crossItem-comb u Vu pu β β≥ n) (tail-comb u Vu pu β β≥ N))
      (trans (interchange ((β * w n * (- f v)) ⊙ u) ((β * w n * f u) ⊙ v) ((β * hN) ⊙ u) ((β * f u) ⊙ ⟦ N ⟧))
      (cong₂ _⊕_ (trans (lc _ _ u) (cong (_⊙ u) (sc1 β (w n) (f v) hN)))
        (trans (cong (_⊕ (β * f u) ⊙ ⟦ N ⟧) (trans (cong (_⊙ v) (sc2 β (w n) (f u))) (⊙-assoc (β * f u) (w n) v)))
          (sym (⊙-distribˡ (β * f u) (w n ⊙ v) ⟦ N ⟧)))))
      where
      v = pt n
      hN = hsum (λ p → - f p) N
      sc1 : ∀ β w fv h → β * w * (- fv) + β * h ≡ β * (w * (- fv) + h)
      sc1 = solve-∀
      sc2 : ∀ β w fu → β * w * fu ≡ (β * fu) * w
      sc2 = solve-∀

    tail-mass : ∀ u Vu pu β β≥ (N : List (Item Neg)) →
      mass (tail u Vu pu β β≥ N) ≡ β * hsum (λ p → - f p) N + β * f u * mass N
    tail-mass u Vu pu β β≥ [] = z β (f u)
      where z : ∀ β fu → 0ℚ ≡ β * 0ℚ + β * fu * 0ℚ
            z = solve-∀
    tail-mass u Vu pu β β≥ (n ∷ N) = trans (cong (β * w n * (f u - f (pt n)) +_) (tail-mass u Vu pu β β≥ N))
      (sc β (w n) (f u) (f (pt n)) (hsum (λ p → - f p) N) (mass N))
      where
      sc : ∀ β w fu fv h m → β * w * (fu - fv) + (β * h + β * fu * m)
           ≡ β * (w * (- fv) + h) + β * fu * (w + m)
      sc = solve-∀

    sub-nn : ∀ {a c} → a ≤ c → 0ℚ ≤ c - a
    sub-nn {a} {c} h = Q.≤-trans (Q.≤-reflexive (sym (Q.+-inverseʳ a))) (Q.+-monoˡ-≤ (- a) h)

    -- All rows: u ∈ P keeps w (1 − α b) and crosses with every v ∈ N.
    module Rows (N : List (Item Neg)) (α : ℚ) (α≥ : 0ℚ ≤ α)
        (cap : α * hsum (λ p → - f p) N ≤ 1ℚ) where
      private hb = hsum (λ p → - f p) N

      keep : Item Pos → Item V₊
      keep i = item (w i - w i * α * hb) nnμ (pt i)
        (inj₁ (proj₁ (mem i) , Q.<⇒≤ (proj₂ (mem i))))
        where
        fac : ∀ w α h → w * (1ℚ - α * h) ≡ w - w * α * h
        fac = solve-∀
        nnμ : 0ℚ ≤ w i - w i * α * hb
        nnμ = subst (0ℚ ≤_) (fac (w i) α hb) (nn* (nn i) (sub-nn cap))

      rowFor : Item Pos → List (Item V₊)
      rowFor i = keep i ∷ tail (pt i) (proj₁ (mem i)) (proj₂ (mem i)) (w i * α) (nn* (nn i) α≥) N

      rows : List (Item Pos) → List (Item V₊)
      rows [] = []
      rows (i ∷ r) = rowFor i ++ rows r

      rows-comb : ∀ Pp → ⟦ rows Pp ⟧ ≡ ⟦ Pp ⟧ ⊕ (α * hsum f Pp) ⊙ ⟦ N ⟧
      rows-comb [] = sym (trans (cong (𝟎 ⊕_) (trans (cong (_⊙ ⟦ N ⟧) (Q.*-zeroʳ α)) (⊙-zero _)))
        (⊕-identityˡ 𝟎))
      rows-comb (i ∷ r) =
        trans (⟦++⟧ (rowFor i) (rows r))
        (trans (cong₂ _⊕_ (cong (μ ⊙ u ⊕_) (tail-comb u Vu pu β β≥ N)) (rows-comb r))
        (trans (cong (_⊕ (⟦ r ⟧ ⊕ S)) (trans (sym (⊕-assoc _ _ _)) (cong (_⊕ T2)
                 (trans (lc μ (β * hb) u) (cong (_⊙ u) (sc0 (w i) α hb))))))
        (trans (interchange (w i ⊙ u) T2 ⟦ r ⟧ S)
        (cong₂ _⊕_ refl (trans (lc (β * f u) (α * hsum f r) ⟦ N ⟧) (cong (_⊙ ⟦ N ⟧) (sc3 (w i) α (f u) (hsum f r))))))))
        where
        u = pt i
        Vu = proj₁ (mem i)
        pu = proj₂ (mem i)
        β = w i * α
        β≥ = nn* (nn i) α≥
        μ = w i - w i * α * hb
        T2 = (β * f u) ⊙ ⟦ N ⟧
        S = (α * hsum f r) ⊙ ⟦ N ⟧
        sc0 : ∀ w α h → (w - w * α * h) + (w * α) * h ≡ w
        sc0 = solve-∀
        sc3 : ∀ w α fu h → (w * α) * fu + α * h ≡ α * (w * fu + h)
        sc3 = solve-∀

      rows-mass : ∀ Pp → mass (rows Pp) ≡ mass Pp + α * hsum f Pp * mass N
      rows-mass [] = sym (trans (cong (0ℚ +_) (cong (_* mass N) (Q.*-zeroʳ α))) (trans (cong (0ℚ +_) (Q.*-zeroˡ (mass N))) (Q.+-identityˡ 0ℚ)))
      rows-mass (i ∷ r) = trans (mass++ (rowFor i) (rows r))
        (trans (cong₂ _+_ (cong (μ +_) (tail-mass u Vu pu β β≥ N)) (rows-mass r))
          (sc (w i) α hb (f u) (hsum f r) (mass N) (mass r)))
        where
        u = pt i
        Vu = proj₁ (mem i)
        pu = proj₂ (mem i)
        β = w i * α
        β≥ = nn* (nn i) α≥
        μ = w i - w i * α * hb
        sc : ∀ w α h fu hr m mr →
          ((w - w * α * h) + (w * α * h + w * α * fu * m)) + (mr + α * hr * m)
          ≡ (w + mr) + α * (w * fu + hr) * m
        sc = solve-∀

    ---------------------------------------------------------------------
    -- The clipped hull contains conv V ∩ {f ≥ 0}

    private
      zeroV₊ : ∀ {p} → Zer p → V₊ p
      zeroV₊ (v , e) = inj₁ (v , Q.≤-reflexive (sym e))

      Out : List (Item Zer) → List (Item Pos) → List (Item Neg) → Set
      Out Z Pp Nn = Σ (List (Item V₊)) λ out →
        mass out ≡ mass Z + (mass Pp + mass Nn) × ⟦ out ⟧ ≡ ⟦ Z ⟧ ⊕ (⟦ Pp ⟧ ⊕ ⟦ Nn ⟧)

      -- a = 0: the positive and negative parts carry no mass
      degenerate : ∀ Z Pp Nn → hsum f Pp ≡ 0ℚ → 0ℚ ≤ hsum f Pp + hsum f Nn → Out Z Pp Nn
      degenerate Z Pp Nn a0 ok = map (mapItem {Zer} {V₊} zeroV₊) Z ,
        trans (mass-map zeroV₊ Z) (sym (trans (cong₂ (λ p n → mass Z + (p + n)) mp mn) (trans (cong (mass Z +_) (Q.+-identityˡ 0ℚ)) (Q.+-identityʳ _)))) ,
        trans (⟦map⟧ zeroV₊ Z) (sym (trans (cong₂ (λ p n → ⟦ Z ⟧ ⊕ (p ⊕ n)) cp cn) (trans (cong (⟦ Z ⟧ ⊕_) (⊕-identityˡ 𝟎)) (trans (⊕-comm _ 𝟎) (⊕-identityˡ _)))))
        where
        pv = vanish (λ m → proj₂ m) Pp a0
        cp = proj₁ pv
        mp = proj₂ pv
        nb≥ : 0ℚ ≤ hsum f Nn
        nb≥ = subst (0ℚ ≤_) (trans (cong (_+ hsum f Nn) a0) (Q.+-identityˡ _)) ok
        nf≤ : hsum (λ p → - f p) Nn ≡ 0ℚ
        nf≤ = Q.≤-antisym
          (subst (_≤ 0ℚ) (sym (hsum-neg Nn)) (Q.neg-antimono-≤ nb≥))
          (hsum-nn (λ m → Q.<⇒≤ (neg-pos (proj₂ m))) Nn)
        nv = vanish (λ m → neg-pos (proj₂ m)) Nn nf≤
        cn = proj₁ nv
        mn = proj₂ nv

      move : ∀ a n → 0ℚ ≤ a + n → - n ≤ a
      move a n h = subst₂ _≤_ (e1 n) (e2 a n) (Q.+-monoˡ-≤ (- n) h)
        where
        e1 : ∀ n → 0ℚ + - n ≡ - n
        e1 = solve-∀
        e2 : ∀ a n → (a + n) + - n ≡ a
        e2 = solve-∀

      -- a > 0: proportional transport with α = 1/a
      proportional : ∀ Z Pp Nn → 0ℚ < hsum f Pp → 0ℚ ≤ hsum f Pp + hsum f Nn → Out Z Pp Nn
      proportional Z Pp Nn 0<a ok = Z′ ++ R ,
        trans (mass++ Z′ R) (cong₂ _+_ (mass-map zeroV₊ Z) rm) ,
        trans (⟦++⟧ Z′ R) (cong₂ _⊕_ (⟦map⟧ zeroV₊ Z) rc)
        where
        a = hsum f Pp
        Z′ = map (mapItem {Zer} {V₊} zeroV₊) Z
        α = proj₁ (inv 0<a)
        αa = proj₁ (proj₂ (inv 0<a))
        α≥ = proj₂ (proj₂ (inv 0<a))
        cap : α * hsum (λ p → - f p) Nn ≤ 1ℚ
        cap = Q.≤-trans (Q.*-monoˡ-≤-nonNeg α {{nonNegative α≥}}
                (subst (_≤ a) (sym (hsum-neg Nn)) (move a (hsum f Nn) ok)))
              (Q.≤-reflexive αa)
        R = Rows.rows Nn α α≥ cap Pp
        rm : mass R ≡ mass Pp + mass Nn
        rm = trans (Rows.rows-mass Nn α α≥ cap Pp)
          (trans (cong (λ k → mass Pp + k * mass Nn) αa) (cong (mass Pp +_) (Q.*-identityˡ _)))
        rc : ⟦ R ⟧ ≡ ⟦ Pp ⟧ ⊕ ⟦ Nn ⟧
        rc = trans (Rows.rows-comb Nn α α≥ cap Pp)
          (cong (⟦ Pp ⟧ ⊕_) (trans (cong (_⊙ ⟦ Nn ⟧) αa) (⊙-one _)))

      transport : ∀ Z Pp Nn → 0ℚ ≤ hsum f Pp + hsum f Nn → Out Z Pp Nn
      transport Z Pp Nn ok with Q.<-cmp 0ℚ (hsum f Pp)
      ... | tri< 0<a _ _ = proportional Z Pp Nn 0<a ok
      ... | tri≈ _ e _ = degenerate Z Pp Nn (sym e) ok
      ... | tri> _ _ n = ⊥-elim (Q.≤⇒≯ (hsum-nn (λ m → Q.<⇒≤ (proj₂ m)) Pp) n)

    -- Σ-witness map for  conv V ∩ {f ≥ 0} ⊆ conv V₊
    clip⊆ : ∀ {x} → Conv V x → 0ℚ ≤ f x → Conv V₊ x
    clip⊆ (ws , m1 , refl) fx = go (split-sign ws)
      where
      go : Split3 ws → Conv V₊ ⟦ ws ⟧
      go (s3 Z Pp Nn comb tot fs) with transport Z Pp Nn
          (subst (0ℚ ≤_) (trans (f-comb ws m1) fs) fx)
      ... | out , om , oc = out , trans om (trans (sym tot) m1) , trans oc (sym comb)

    ---------------------------------------------------------------------
    -- conv V₊ ⊆ conv V ∩ {f ≥ 0}

    private
      inv-nn : ∀ {d κ} → 0ℚ < d → κ * d ≡ 1ℚ → 0ℚ ≤ κ
      inv-nn {d} {κ} pd κd with Q.<-cmp κ 0ℚ
      ... | tri< neg _ _ = ⊥-elim (Q.<-asym (Q.positive⁻¹ 1ℚ) 1<0)
        where 1<0 : 1ℚ < 0ℚ
              1<0 = subst₂ _<_ κd (Q.*-zeroˡ d) (Q.*-monoˡ-<-pos d {{positive pd}} neg)
      ... | tri≈ _ e _ = Q.≤-reflexive (sym e)
      ... | tri> _ _ p = Q.<⇒≤ p

      -- f vanishes at a crossing
      f-cross : ∀ u v κ → κ * (f u - f v) ≡ 1ℚ → f (κ ⊙ ((- f v) ⊙ u ⊕ f u ⊙ v)) ≡ 0ℚ
      f-cross u v κ κd = trans (cong (_- b) (trans (ℓ-⊙ κ _) (cong (κ *_) (trans (ℓ-⊕ _ _)
          (cong₂ _+_ (ℓ-⊙ _ _) (ℓ-⊙ _ _))))))
        (trans (alg κ (ℓ u) (ℓ v) b) (trans (cong (λ k → k * b - b) κd) (fin b)))
        where
        alg : ∀ κ lu lv b → κ * ((- (lv - b)) * lu + (lu - b) * lv) - b ≡ (κ * ((lu - b) - (lv - b))) * b - b
        alg = solve-∀
        fin : ∀ b → 1ℚ * b - b ≡ 0ℚ
        fin = solve-∀

      f-V₊ : ∀ {p} → V₊ p → 0ℚ ≤ f p
      f-V₊ (inj₁ (_ , h)) = h
      f-V₊ (inj₂ (u , v , _ , _ , _ , _ , κ , κd , e)) = Q.≤-reflexive (sym (trans (cong f e) (f-cross u v κ κd)))

      -- a point of V₊ as a combination of two points of V, or itself
      expandItem : Item V₊ → List (Item V)
      expandItem (item w nn p (inj₁ (v , _))) = item w nn p v ∷ []
      expandItem (item w nn p (inj₂ (u , v , Vu , Vv , pu , nv , κ , κd , e))) =
        item (w * κ * (- f v)) (nn* (nn* nn κ≥) (Q.<⇒≤ (neg-pos nv))) u Vu ∷
        item (w * κ * f u) (nn* (nn* nn κ≥) (Q.<⇒≤ pu)) v Vv ∷ []
        where κ≥ = inv-nn (gap pu nv) κd

      ⊕-identityʳ : ∀ x → x ⊕ 𝟎 ≡ x
      ⊕-identityʳ x = trans (⊕-comm x 𝟎) (⊕-identityˡ x)

      expandItem-comb : ∀ i → ⟦ expandItem i ⟧ ≡ w i ⊙ pt i
      expandItem-comb (item w nn p (inj₁ _)) = ⊕-identityʳ _
      expandItem-comb (item w nn p (inj₂ (u , v , Vu , Vv , pu , nv , κ , κd , e))) =
        trans (cong (_ ⊕_) (⊕-identityʳ _))
          (trans (cong₂ _⊕_ (⊙-assoc (w * κ) (- f v) u) (⊙-assoc (w * κ) (f u) v))
            (trans (sym (⊙-distribˡ (w * κ) _ _))
              (trans (⊙-assoc w κ _) (cong (w ⊙_) (sym e)))))

      expandItem-mass : ∀ i → mass (expandItem i) ≡ w i
      expandItem-mass (item w nn p (inj₁ _)) = Q.+-identityʳ w
      expandItem-mass (item w nn p (inj₂ (u , v , Vu , Vv , pu , nv , κ , κd , e))) =
        trans (cong (w * κ * (- f v) +_) (Q.+-identityʳ _)) (trans (sc w κ (f u) (f v)) (trans (cong (w *_) κd) (Q.*-identityʳ w)))
        where
        sc : ∀ w κ fu fv → w * κ * (- fv) + w * κ * fu ≡ w * (κ * (fu - fv))
        sc = solve-∀

      expand : List (Item V₊) → List (Item V)
      expand [] = []
      expand (i ∷ r) = expandItem i ++ expand r

      expand-comb : ∀ ws → ⟦ expand ws ⟧ ≡ ⟦ ws ⟧
      expand-comb [] = refl
      expand-comb (i ∷ r) = trans (⟦++⟧ (expandItem i) (expand r))
        (cong₂ _⊕_ (expandItem-comb i) (expand-comb r))

      expand-mass : ∀ ws → mass (expand ws) ≡ mass ws
      expand-mass [] = refl
      expand-mass (i ∷ r) = trans (mass++ (expandItem i) (expand r))
        (cong₂ _+_ (expandItem-mass i) (expand-mass r))

    -- Σ-witness map for  conv V₊ ⊆ conv V ∩ {f ≥ 0}
    clip⊇ : ∀ {x} → Conv V₊ x → Conv V x × 0ℚ ≤ f x
    clip⊇ (ws , m1 , refl) =
      (expand ws , trans (expand-mass ws) m1 , expand-comb ws) ,
      subst (0ℚ ≤_) (sym (f-comb ws m1)) (hsum-nn f-V₊ ws)

    -- conv V ∩ {f ≥ 0} ⊆ conv V₊ (the converse is clip⊇).
    clip-identity : ∀ {x} → (Conv V x × 0ℚ ≤ f x) → Conv V₊ x
    clip-identity (c , h) = clip⊆ c h
