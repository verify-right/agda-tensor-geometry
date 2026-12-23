{-# OPTIONS --safe --without-K #-}
-- Carathéodory's theorem in the rational plane, with an affinely
-- independent support.
--
-- A point of `InHull A x` is a weighted list of points of A.  If the list
-- has four entries, or three collinear ones, the points are affinely
-- dependent (Arithmetic.AffineDependence): a dependence c with Σ cᵢ = 0,
-- Σ cᵢ pᵢ = 0 and some cᵢ ≠ 0.  Moving the weights along c by the ratio-test
-- step t (Arithmetic.RatioTest) keeps them nonnegative, keeps the total mass
-- and the combination, and zeroes one weight, which is then deleted.  Each
-- step shortens the list, so the process ends with a list of at most three
-- entries, three of them only when the points are not collinear.
--
-- `caratheodory` states this for weighted lists; `caratheodory-sub` gives
-- the usual form: x lies in the hull of at most three points of A.
-- Standard: Carathéodory (1911); Rockafellar, Convex Analysis, Thm 17.1.
module Arithmetic.Caratheodory where

open import Arithmetic.AffineDependence
open import Arithmetic.ConvexSplit using (Point; add; scale)
open import Arithmetic.Orientation using (orient)
open import Arithmetic.PlanarHull
open import Arithmetic.RatioTest using (ratio; step)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List; []; _∷_; map; length)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All as All
open import Data.List.Relation.Unary.Any using (Any; here; there)
open import Data.Nat.Base using (ℕ; zero; suc; _≤_; s≤s; z≤n)
import Data.Nat.Properties as N
open import Data.Product.Base using (_×_; _,_; Σ; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _-_; _*_; -_) renaming (_≤_ to _≤ℚ_)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary.Decidable using (yes; no)

------------------------------------------------------------------------
-- Weighted points with a direction coefficient

DItem : Set
DItem = Weighted × ℚ

forget : List DItem → List Weighted
forget = map proj₁

wc : DItem → ℚ × ℚ
wc ((w , _) , c) = w , c

shiftw : ℚ → DItem → Weighted
shiftw t ((w , p) , c) = (w - t * c) , p

csum : List DItem → ℚ
csum [] = 0ℚ
csum (((_ , _) , c) ∷ I) = c + csum I

cpt : List DItem → Point
cpt [] = 0ℚ , 0ℚ
cpt (((_ , p) , c) ∷ I) = add (scale c p) (cpt I)

-- items with coefficient 0
zeroC : List Weighted → List DItem
zeroC [] = []
zeroC (x ∷ ws) = (x , 0ℚ) ∷ zeroC ws

private
  forget-zeroC : ∀ ws → forget (zeroC ws) ≡ ws
  forget-zeroC [] = refl
  forget-zeroC (x ∷ ws) = cong (x ∷_) (forget-zeroC ws)

  csum-zeroC : ∀ ws → csum (zeroC ws) ≡ 0ℚ
  csum-zeroC [] = refl
  csum-zeroC (x ∷ ws) = trans (Q.+-identityˡ _) (csum-zeroC ws)

  cpt-zeroC : ∀ ws → cpt (zeroC ws) ≡ (0ℚ , 0ℚ)
  cpt-zeroC [] = refl
  cpt-zeroC ((w , (p₁ , p₂)) ∷ ws) = trans (cong₂ _,_ (trans (cong (_+ _) (Q.*-zeroˡ p₁)) (Q.+-identityˡ _)) (trans (cong (_+ _) (Q.*-zeroˡ p₂)) (Q.+-identityˡ _))) (cpt-zeroC ws)
    where
    _ = w

  adm-zeroC : ∀ {A} ws → All (Admissible A) ws → All (λ d → Admissible A (proj₁ d)) (zeroC ws)
  adm-zeroC [] [] = []
  adm-zeroC (_ ∷ ws) (a ∷ as) = a ∷ adm-zeroC ws as

------------------------------------------------------------------------
-- Shifting the weights along c

private
  shift-mass : ∀ t I → mass (map (shiftw t) I) + t * csum I ≡ mass (forget I)
  shift-mass t [] = go t
    where
    go : ∀ t → 0ℚ + t * 0ℚ ≡ 0ℚ
    go = solve-∀
  shift-mass t (((w , p) , c) ∷ I) = trans (go w t c (mass (map (shiftw t) I)) (csum I)) (cong (w +_) (shift-mass t I))
    where
    go : ∀ w t c m s → ((w - t * c) + m) + t * (c + s) ≡ w + (m + t * s)
    go = solve-∀

  shift-comb : ∀ t I → add (comb (map (shiftw t) I)) (scale t (cpt I)) ≡ comb (forget I)
  shift-comb t [] = cong₂ _,_ (go t) (go t)
    where
    go : ∀ t → 0ℚ + t * 0ℚ ≡ 0ℚ
    go = solve-∀
  shift-comb t (((w , p) , c) ∷ I) with shift-comb t I
  ... | ih = cong₂ _,_
    (trans (go w t c (proj₁ p) (proj₁ (comb (map (shiftw t) I))) (proj₁ (cpt I))) (cong (w * proj₁ p +_) (cong proj₁ ih)))
    (trans (go w t c (proj₂ p) (proj₂ (comb (map (shiftw t) I))) (proj₂ (cpt I))) (cong (w * proj₂ p +_) (cong proj₂ ih)))
    where
    go : ∀ w t c p X K → ((w - t * c) * p + X) + t * (c * p + K) ≡ w * p + (X + t * K)
    go = solve-∀

  zero-shift : ∀ {a b : ℚ} (t : ℚ) → a + t * 0ℚ ≡ b → a ≡ b
  zero-shift {a} t e = trans (sym (go a t)) e
    where
    go : ∀ a t → a + t * 0ℚ ≡ a
    go = solve-∀

  zero-vec : ∀ (t : ℚ) (x y : Point) → add x (scale t (0ℚ , 0ℚ)) ≡ y → x ≡ y
  zero-vec t (x₁ , x₂) y e = trans (cong₂ _,_ (sym (go x₁ t)) (sym (go x₂ t))) e
    where
    go : ∀ a t → a + t * 0ℚ ≡ a
    go = solve-∀

------------------------------------------------------------------------
-- Deleting a zero weight

private
  rem : ∀ ws → Any (λ x → proj₁ x ≡ 0ℚ) ws →
    Σ (List Weighted) λ ws′ → suc (length ws′) ≡ length ws × mass ws′ ≡ mass ws × comb ws′ ≡ comb ws
      × (∀ {y} → y ∈ ws′ → y ∈ ws)
  rem ((w , p) ∷ ws) (here z) = ws , refl ,
    trans (sym (Q.+-identityˡ (mass ws))) (cong (_+ mass ws) (sym z)) ,
    sym (trans (cong (λ k → add (scale k p) (comb ws)) z) (cong₂ _,_ (lem (proj₁ p) (proj₁ (comb ws))) (lem (proj₂ p) (proj₂ (comb ws))))) ,
    there
    where
    lem : ∀ x y → 0ℚ * x + y ≡ y
    lem = solve-∀
  rem (x@(w , p) ∷ ws) (there a) with rem ws a
  ... | ws′ , l , m , c , sub = x ∷ ws′ , cong suc l , cong (w +_) m , cong (add (scale w p)) c ,
    λ { (here e) → here e ; (there y) → there (sub y) }

------------------------------------------------------------------------
-- One shrinking step

private
  all0 : ∀ {A} I → All (λ d → Admissible A (proj₁ d)) I → All (λ p → 0ℚ ≤ℚ proj₁ p) (map wc I)
  all0 [] [] = []
  all0 (_ ∷ I) ((0≤w , _) ∷ as) = 0≤w ∷ all0 I as

  mkAdm : ∀ {A} t I → All (λ d → Admissible A (proj₁ d)) I → All (λ p → 0ℚ ≤ℚ step t p) (map wc I) →
    All (Admissible A) (map (shiftw t) I)
  mkAdm t [] [] [] = []
  mkAdm t (_ ∷ I) ((_ , m) ∷ as) (ok ∷ oks) = (ok , m) ∷ mkAdm t I as oks

  anyMap : ∀ t I → Any (λ p → step t p ≡ 0ℚ) (map wc I) → Any (λ x → proj₁ x ≡ 0ℚ) (map (shiftw t) I)
  anyMap t [] ()
  anyMap t (_ ∷ I) (here e) = here e
  anyMap t (_ ∷ I) (there a) = there (anyMap t I a)

  len-map : ∀ {B : Set} (f : DItem → B) I → length (map f I) ≡ length I
  len-map f [] = refl
  len-map f (_ ∷ I) = cong suc (len-map f I)

  sum-nonpos : ∀ I → All (λ p → proj₂ p ≤ℚ 0ℚ) (map wc I) → csum I ≤ℚ 0ℚ
  sum-nonpos [] [] = Q.≤-refl
  sum-nonpos (_ ∷ I) (c≤0 ∷ r) = Q.≤-trans (Q.+-mono-≤ c≤0 (sum-nonpos I r)) (Q.≤-reflexive (Q.+-identityˡ 0ℚ))

  -- coefficients all ≤ 0 with sum 0 are all 0
  contra : ∀ I → All (λ p → proj₂ p ≤ℚ 0ℚ) (map wc I) → csum I ≡ 0ℚ → Any (λ d → proj₂ d ≢ 0ℚ) I → ⊥
  contra (((_ , _) , c) ∷ I) (c≤0 ∷ r) s nz with sum-nonpos I r
  ... | s≤0 = go nz
    where
    -- c + s = 0, c ≤ 0, s ≤ 0
    c≡0 : c ≡ 0ℚ
    c≡0 = Q.≤-antisym c≤0 (Q.≤-trans (Q.neg-antimono-≤ s≤0) (Q.≤-reflexive (sym (neg c (csum I) s))))
      where
      neg : ∀ c s → c + s ≡ 0ℚ → c ≡ - s
      neg c s e = trans (sym (back c s)) (trans (cong (_+ - s) e) (Q.+-identityˡ _))
        where
        back : ∀ c s → (c + s) + - s ≡ c
        back = solve-∀
    s≡0 : csum I ≡ 0ℚ
    s≡0 = trans (sym (Q.+-identityˡ (csum I))) (trans (cong (_+ csum I) (sym c≡0)) s)
    go : Any (λ d → proj₂ d ≢ 0ℚ) (((_ , _) , c) ∷ I) → ⊥
    go (here h) = h c≡0
    go (there a) = contra I r s≡0 a

shrink : ∀ {A} I → All (λ d → Admissible A (proj₁ d)) I → csum I ≡ 0ℚ → cpt I ≡ (0ℚ , 0ℚ) →
  Any (λ d → proj₂ d ≢ 0ℚ) I →
  Σ (List Weighted) λ ws → All (Admissible A) ws × suc (length ws) ≡ length I
    × mass ws ≡ mass (forget I) × comb ws ≡ comb (forget I)
shrink {A} I adm cs cp nz with ratio (map wc I) (all0 I adm)
... | inj₁ negs = ⊥-elim (contra I negs cs nz)
... | inj₂ (t , _ , oks , zr) with rem (map (shiftw t) I) (anyMap t I zr)
...   | ws , l , m , c , sub =
  ws , All.tabulate (λ y∈ → All.lookup (mkAdm t I adm oks) (sub y∈)) ,
  trans l (len-map (shiftw t) I) ,
  trans m (zero-shift t (trans (cong (λ z → mass (map (shiftw t) I) + t * z) (sym cs)) (shift-mass t I)) ) ,
  trans c (zero-vec t _ _ (trans (cong (λ z → add (comb (map (shiftw t) I)) (scale t z)) (sym cp)) (shift-comb t I)))

------------------------------------------------------------------------
-- Reduction to at most three affinely independent points

-- Support shapes: up to two points, or three non-collinear points.
Good : List Weighted → Set
Good [] = ⊤
Good (_ ∷ []) = ⊤
Good (_ ∷ _ ∷ []) = ⊤
Good ((_ , p) ∷ (_ , q) ∷ (_ , r) ∷ []) = orient p q r ≢ 0ℚ
Good (_ ∷ _ ∷ _ ∷ _ ∷ _) = ⊥

Reduced : List Point → Point → Set
Reduced A x = Σ (List Weighted) λ ws → All (Admissible A) ws × mass ws ≡ 1ℚ × comb ws ≡ x × Good ws

private
  Same : List Point → List Weighted → ℚ → Point → Set
  Same A ws m x = Σ (List Weighted) λ ws′ → All (Admissible A) ws′ × mass ws′ ≡ m × comb ws′ ≡ x × Good ws′

  -- a shrink step applied to an item list built from ws
  via : ∀ {A ws m x} I → forget I ≡ ws → All (λ d → Admissible A (proj₁ d)) I → csum I ≡ 0ℚ → cpt I ≡ (0ℚ , 0ℚ) →
    Any (λ d → proj₂ d ≢ 0ℚ) I → mass ws ≡ m → comb ws ≡ x →
    Σ (List Weighted) λ ws′ → All (Admissible A) ws′ × suc (length ws′) ≡ length ws × mass ws′ ≡ m × comb ws′ ≡ x
  via {A} {ws} {m} {x} I refl adm cs cp nz em ec with shrink I adm cs cp nz
  ... | ws′ , a , l , m′ , c = ws′ , a , trans l (sym (len-map proj₁ I)) , trans m′ em , trans c ec

  ≤-pred′ : ∀ {k j n} → suc k ≡ j → j ≤ suc n → k ≤ n
  ≤-pred′ refl h = N.≤-pred h

  reduce : ∀ {A} n m x ws → length ws ≤ n → All (Admissible A) ws → mass ws ≡ m → comb ws ≡ x → Same A ws m x
  reduce n m x [] _ [] em ec = [] , [] , em , ec , tt
  reduce n m x (a ∷ []) _ (aa ∷ []) em ec = (a ∷ []) , (aa ∷ []) , em , ec , tt
  reduce n m x (a ∷ b ∷ []) _ (aa ∷ ab ∷ []) em ec = (a ∷ b ∷ []) , (aa ∷ ab ∷ []) , em , ec , tt
  reduce zero m x (_ ∷ _ ∷ _ ∷ _) () _ _ _
  reduce {A} (suc n) m x ws₀@((w₁ , p) ∷ (w₂ , q) ∷ (w₃ , r) ∷ []) le adm@(a₁ ∷ a₂ ∷ a₃ ∷ []) em ec with orient p q r Q.≟ 0ℚ
  ... | no nz = ws₀ , adm , em , ec , nz
  ... | yes col with dep3 p q r col
  ...   | a , b , c , sm , cm , nz with via {A} {ws₀} {m} {x} (((w₁ , p) , a) ∷ ((w₂ , q) , b) ∷ ((w₃ , r) , c) ∷ []) refl
        (a₁ ∷ a₂ ∷ a₃ ∷ []) sm cm (nz3 nz) em ec
    where
    nz3 : (a ≢ 0ℚ ⊎ b ≢ 0ℚ ⊎ c ≢ 0ℚ) → Any (λ d → proj₂ d ≢ 0ℚ) (((w₁ , p) , a) ∷ ((w₂ , q) , b) ∷ ((w₃ , r) , c) ∷ [])
    nz3 (inj₁ h) = here h
    nz3 (inj₂ (inj₁ h)) = there (here h)
    nz3 (inj₂ (inj₂ h)) = there (there (here h))
  ...     | ws′ , a′ , l , m′ , c′ = reduce n m x ws′ (≤-pred′ l le) a′ m′ c′
  reduce {A} (suc n) m x ws₀@((w₁ , p) ∷ (w₂ , q) ∷ (w₃ , r) ∷ (w₄ , s) ∷ rest) le adm@(a₁ ∷ a₂ ∷ a₃ ∷ a₄ ∷ as) em ec
    with dep4 p q r s
  ... | a , b , c , d , sm , cm , nz with via {A} {ws₀} {m} {x}
        (((w₁ , p) , a) ∷ ((w₂ , q) , b) ∷ ((w₃ , r) , c) ∷ ((w₄ , s) , d) ∷ zeroC rest)
        (cong (λ z → (w₁ , p) ∷ (w₂ , q) ∷ (w₃ , r) ∷ (w₄ , s) ∷ z) (forget-zeroC rest))
        (a₁ ∷ a₂ ∷ a₃ ∷ a₄ ∷ adm-zeroC rest as)
        (trans (cong (λ z → a + (b + (c + (d + z)))) (csum-zeroC rest)) sm)
        (trans (cong (λ z → add (scale a p) (add (scale b q) (add (scale c r) (add (scale d s) z)))) (cpt-zeroC rest)) cm)
        (nz4 nz) em ec
    where
    nz4 : (a ≢ 0ℚ ⊎ b ≢ 0ℚ ⊎ c ≢ 0ℚ ⊎ d ≢ 0ℚ) → Any (λ d′ → proj₂ d′ ≢ 0ℚ) (((w₁ , p) , a) ∷ ((w₂ , q) , b) ∷ ((w₃ , r) , c) ∷ ((w₄ , s) , d) ∷ zeroC rest)
    nz4 (inj₁ h) = here h
    nz4 (inj₂ (inj₁ h)) = there (here h)
    nz4 (inj₂ (inj₂ (inj₁ h))) = there (there (here h))
    nz4 (inj₂ (inj₂ (inj₂ h))) = there (there (there (here h)))
  ...   | ws′ , a′ , l , m′ , c′ = reduce n m x ws′ (≤-pred′ l le) a′ m′ c′

-- Carathéodory: a point of the hull of A is a convex combination of at most
-- three points of A, three only if they are not collinear.
caratheodory : ∀ A x → InHull A x → Reduced A x
caratheodory A x (ws , adm , m1 , c) = reduce (length ws) 1ℚ x ws N.≤-refl adm m1 c

-- the points of a weighted list
supp : List Weighted → List Point
supp [] = []
supp ((_ , p) ∷ ws) = p ∷ supp ws

private
  len≤3 : ∀ ws → Good ws → length ws ≤ 3
  len≤3 [] _ = z≤n
  len≤3 (_ ∷ []) _ = s≤s z≤n
  len≤3 (_ ∷ _ ∷ []) _ = s≤s (s≤s z≤n)
  len≤3 (_ ∷ _ ∷ _ ∷ []) _ = s≤s (s≤s (s≤s z≤n))
  len≤3 (_ ∷ _ ∷ _ ∷ _ ∷ _) ()

  sub-points : ∀ {A} ws → All (Admissible A) ws → ∀ {b} → b ∈ supp ws → b ∈ A
  sub-points [] [] ()
  sub-points (_ ∷ ws) ((_ , m) ∷ as) (here refl) = m
  sub-points (_ ∷ ws) (_ ∷ as) (there h) = sub-points ws as h

  weaken : ∀ {B} b ws → All (Admissible B) ws → All (Admissible (b ∷ B)) ws
  weaken b [] [] = []
  weaken b (_ ∷ ws) ((nn , m) ∷ as) = (nn , there m) ∷ weaken b ws as

  self : ∀ {A} ws → All (Admissible A) ws → All (Admissible (supp ws)) ws
  self [] [] = []
  self ((w , p) ∷ ws) ((nn , _) ∷ as) = (nn , here refl) ∷ weaken p ws (self ws as)

  len-proj : ∀ ws → length (supp ws) ≡ length ws
  len-proj [] = refl
  len-proj (_ ∷ ws) = cong suc (len-proj ws)

-- The usual form: x lies in the hull of a sublist B of A of at most three points.
caratheodory-sub : ∀ A x → InHull A x →
  Σ (List Point) λ B → (∀ {b} → b ∈ B → b ∈ A) × length B ≤ 3 × InHull B x
caratheodory-sub A x h with caratheodory A x h
... | ws , adm , m1 , c , good =
  supp ws , sub-points ws adm ,
  subst (_≤ 3) (sym (len-proj ws)) (len≤3 ws good) ,
  ws , self ws adm , m1 , c
