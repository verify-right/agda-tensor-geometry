{-# OPTIONS --safe --without-K #-}
-- The Garnir belt relation: the signed sum of an alternating function over the splittings of a word.
--
-- A splitting of a list z into a subsequence s of length p and its complement c has the sign (−1)^i, where
-- i is the number of pairs (y before x in z) with x ∈ s and y ∈ c, i.e. the sign of the shuffle that moves s in
-- front of c. `sel p z` lists the signed splittings, and for F(s, c) with values in a commutative ring
--     sh p F z = Σ_{(s,c)} sign(s, c) · F(s, c)                              (`sh`, `sh≈lc`).
-- Results.
--   * `sh-alternating`: if F is alternating in s for fixed c and in c for fixed s, then sh p F is
--     alternating in z. For two adjacent letters x, y the splittings with x, y on the same side change sign by
--     hypothesis; the splittings that separate x and y cancel in pairs.
--   * `alternating-vanish`: an alternating function of words over an alphabet with m letters is zero on words
--     with more than m letters.
--   * `belt`: hence sh p F z = 0 for every word z with more than m letters.
--   * `belt-brackets`: for F(s, c) = ε(u ++ s) · ε(c ++ v), where ε is the sign of a word
--     (`Matrix.Determinant.Sign`),  Σ_{(s,c)} sign(s, c) ε(u ++ s) ε(c ++ v) = 0. `belt-labels` states this for
--     a list z of labels that carry letters.
-- No division is used, so the relation holds over every commutative ring, in every characteristic. The usual
-- proof antisymmetrises over all permutations of z and divides by |s|!·|c|!.
-- References: G. D. James, The Representation Theory of the Symmetric Groups, LNM 682, §7 (Garnir
-- relations); W. Fulton, Young Tableaux, §§7.4, 8.1. `Arithmetic.PluckerExchange.plucker` is the case p = 1
-- for rows of a ring in place of letters.
open import Algebra.Bundles using (CommutativeRing)
module Arithmetic.BeltRelation {r ℓ} (R : CommutativeRing r ℓ) where

open CommutativeRing R hiding (zero)
import Level
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin)
open import Data.List.Base as List using (List; []; _∷_; _++_; length)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All.Properties as AllP
open import Data.List.Properties using (map-++; length-map)
import Data.List.Relation.Unary.All as All
open import Data.Vec.Base as Vec using (Vec; []; _∷_; toList; fromList)
open import Data.Vec.Properties using (toList∘fromList)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Polymorphic.Base using (tt)
open import Data.Empty using (⊥-elim)
import Relation.Binary.PropositionalEquality as P
open import Data.Integer.Base using (+_)

open import Algebra.Alternating R using (Alternating; Adjacent; adjacent-zero; alt-+; alt-scale; alt-cong)
open import Matrix.Determinant.Sign R using (ε; Pr; ε-alternating; sort; sort-alternating; sort-classify; increasing-bound; Increasing)
open import Arithmetic.PluckerExchange R using (sgn)
open import Ring.IntegerSolver R using (solve; _:=_; _:+_; _:*_; :-_; con)

private
  variable
    a b : Level.Level
    X Y : Set a

------------------------------------------------------------------------
-- Formal linear combinations

-- The value Σ c·f(x) of a formal combination of points x with coefficients c.
lc : List (Carrier × X) → (X → Carrier) → Carrier
lc [] f = 0#
lc ((c , x) ∷ l) f = c * f x + lc l f

lc-++ : ∀ (l l′ : List (Carrier × X)) f → lc (l ++ l′) f ≈ lc l f + lc l′ f
lc-++ [] l′ f = sym (+-identityˡ _)
lc-++ ((c , x) ∷ l) l′ f = trans (+-congˡ (lc-++ l l′ f)) (sym (+-assoc _ _ _))

-- Relabel the points by g and multiply the coefficients by k.
relabel : Carrier → (X → Y) → Carrier × X → Carrier × Y
relabel k g (c , x) = k * c , g x

lc-relabel : ∀ k (g : X → Y) l f → lc (List.map (relabel k g) l) f ≈ k * lc l (λ x → f (g x))
lc-relabel k g [] f = sym (zeroʳ k)
lc-relabel k g ((c , x) ∷ l) f = trans (+-congˡ (lc-relabel k g l f))
  (solve 4 (λ k c y t → (k :* c) :* y :+ k :* t := k :* (c :* y :+ t)) refl k c (f (g x)) (lc l (λ x → f (g x))))

-- Combinations of values that agree on the listed points agree.
lc-cong : ∀ {l : List (Carrier × X)} {f g} → All (λ t → f (proj₂ t) ≈ g (proj₂ t)) l → lc l f ≈ lc l g
lc-cong [] = refl
lc-cong (e ∷ es) = +-cong (*-congˡ e) (lc-cong es)

lc-*ʳ : ∀ (l : List (Carrier × X)) f k → lc l (λ x → f x * k) ≈ lc l f * k
lc-*ʳ [] f k = sym (zeroˡ k)
lc-*ʳ ((c , x) ∷ l) f k = trans (+-cong (sym (*-assoc _ _ _)) (lc-*ʳ l f k)) (sym (distribʳ k _ _))

-- Substitute a combination for every point.
bind : List (Carrier × X) → (X → List (Carrier × Y)) → List (Carrier × Y)
bind [] h = []
bind ((c , x) ∷ l) h = List.map (relabel c (λ y → y)) (h x) ++ bind l h

lc-bind : ∀ (l : List (Carrier × X)) (h : X → List (Carrier × Y)) f → lc (bind l h) f ≈ lc l (λ x → lc (h x) f)
lc-bind [] h f = refl
lc-bind ((c , x) ∷ l) h f = trans (lc-++ (List.map (relabel c (λ y → y)) (h x)) (bind l h) f)
  (+-cong (lc-relabel c (λ y → y) (h x) f) (lc-bind l h f))

-- P holds at every point of the combination.
Points : ∀ {a p} {X : Set a} → (X → Set p) → List (Carrier × X) → Set _
Points P = All (λ t → P (proj₂ t))

points-relabel : ∀ {p} {P : Y → Set p} k (g : X → Y) {l} → Points (λ x → P (g x)) l → Points P (List.map (relabel k g) l)
points-relabel k g = AllP.map⁺

points-bind : ∀ {p} {P : Y → Set p} (l : List (Carrier × X)) (h : X → List (Carrier × Y)) →
  Points (λ x → Points P (h x)) l → Points P (bind l h)
points-bind [] h [] = []
points-bind ((c , x) ∷ l) h (q ∷ qs) = AllP.++⁺ (points-relabel c (λ y → y) q) (points-bind l h qs)

------------------------------------------------------------------------
-- Signed splittings

consˡ consʳ : X → List X × List X → List X × List X
consˡ x (s , c) = x ∷ s , c
consʳ x (s , c) = s , x ∷ c

-- All splittings of z into a subsequence of length p and its complement.
sel : ℕ → List X → List (Carrier × List X × List X)
sel zero z = (1# , [] , z) ∷ []
sel (suc p) [] = []
sel (suc p) (x ∷ z) = List.map (relabel 1# (consˡ x)) (sel p z) ++ List.map (relabel (sgn (suc p)) (consʳ x)) (sel (suc p) z)

-- The signed sum, by the same recursion.
sh : ℕ → (List X → List X → Carrier) → List X → Carrier
sh zero F z = F [] z
sh (suc p) F [] = 0#
sh (suc p) F (x ∷ z) = sh p (λ s → F (x ∷ s)) z + sgn (suc p) * sh (suc p) (λ s c → F s (x ∷ c)) z

sh≈lc : ∀ p (F : List X → List X → Carrier) z → sh p F z ≈ lc (sel p z) (λ t → F (proj₁ t) (proj₂ t))
sh≈lc zero F z = solve 1 (λ x → x := con (+ 1) :* x :+ con (+ 0)) refl _
sh≈lc (suc p) F [] = refl
sh≈lc (suc p) F (x ∷ z) = sym (trans (lc-++ (List.map (relabel 1# (consˡ x)) (sel p z)) _ _)
  (+-cong (trans (lc-relabel 1# (consˡ x) (sel p z) _) (trans (*-identityˡ _) (sym (sh≈lc p (λ s → F (x ∷ s)) z))))
          (trans (lc-relabel (sgn (suc p)) (consʳ x) (sel (suc p) z) _)
                 (*-congˡ (sym (sh≈lc (suc p) (λ s c → F s (x ∷ c)) z))))))

sh-map : ∀ p (g : X → Y) (F : List Y → List Y → Carrier) z →
  sh p F (List.map g z) ≈ sh p (λ s c → F (List.map g s) (List.map g c)) z
sh-map zero g F z = refl
sh-map (suc p) g F [] = refl
sh-map (suc p) g F (x ∷ z) = +-cong (sh-map p g (λ s → F (g x ∷ s)) z) (*-congˡ (sh-map (suc p) g (λ s c → F s (g x ∷ c)) z))

private
  sh-neg : ∀ p {F G : List X → List X → Carrier} → (∀ s c → F s c ≈ - G s c) → ∀ z → sh p F z ≈ - sh p G z
  sh-neg zero e z = e [] z
  sh-neg (suc p) e [] = solve 0 (con (+ 0) := :- con (+ 0)) refl
  sh-neg (suc p) e (x ∷ z) = trans (+-cong (sh-neg p (λ s → e (x ∷ s)) z) (*-congˡ (sh-neg (suc p) (λ s c → e s (x ∷ c)) z)))
    (solve 3 (λ k t u → :- t :+ k :* (:- u) := :- (t :+ k :* u)) refl _ _ _)

  sh-zero : ∀ p {F : List X → List X → Carrier} → (∀ s c → F s c ≈ 0#) → ∀ z → sh p F z ≈ 0#
  sh-zero zero e z = e [] z
  sh-zero (suc p) e [] = refl
  sh-zero (suc p) e (x ∷ z) = trans (+-cong (sh-zero p (λ s → e (x ∷ s)) z) (*-congˡ (sh-zero (suc p) (λ s c → e s (x ∷ c)) z)))
    (trans (+-identityˡ _) (zeroʳ _))

------------------------------------------------------------------------
-- Alternating functions of lists

-- G is alternating on the words of every length.
record AltL {a} {X : Set a} (G : List X → Carrier) : Set (a Level.⊔ ℓ) where
  constructor altl
  field
    at : ∀ d → Alternating {X = X} {d = d} (λ v → G (toList v))
open AltL

module _ {a} {X : Set a} {G : List X → Carrier} (alt : AltL G) where

  altL-tail : ∀ x → AltL (λ s → G (x ∷ s))
  altL-tail x = altl (λ d → proj₂ (at alt (suc d)) x)

  altL-swap : ∀ x y c → G (x ∷ y ∷ c) ≈ - G (y ∷ x ∷ c)
  altL-swap x y c = P.subst (λ l → G (x ∷ y ∷ l) ≈ - G (y ∷ x ∷ l)) (toList∘fromList c)
    (proj₁ (proj₁ (at alt (suc (suc (length c))))) x y (fromList c))

  altL-same : ∀ x c → G (x ∷ x ∷ c) ≈ 0#
  altL-same x c = P.subst (λ l → G (x ∷ x ∷ l) ≈ 0#) (toList∘fromList c)
    (proj₂ (proj₁ (at alt (suc (suc (length c))))) x (fromList c))

-- Fixing a prefix or a suffix keeps a function alternating.
altL-prefix : ∀ {G : List X → Carrier} (u : List X) → AltL G → AltL (λ s → G (u ++ s))
altL-prefix [] alt = alt
altL-prefix (x ∷ u) alt = altL-prefix u (altL-tail alt x)

altL-suffix : ∀ {G : List X → Carrier} (v : List X) → AltL G → AltL (λ c → G (c ++ v))
altL-suffix {X = X} v alt = altl (go alt)
  where
  go : ∀ {G : List X → Carrier} → AltL G → ∀ d → Alternating {X = X} {d = d} (λ c → G (toList c ++ v))
  go alt zero = tt
  go alt (suc zero) = tt , λ _ → tt
  go alt (suc (suc d)) =
    ((λ x y w → altL-swap alt x y (toList w ++ v)) , (λ x w → altL-same alt x (toList w ++ v)))
    , λ x → go (altL-tail alt x) (suc d)

------------------------------------------------------------------------
-- The signed sum over splittings is alternating

-- F is alternating in each argument.
record BiAlt {a} {X : Set a} (F : List X → List X → Carrier) : Set (a Level.⊔ ℓ) where
  constructor bialt
  field
    left  : ∀ c → AltL (λ s → F s c)
    right : ∀ s → AltL (F s)
open BiAlt

private
  biˡ : ∀ {F : List X → List X → Carrier} → BiAlt F → ∀ x → BiAlt (λ s → F (x ∷ s))
  biˡ h x = bialt (λ c → altL-tail (left h c) x) (λ s → right h (x ∷ s))

  biʳ : ∀ {F : List X → List X → Carrier} → BiAlt F → ∀ x → BiAlt (λ s c → F s (x ∷ c))
  biʳ h x = bialt (λ c → left h (x ∷ c)) (λ s → altL-tail (right h s) x)

  sh-swap : ∀ p {F : List X → List X → Carrier} → BiAlt F → ∀ x y z → sh p F (x ∷ y ∷ z) ≈ - sh p F (y ∷ x ∷ z)
  sh-swap zero h x y z = altL-swap (right h []) x y z
  sh-swap (suc zero) h x y z = trans (+-congˡ (*-congˡ (+-congˡ (*-congˡ (sh-neg 1 (λ s c → altL-swap (right h s) x y c) z)))))
    (solve 3 (λ s t q → s :+ (:- con (+ 1)) :* (t :+ (:- con (+ 1)) :* (:- q))
                     := :- (t :+ (:- con (+ 1)) :* (s :+ (:- con (+ 1)) :* q))) refl _ _ _)
  sh-swap (suc (suc p)) h x y z =
    trans (+-cong (+-congʳ (sh-neg p (λ s c → altL-swap (left h c) x y s) z))
                  (*-congˡ (+-congˡ (*-congˡ (sh-neg (suc (suc p)) (λ s c → altL-swap (right h s) x y c) z)))))
    (solve 5 (λ g l s t q → (:- l :+ g :* s) :+ (:- g) :* (t :+ (:- g) :* (:- q))
                         := :- ((l :+ g :* t) :+ (:- g) :* (s :+ (:- g) :* q))) refl (sgn (suc p)) _ _ _ _)

  sh-same : ∀ p {F : List X → List X → Carrier} → BiAlt F → ∀ x z → sh p F (x ∷ x ∷ z) ≈ 0#
  sh-same zero h x z = altL-same (right h []) x z
  sh-same (suc zero) h x z = trans (+-congˡ (*-congˡ (+-congˡ (*-congˡ (sh-zero 1 (λ s c → altL-same (right h s) x c) z)))))
    (solve 1 (λ s → s :+ (:- con (+ 1)) :* (s :+ (:- con (+ 1)) :* con (+ 0)) := con (+ 0)) refl _)
  sh-same (suc (suc p)) h x z =
    trans (+-cong (+-congʳ (sh-zero p (λ s c → altL-same (left h c) x s) z))
                  (*-congˡ (+-congˡ (*-congˡ (sh-zero (suc (suc p)) (λ s c → altL-same (right h s) x c) z)))))
    (solve 2 (λ g s → (con (+ 0) :+ g :* s) :+ (:- g) :* (s :+ (:- g) :* con (+ 0)) := con (+ 0)) refl (sgn (suc p)) _)

sh-alternating : ∀ p {F : List X → List X → Carrier} → BiAlt F → AltL (sh p F)
sh-alternating {X = X} p h = altl (go p h)
  where
  go : ∀ p {F : List X → List X → Carrier} → BiAlt F → ∀ d → Alternating {X = X} {d = d} (λ v → sh p F (toList v))
  go zero h d = at (right h []) d
  go (suc p) h zero = tt
  go (suc p) h (suc zero) = tt , λ _ → tt
  go (suc p) h (suc (suc d)) =
    ((λ x y v → sh-swap (suc p) h x y (toList v)) , (λ x v → sh-same (suc p) h x (toList v)))
    , λ x → alt-+ (go p (biˡ h x) (suc d)) (alt-scale (sgn (suc p)) (go (suc p) (biʳ h x) (suc d)))

------------------------------------------------------------------------
-- Words longer than the alphabet

alternating-vanish : ∀ {m d} {G : Vec (Fin m) d → Carrier} → Alternating G → m ℕ.< d → ∀ v → G v ≈ 0#
alternating-vanish {m} {d} {G} alt m<d v = trans (sort-alternating alt v) (trans (*-congˡ (sorted (sort-classify v))) (zeroʳ _))
  where
  sorted : Increasing 0 (sort v) ⊎ Adjacent (sort v) → G (sort v) ≈ 0#
  sorted (inj₁ inc) = ⊥-elim (NP.<⇒≱ m<d (increasing-bound (sort v) inc))
  sorted (inj₂ adj) = adjacent-zero alt adj

belt : ∀ {m} p {F : List (Fin m) → List (Fin m) → Carrier} → BiAlt F → ∀ z → m ℕ.< length z → sh p F z ≈ 0#
belt p {F} h z m<z = P.subst (λ l → sh p F l ≈ 0#) (toList∘fromList z)
  (alternating-vanish (at (sh-alternating p h) (length z)) m<z (fromList z))

------------------------------------------------------------------------
-- Brackets of letters

-- The sign of a list of letters.
br : ∀ {m} → List (Fin m) → Carrier
br u = ε (fromList u)

private
  Pr-toList : ∀ {m d} x (v : Vec (Fin m) d) → Pr x (fromList (toList v)) P.≡ Pr x v
  Pr-toList x [] = P.refl
  Pr-toList x (y ∷ v) = P.cong (_ *_) (Pr-toList x v)

  br-toList : ∀ {m d} (v : Vec (Fin m) d) → br (toList v) P.≡ ε v
  br-toList [] = P.refl
  br-toList (x ∷ v) = P.cong₂ _*_ (Pr-toList x v) (br-toList v)

br-alternating : ∀ {m} → AltL (br {m})
br-alternating = altl λ d → alt-cong (λ v → reflexive (P.sym (br-toList v))) (ε-alternating d)

brackets-bialt : ∀ {m} (u v : List (Fin m)) → BiAlt (λ s c → br (u ++ s) * br (c ++ v))
brackets-bialt u v = bialt
  (λ c → altl λ d → alt-cong (λ s → *-comm _ _) (alt-scale (br (c ++ v)) (at (altL-prefix u br-alternating) d)))
  (λ s → altl λ d → alt-scale (br (u ++ s)) (at (altL-suffix v br-alternating) d))

-- Σ sign(s, c) ε(u ++ s) ε(c ++ v) = 0 over the splittings of a word z longer than the alphabet.
belt-brackets : ∀ {m} p (u v z : List (Fin m)) → m ℕ.< length z →
  lc (sel p z) (λ t → br (u ++ proj₁ t) * br (proj₂ t ++ v)) ≈ 0#
belt-brackets p u v z m<z = trans (sym (sh≈lc p (λ s c → br (u ++ s) * br (c ++ v)) z)) (belt p (brackets-bialt u v) z m<z)

-- The same for a word z of labels that carry the letters g(x).
belt-labels : ∀ {a m} {X : Set a} (g : X → Fin m) p (u v z : List X) → m ℕ.< length z →
  lc (sel p z) (λ t → br (List.map g (u ++ proj₁ t)) * br (List.map g (proj₂ t ++ v))) ≈ 0#
belt-labels {m = m} g p u v z m<z =
  trans (lc-cong (All.universal (λ t → reflexive (P.cong₂ (λ x y → br x * br y)
          (map-++ g u (proj₁ (proj₂ t))) (map-++ g (proj₂ (proj₂ t)) v))) (sel p z)))
  (trans (sym (sh≈lc p (λ s c → F (List.map g s) (List.map g c)) z))
  (trans (sym (sh-map p g F z))
         (belt p (brackets-bialt (List.map g u) (List.map g v)) (List.map g z) (P.subst (m ℕ.<_) (P.sym (length-map g z)) m<z))))
  where
  F : List (Fin m) → List (Fin m) → Carrier
  F s c = br (List.map g u ++ s) * br (c ++ List.map g v)
