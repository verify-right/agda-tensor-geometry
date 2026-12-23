{-# OPTIONS --safe --without-K #-}
-- A closed angle-sorted window is the edge list of a polygon, up to rotation.
--
-- Let u be a direction with ⟨u,u⟩ > 0, D a falling list (⟨u,·⟩ ≤ 0), M a block of
-- edges parallel to the cut line and U a rising list. Write W = D ++ M ++ U.
-- Suppose D and U are pairwise `Sorted` and ordered on the edges parallel to the
-- cut line (`DOrd`, `UOrd` of Arithmetic.ClipZeroOrder), D precedes M and M
-- precedes U in the sorted order, and every edge is nonzero. Then the upper edges
-- of W form one cyclic arc and so do the lower edges:
--
--   pattern A (u₁ > 0 or u₁ = 0, u₂ < 0, M lower)
--       W = Du ++ (Dl ++ M ++ Ul) ++ Uu,
--   pattern B (u₁ < 0 or u₁ = 0, u₂ > 0, M upper)
--       W = Dl ++ (Du ++ M ++ Uu) ++ Ul,
--
-- with Du, Uu upper and Dl, Ul lower. In pattern A the upper edges Uu ++ Du and
-- the lower edges Dl ++ M ++ Ul are each `Sorted`.
--
-- Theorem `window-polygon`. If W is closed, there are a polygon Q (Arithmetic.
-- ProjectionChain) and lists c, d with edges Q ≡ c ++ d and W ≡ d ++ c.
--
-- Proof. The order facts of Arithmetic.ClipArcsArith split D and U at the
-- change of kind (`split2`); the cross terms between the blocks come from the
-- same module. Pattern B is pattern A for −u and the negated edges.
module Arithmetic.ClipArcs where

open import Arithmetic.ClipArcsArith
open import Arithmetic.ClipZeroOrder using (vd; Lower; UOrd; DOrd)
open import Arithmetic.PolygonPerimeter using (sumV; sumV-++)
open import Arithmetic.ConvexSplit using (add)
open import Arithmetic.ProjectionChain using (Vec; Upper; Sorted; dot; cross; neg; Polygon; edges; up; lo; vecSum)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List; []; _∷_; _++_; map)
open import Data.List.Properties using (++-assoc; map-++; map-∘; map-id-local)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All as All
import Data.List.Relation.Unary.All.Properties as All
open import Data.List.Relation.Unary.AllPairs using (AllPairs; []; _∷_)
import Data.List.Relation.Unary.AllPairs as AP
import Data.List.Relation.Unary.AllPairs.Properties as AP
open import Data.Product.Base using (_×_; _,_; ∃; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; _+_; _-_; _*_; -_; _≤_; _<_)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Function.Base using (_on_; _∘_)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)

------------------------------------------------------------------------
-- Cyclic arcs

-- The upper edges wrap around: W = a ++ b ++ e with a, e upper and b lower.
WrapU : List Vec → Set
WrapU W = ∃ λ a → ∃ λ b → ∃ λ e → W ≡ a ++ b ++ e × All Upper a × All Lower b × All Upper e ×
  AllPairs Sorted (e ++ a) × AllPairs Sorted b

-- The lower edges wrap around.
WrapL : List Vec → Set
WrapL W = ∃ λ a → ∃ λ b → ∃ λ e → W ≡ a ++ b ++ e × All Lower a × All Upper b × All Lower e ×
  AllPairs Sorted b × AllPairs Sorted (e ++ a)

private
  -- Splitting a list at the change from P to Q, when Q is never followed by P.
  split2 : ∀ {P Q : Vec → Set} E → All (λ e → P e ⊎ Q e) E → AllPairs (λ x y → Q x → P y → ⊥) E →
    ∃ λ A → ∃ λ B → E ≡ A ++ B × All P A × All Q B
  split2 [] [] [] = [] , [] , refl , [] , []
  split2 (x ∷ xs) (inj₁ px ∷ cs) (_ ∷ ap) with split2 xs cs ap
  ... | A , B , eq , hA , hB = x ∷ A , B , cong (x ∷_) eq , px ∷ hA , hB
  split2 {P} {Q} (x ∷ xs) (inj₂ qx ∷ cs) (h ∷ ap) = [] , x ∷ xs , refl , [] , qx ∷ rest
    where
    rest : All Q xs
    rest = All.zipWith {P = λ y → Q x → P y → ⊥} {Q = λ y → P y ⊎ Q y} {R = Q}
      (λ { (hy , inj₁ py) → ⊥-elim (hy qx py) ; (_ , inj₂ qy) → qy }) (h , cs)

  zip3 : ∀ {A B C D : Vec → Set} {xs} → (∀ {y} → A y → B y → C y → D y) → All A xs → All B xs → All C xs → All D xs
  zip3 f [] [] [] = []
  zip3 f (a ∷ as) (b ∷ bs) (c ∷ cs) = f a b c ∷ zip3 f as bs cs

  all-zip : ∀ {P Q : Vec → Set} {E} → All P E → All Q E → All (λ e → P e × Q e) E
  all-zip [] [] = []
  all-zip (p ∷ ps) (q ∷ qs) = (p , q) ∷ all-zip ps qs

  -- A pair relation from a property of both elements and two pair relations.
  ap-with : ∀ {P : Vec → Set} {R₁ R₂ S : Vec → Vec → Set} {E} →
    (∀ {x y} → P x → P y → R₁ x y → R₂ x y → S x y) →
    All P E → AllPairs R₁ E → AllPairs R₂ E → AllPairs S E
  ap-with f [] [] [] = []
  ap-with f (px ∷ ps) (r₁ ∷ a₁) (r₂ ∷ a₂) = zip3 (λ py s₁ s₂ → f px py s₁ s₂) ps r₁ r₂ ∷ ap-with f ps a₁ a₂

  ap-split : ∀ {R : Vec → Vec → Set} (xs ys : List Vec) → AllPairs R (xs ++ ys) → AllPairs R xs × AllPairs R ys
  ap-split [] ys h = [] , h
  ap-split (x ∷ xs) ys (px ∷ h) with ap-split xs ys h
  ... | a , b = All.++⁻ˡ xs px ∷ a , b

  -- All pairs across two blocks.
  cross-all : ∀ {P Q : Vec → Set} {R : Vec → Vec → Set} {XS YS} →
    (∀ {x y} → P x → Q y → R x y) → All P XS → All Q YS → All (λ x → All (R x) YS) XS
  cross-all f [] _ = []
  cross-all f (px ∷ pxs) pys = All.map (f px) pys ∷ cross-all f pxs pys

  rearr₃ : ∀ (a b c d e : List Vec) → (a ++ b) ++ c ++ (d ++ e) ≡ a ++ (b ++ c ++ d) ++ e
  rearr₃ a b c d e = trans (++-assoc a b (c ++ d ++ e))
    (cong (a ++_) (trans (cong (b ++_) (sym (++-assoc c d e))) (sym (++-assoc b (c ++ d) e))))

------------------------------------------------------------------------
-- Pattern A


noLU-ap : ∀ {u} → PA u → 0ℚ < dot u u → ∀ {D} → All (λ e → dot u e ≤ 0ℚ) D → AllPairs Sorted D → AllPairs (DOrd u) D →
  AllPairs (λ x y → Lower x → Upper y → ⊥) D
noLU-ap {u} pa 0<n = ap-with {P = λ e → dot u e ≤ 0ℚ} {R₁ = Sorted} {R₂ = DOrd u} {S = λ x y → Lower x → Upper y → ⊥}
  (λ {x y} gx gy s d lx uy → no-lu-fall pa 0<n uy lx gy gx s d)

noUL-ap : ∀ {u} → PA u → 0ℚ < dot u u → ∀ {U} → All (λ e → 0ℚ ≤ dot u e) U → AllPairs Sorted U → AllPairs (UOrd u) U →
  AllPairs (λ x y → Upper x → Lower y → ⊥) U
noUL-ap {u} pa 0<n = ap-with {P = λ e → 0ℚ ≤ dot u e} {R₁ = Sorted} {R₂ = UOrd u} {S = λ x y → Upper x → Lower y → ⊥}
  (λ {x y} gx gy s d ux ly → no-ul-rise pa 0<n ux ly gx gy s d)

Split : (P Q : Vec → Set) → List Vec → Set
Split P Q E = ∃ λ A → ∃ λ B → E ≡ A ++ B × All P A × All Q B

-- The assembly of pattern A from the two splits.
core-A : ∀ {u} → PA u → ∀ {D M U} → Split Upper Lower D → Split Lower Upper U →
  All (λ e → dot u e ≤ 0ℚ) D → All (λ e → 0ℚ ≤ dot u e) U →
  AllPairs Sorted D → AllPairs Sorted U →
  All Lower M → AllPairs Sorted M →
  All (λ x → All (Sorted x) M) D → All (λ m → All (Sorted m) U) M →
  WrapU (D ++ M ++ U)
core-A {u} pa {M = M} (Du , Dl , refl , uDu , lDl) (Ul , Uu , refl , lUl , uUu) fD rU sD sU lM sM dM mU =
  Du , Dl ++ M ++ Ul , Uu , rearr₃ Du Dl M Ul Uu , uDu , lB , uUu , sUp , sLo
  where
  fDD : All (λ e → dot u e ≤ 0ℚ) Du × All (λ e → dot u e ≤ 0ℚ) Dl
  fDD = All.++⁻ Du fD
  rUU : All (λ e → 0ℚ ≤ dot u e) Ul × All (λ e → 0ℚ ≤ dot u e) Uu
  rUU = All.++⁻ Ul rU
  sDD : AllPairs Sorted Du × AllPairs Sorted Dl
  sDD = ap-split {R = Sorted} Du Dl sD
  sUU : AllPairs Sorted Ul × AllPairs Sorted Uu
  sUU = ap-split {R = Sorted} Ul Uu sU
  dMl : All (λ x → All (Sorted x) M) Dl
  dMl = proj₂ (All.++⁻ Du dM)
  mUl : All (λ m → All (Sorted m) Ul) M
  mUl = All.map (λ {m} h → proj₁ (All.++⁻ Ul h)) mU
  lB : All Lower (Dl ++ M ++ Ul)
  lB = All.++⁺ lDl (All.++⁺ lM lUl)
  crossUD : All (λ y → All (Sorted y) Du) Uu
  crossUD = cross-all {P = λ e → Upper e × (0ℚ ≤ dot u e)} {Q = λ e → Upper e × (dot u e ≤ 0ℚ)} {R = Sorted}
    (λ {y x} p q → rise-fall-up pa (proj₁ p) (proj₂ p) (proj₁ q) (proj₂ q))
    (all-zip uUu (proj₂ rUU)) (all-zip uDu (proj₁ fDD))
  crossDlUl : All (λ x → All (Sorted x) Ul) Dl
  crossDlUl = cross-all {P = λ e → Lower e × (dot u e ≤ 0ℚ)} {Q = λ e → Lower e × (0ℚ ≤ dot u e)} {R = Sorted}
    (λ {x y} p q → fall-rise-lo pa (proj₁ p) (proj₂ p) (proj₁ q) (proj₂ q))
    (all-zip lDl (proj₂ fDD)) (all-zip lUl (proj₁ rUU))
  crossDlMUl : All (λ x → All (Sorted x) (M ++ Ul)) Dl
  crossDlMUl = All.zipWith {P = λ x → All (Sorted x) M} {Q = λ x → All (Sorted x) Ul} {R = λ x → All (Sorted x) (M ++ Ul)}
    (λ p → All.++⁺ (proj₁ p) (proj₂ p)) (dMl , crossDlUl)
  sUp : AllPairs Sorted (Uu ++ Du)
  sUp = AP.++⁺ (proj₂ sUU) (proj₁ sDD) crossUD
  sLo : AllPairs Sorted (Dl ++ M ++ Ul)
  sLo = AP.++⁺ (proj₂ sDD) (AP.++⁺ sM (proj₁ sUU) mUl) crossDlMUl

arcs-A : ∀ {u} → PA u → 0ℚ < dot u u → ∀ {D M U} →
  All (λ e → dot u e ≤ 0ℚ) D → All (λ e → 0ℚ ≤ dot u e) U →
  All (λ e → Upper e ⊎ Lower e) D → All (λ e → Upper e ⊎ Lower e) U →
  AllPairs Sorted D → AllPairs (DOrd u) D → AllPairs Sorted U → AllPairs (UOrd u) U →
  All Lower M → AllPairs Sorted M →
  All (λ x → All (Sorted x) M) D → All (λ m → All (Sorted m) U) M →
  WrapU (D ++ M ++ U)
arcs-A {u} pa 0<n {D} {M} {U} fD rU cD cU sD oD sU oU lM sM dM mU =
  core-A pa (split2 D cD (noLU-ap pa 0<n fD sD oD))
    (split2 U (All.map flip⊎ cU) (noUL-ap pa 0<n rU sU oU)) fD rU sD sU lM sM dM mU
  where
  flip⊎ : ∀ {e} → Upper e ⊎ Lower e → Lower e ⊎ Upper e
  flip⊎ (inj₁ a) = inj₂ a
  flip⊎ (inj₂ b) = inj₁ b

------------------------------------------------------------------------
-- Pattern B: negate the edges and the direction

PB : Vec → Set
PB u = PA (neg u)

pa-or-pb : ∀ u → 0ℚ < dot u u → PA u ⊎ PB u
pa-or-pb (u₁ , u₂) 0<n with Q.<-cmp u₁ 0ℚ
... | tri> _ _ 0<u₁ = inj₁ (inj₁ 0<u₁)
... | tri< u₁<0 _ _ = inj₂ (inj₁ (Q.neg-antimono-< u₁<0))
... | tri≈ _ eq _ with Q.<-cmp u₂ 0ℚ
...   | tri< u₂<0 _ _ = inj₁ (inj₂ (eq , u₂<0))
...   | tri> _ _ 0<u₂ = inj₂ (inj₂ (cong -_ eq , Q.neg-antimono-< 0<u₂))
...   | tri≈ _ eq₂ _ = ⊥-elim (Q.<-irrefl refl (subst (0ℚ <_) (cong₂ (λ a b → a * a + b * b) eq eq₂) 0<n))

private
  dot-nn : ∀ u x → dot (neg u) (neg x) ≡ dot u x
  dot-nn (u₁ , u₂) (x₁ , x₂) = lem u₁ u₂ x₁ x₂
    where
    lem : ∀ u₁ u₂ x₁ x₂ → (- u₁) * (- x₁) + (- u₂) * (- x₂) ≡ u₁ * x₁ + u₂ * x₂
    lem = solve-∀

  vd-nn : ∀ u x → vd (neg u) (neg x) ≡ vd u x
  vd-nn (u₁ , u₂) (x₁ , x₂) = lem u₁ u₂ x₁ x₂
    where
    lem : ∀ u₁ u₂ x₁ x₂ → (- u₂) * (- x₁) - (- u₁) * (- x₂) ≡ u₂ * x₁ - u₁ * x₂
    lem = solve-∀

  dord-nn : ∀ u x y → DOrd u x y → DOrd (neg u) (neg x) (neg y)
  dord-nn u x y d dx dy vx vy =
    d (trans (sym (dot-nn u x)) dx) (trans (sym (dot-nn u y)) dy)
      (subst (0ℚ <_) (vd-nn u x) vx) (subst (_< 0ℚ) (vd-nn u y) vy)

  uord-nn : ∀ u x y → UOrd u x y → UOrd (neg u) (neg x) (neg y)
  uord-nn u x y d dx dy vx vy =
    d (trans (sym (dot-nn u x)) dx) (trans (sym (dot-nn u y)) dy)
      (subst (_< 0ℚ) (vd-nn u x) vx) (subst (0ℚ <_) (vd-nn u y) vy)

  mapneg : ∀ {P : Vec → Set} {E} → All (λ x → P (neg x)) E → All P (map neg E)
  mapneg [] = []
  mapneg (p ∷ ps) = p ∷ mapneg ps

  neg-twice : ∀ W → map neg (map neg W) ≡ W
  neg-twice [] = refl
  neg-twice (x ∷ W) = cong₂ _∷_ (neg-neg-v x) (neg-twice W)

  map-neg-3 : ∀ D M U → map neg (D ++ M ++ U) ≡ map neg D ++ map neg M ++ map neg U
  map-neg-3 D M U = trans (map-++ neg D (M ++ U)) (cong (map neg D ++_) (map-++ neg M U))

  -- Negating a pattern-A arc decomposition gives a pattern-B one.
  wrap-neg : ∀ W → WrapU (map neg W) → WrapL W
  wrap-neg W (a , b , e , eq , ua , lb , ue , sea , sb) =
    map neg a , map neg b , map neg e , eqW ,
    mapneg {P = Lower} (All.map (λ {x} → up-lo {x}) ua) ,
    mapneg {P = Upper} lb ,
    mapneg {P = Lower} (All.map (λ {x} → up-lo {x}) ue) ,
    AP.map⁺ {R = Sorted} {f = neg} (AP.map (λ {x y} → sorted-neg x y) sb) ,
    subst (AllPairs Sorted) (map-++ neg e a)
      (AP.map⁺ {R = Sorted} {f = neg} (AP.map (λ {x y} → sorted-neg x y) sea))
    where
    eqW : W ≡ map neg a ++ map neg b ++ map neg e
    eqW = trans (sym (neg-twice W)) (trans (cong (map neg) eq) (map-neg-3 a b e))

  neg-ap : ∀ {R : Vec → Vec → Set} {S : Vec → Vec → Set} {E} →
    (∀ {x y} → R x y → S (neg x) (neg y)) → AllPairs R E → AllPairs S (map neg E)
  neg-ap {R} {S} f h = AP.map⁺ {R = S} {f = neg} (AP.map f h)

arcs-B : ∀ {u} → PB u → 0ℚ < dot u u → ∀ {D M U} →
  All (λ e → dot u e ≤ 0ℚ) D → All (λ e → 0ℚ ≤ dot u e) U →
  All (λ e → Upper e ⊎ Lower e) D → All (λ e → Upper e ⊎ Lower e) U →
  AllPairs Sorted D → AllPairs (DOrd u) D → AllPairs Sorted U → AllPairs (UOrd u) U →
  All Upper M → AllPairs Sorted M →
  All (λ x → All (Sorted x) M) D → All (λ m → All (Sorted m) U) M →
  WrapL (D ++ M ++ U)
arcs-B {u} pb 0<n {D} {M} {U} fD rU cD cU sD oD sU oU uM sM dM mU =
  wrap-neg (D ++ M ++ U) (subst WrapU (sym (map-neg-3 D M U))
    (arcs-A {neg u} pb 0<n′ {map neg D} {map neg M} {map neg U}
      (mapneg {P = λ e → dot (neg u) e ≤ 0ℚ} (All.map (λ {x} h → subst (_≤ 0ℚ) (sym (dot-nn u x)) h) fD))
      (mapneg {P = λ e → 0ℚ ≤ dot (neg u) e} (All.map (λ {x} h → subst (0ℚ ≤_) (sym (dot-nn u x)) h) rU))
      (mapneg {P = λ e → Upper e ⊎ Lower e} (All.map swap cD))
      (mapneg {P = λ e → Upper e ⊎ Lower e} (All.map swap cU))
      (neg-ap {R = Sorted} {S = Sorted} (λ {x y} → sorted-neg x y) sD)
      (neg-ap {R = DOrd u} {S = DOrd (neg u)} (λ {x y} → dord-nn u x y) oD)
      (neg-ap {R = Sorted} {S = Sorted} (λ {x y} → sorted-neg x y) sU)
      (neg-ap {R = UOrd u} {S = UOrd (neg u)} (λ {x y} → uord-nn u x y) oU)
      (mapneg {P = Lower} (All.map (λ {x} → up-lo {x}) uM))
      (neg-ap {R = Sorted} {S = Sorted} (λ {x y} → sorted-neg x y) sM)
      (mapneg {P = λ x → All (Sorted x) (map neg M)}
        (All.map (λ {x} h → mapneg {P = Sorted (neg x)} (All.map (λ {m} s → sorted-neg x m s) h)) dM))
      (mapneg {P = λ m → All (Sorted m) (map neg U)}
        (All.map (λ {m} h → mapneg {P = Sorted (neg m)} (All.map (λ {x} s → sorted-neg m x s) h)) mU))))
  where
  0<n′ : 0ℚ < dot (neg u) (neg u)
  0<n′ = subst (0ℚ <_) (sym (dot-nn u u)) 0<n
  swap : ∀ {e} → Upper e ⊎ Lower e → Upper (neg e) ⊎ Lower (neg e)
  swap {e} (inj₁ ue) = inj₂ (up-lo {e} ue)
  swap (inj₂ le) = inj₁ le

-- The chord along the cut line is lower in pattern A and upper in pattern B.
chord-lower : ∀ {u} → PA u → 0ℚ < dot u u → ∀ {c} → Upper c ⊎ Lower c → dot u c ≡ 0ℚ → 0ℚ ≤ vd u c → Lower c
chord-lower pa 0<n (inj₁ uc) d h = ⊥-elim (chord-not-upper pa 0<n uc d h)
chord-lower pa 0<n (inj₂ lc) d h = lc

chord-upper : ∀ {u} → PB u → 0ℚ < dot u u → ∀ {c} → Upper c ⊎ Lower c → dot u c ≡ 0ℚ → 0ℚ ≤ vd u c → Upper c
chord-upper pb 0<n (inj₁ uc) d h = uc
chord-upper {u} pb 0<n {c} (inj₂ lc) d h = ⊥-elim
  (chord-not-upper {neg u} pb (subst (0ℚ <_) (sym (dot-nn u u)) 0<n) {neg c} lc
    (trans (dot-nn u c) d) (subst (0ℚ ≤_) (sym (vd-nn u c)) h))

------------------------------------------------------------------------
-- From arcs to polygons

private
  add-comm′ : ∀ v w → add v w ≡ add w v
  add-comm′ (a , b) (c , d) = cong₂ _,_ (Q.+-comm a c) (Q.+-comm b d)

  vecSum≡sumV : ∀ E → vecSum E ≡ sumV E
  vecSum≡sumV [] = refl
  vecSum≡sumV (e ∷ es) = cong (add e) (vecSum≡sumV es)

  rot-sum : ∀ c d → sumV (c ++ d) ≡ sumV (d ++ c)
  rot-sum c d = trans (sumV-++ c d) (trans (add-comm′ (sumV c) (sumV d)) (sym (sumV-++ d c)))

polygon-U : ∀ {W} → WrapU W → sumV W ≡ (0ℚ , 0ℚ) →
  ∃ λ Q → ∃ λ c → ∃ λ d → edges Q ≡ c ++ d × W ≡ d ++ c
polygon-U {W} (a , b , e , eq , ua , lb , ue , sea , sb) cl =
  record { up = e ++ a ; lo = b ; up-upper = All.++⁺ ue ua ; up-sorted = sea ; lo-upper = lb ; lo-sorted = sb
         ; closed = trans (vecSum≡sumV ((e ++ a) ++ b)) (trans (cong sumV (++-assoc e a b))
             (trans (rot-sum e (a ++ b)) (trans (cong sumV (++-assoc a b e)) (trans (cong sumV (sym eq)) cl)))) } ,
  e , a ++ b , ++-assoc e a b , trans eq (sym (++-assoc a b e))

polygon-L : ∀ {W} → WrapL W → sumV W ≡ (0ℚ , 0ℚ) →
  ∃ λ Q → ∃ λ c → ∃ λ d → edges Q ≡ c ++ d × W ≡ d ++ c
polygon-L {W} (a , b , e , eq , la , ub , le , sb , sea) cl =
  record { up = b ; lo = e ++ a ; up-upper = ub ; up-sorted = sb ; lo-upper = All.++⁺ le la ; lo-sorted = sea
         ; closed = trans (vecSum≡sumV (b ++ e ++ a)) (trans (cong sumV (sym (++-assoc b e a)))
             (trans (sym (rot-sum a (b ++ e))) (trans (cong sumV (sym eq)) cl))) } ,
  b ++ e , a , sym (++-assoc b e a) , eq
