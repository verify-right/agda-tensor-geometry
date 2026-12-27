{-# OPTIONS --safe --without-K #-}
-- Sector bounds behind the width bound of Arithmetic.HullWidthGlue.
--
-- Fix a sector (A,B) of Arithmetic.CroftonSectors, with cross A B > 0, and write
-- m = A + B, wt d A B = φ_d(A) − φ_d(B) with φ_d(A) = cross(A,d)/‖A‖
-- (Arithmetic.CroftonSum).
--
-- Theorem `sector-nn` (H2). If ⟨A,d⟩ and ⟨B,d⟩ do not change sign (Compat A B d)
-- and ⟨m,d⟩ ≥ 0, then wt d A B ≥ 0.
--   For unit vectors Â, B̂ the weight is (Â − B̂)×d. The proof clears the
--   normalisation with the identity
--       (ℓB·cross(A,d) − ℓA·cross(B,d))·(ℓAℓB + ⟨A,B⟩) = cross(A,B)·(ℓB⟨A,d⟩ + ℓA⟨B,d⟩),
--   where ℓA² = ‖A‖², ℓB² = ‖B‖²; the factor ℓAℓB + ⟨A,B⟩ is positive because
--   (ℓAℓB)² = ⟨A,B⟩² + cross(A,B)² (Lagrange). Without Compat the statement is false
--   (examples/python/crofton_sector_bound.py).
--
-- Theorem `sector-bound` (H3). With Compat A B on all site gaps and edges and cross A B > 0,
--     Σ_edges signedW e (A,B) ≤ Gw sites (A,B).
-- Proof: for m = A+B the extremal sites a, b of hull-spread are also extremal for A and
-- for B (mono-sector), so Σ|⟨A,e⟩| = ⟨A,2(a−b)⟩ and likewise for B. Since the signed edge
-- sum V has ⟨A,V⟩ = Σ|⟨A,e⟩|, orth⇒zero gives V = 2(a−b); then wt additivity and
-- spread-le-wd finish.
module Arithmetic.HullSectorBound where

import Arithmetic.CroftonPrice as CP
import Arithmetic.CroftonRay as CR
import Arithmetic.CroftonSum as CS
import Arithmetic.CroftonCanonicalFacts as CF
import Arithmetic.CroftonWeightAlgebra as WA
import Arithmetic.FracOrderedGroup as FO
open import Arithmetic.ChainSpread using (absSum)
open import Arithmetic.HullPolygon using (HullRep)
open import Arithmetic.HullSpread using (hull-spread)
import Arithmetic.HullWidthGlue as HG
open import Arithmetic.HullWidthGlue using (sumL; sumL-cong; Le; Le-⊞; Le-≈; Le-refl)
open import Arithmetic.ParallelUnique using (A)
open import Arithmetic.ProjectionChain using (Vec; dot; cross; neg; edges; vertices)
open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.CroftonSectors using (Compat; orth⇒zero; orderOn; 0v) renaming (_⊞_ to _⊞v_; _⊟_ to _⊟v_)
open import Arithmetic.CroftonWeight using (crossℚ; rat-I1; rat-I2)
open import Arithmetic.EuclidLength using (norm²; lagrange) renaming (dot to dotE)
open import Arithmetic.OrderedDomain using (OrderedDomain; module Lemmas)
open import Arithmetic.OrderedDomainLength using (Embedding; module Lengths)
import Arithmetic.RationalEmbeddingLaws as EmbeddingLaws
open import Data.Empty using (⊥-elim)
open import Data.List.Base using (List; []; _∷_; map)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All as All
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Nullary.Decidable using (Dec; yes; no)
import Data.Rational.Base as ℚ
open import Data.Rational.Base using (ℚ; 0ℚ; ∣_∣)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst; subst₂)

private
  lag : ∀ A B → norm² A ℚ.* norm² B ≡ dotE A B ℚ.* dotE A B ℚ.+ crossℚ A B ℚ.* crossℚ A B
  lag (a₁ , a₂) (b₁ , b₂) = go a₁ a₂ b₁ b₂
    where
    go : ∀ a₁ a₂ b₁ b₂ → (a₁ ℚ.* a₁ ℚ.+ a₂ ℚ.* a₂) ℚ.* (b₁ ℚ.* b₁ ℚ.+ b₂ ℚ.* b₂)
      ≡ (a₁ ℚ.* b₁ ℚ.+ a₂ ℚ.* b₂) ℚ.* (a₁ ℚ.* b₁ ℚ.+ a₂ ℚ.* b₂) ℚ.+ (a₁ ℚ.* b₂ ℚ.- a₂ ℚ.* b₁) ℚ.* (a₁ ℚ.* b₂ ℚ.- a₂ ℚ.* b₁)
    go = solve-∀

  cross-zeroˡ : ∀ B → crossℚ (0ℚ , 0ℚ) B ≡ 0ℚ
  cross-zeroˡ (b₁ , b₂) = go b₁ b₂
    where
    go : ∀ b₁ b₂ → 0ℚ ℚ.* b₂ ℚ.- 0ℚ ℚ.* b₁ ≡ 0ℚ
    go = solve-∀

  cross-zeroʳ : ∀ B → crossℚ B (0ℚ , 0ℚ) ≡ 0ℚ
  cross-zeroʳ (b₁ , b₂) = go b₁ b₂
    where
    go : ∀ b₁ b₂ → b₁ ℚ.* 0ℚ ℚ.- b₂ ℚ.* 0ℚ ≡ 0ℚ
    go = solve-∀

  -- a nonzero cross product forces both vectors to be nonzero
  nz-left : ∀ {A B} → 0ℚ ℚ.< crossℚ A B → A ≢ (0ℚ , 0ℚ)
  nz-left {A} {B} p refl = Q.<-irrefl (sym (cross-zeroˡ B)) p

  nz-right : ∀ {A B} → 0ℚ ℚ.< crossℚ A B → B ≢ (0ℚ , 0ℚ)
  nz-right {A} {B} p refl = Q.<-irrefl (sym (cross-zeroʳ A)) p

  -- both projections are nonnegative on the sector when ⟨A+B,d⟩ ≥ 0
  compat-nonneg : ∀ {A B d} → Compat A B d → 0ℚ ℚ.≤ dotE (A ⊞v B) d → 0ℚ ℚ.≤ dotE A d × 0ℚ ℚ.≤ dotE B d
  compat-nonneg {A} {B} {d} (inj₁ h) _ = h
  compat-nonneg {A} {B} {d} (inj₂ (ha , hb)) hm = lemA , lemB
    where
    split : dotE (A ⊞v B) d ≡ dotE A d ℚ.+ dotE B d
    split = go A B d
      where
      go : ∀ A B d → dotE (A ⊞v B) d ≡ dotE A d ℚ.+ dotE B d
      go (a₁ , a₂) (b₁ , b₂) (d₁ , d₂) = go′ a₁ a₂ b₁ b₂ d₁ d₂
        where
        go′ : ∀ a₁ a₂ b₁ b₂ d₁ d₂ → (a₁ ℚ.+ b₁) ℚ.* d₁ ℚ.+ (a₂ ℚ.+ b₂) ℚ.* d₂ ≡ (a₁ ℚ.* d₁ ℚ.+ a₂ ℚ.* d₂) ℚ.+ (b₁ ℚ.* d₁ ℚ.+ b₂ ℚ.* d₂)
        go′ = solve-∀
    hm′ : 0ℚ ℚ.≤ dotE A d ℚ.+ dotE B d
    hm′ = subst (0ℚ ℚ.≤_) split hm
    lemA : 0ℚ ℚ.≤ dotE A d
    lemA = Q.≤-trans hm′ (Q.≤-trans (Q.+-monoʳ-≤ (dotE A d) hb) (Q.≤-reflexive (Q.+-identityʳ (dotE A d))))
    lemB : 0ℚ ℚ.≤ dotE B d
    lemB = Q.≤-trans hm′ (Q.≤-trans (Q.+-monoˡ-≤ (dotE B d) ha) (Q.≤-reflexive (Q.+-identityˡ (dotE B d))))

------------------------------------------------------------------------
-- Vector helpers on the sector (A , B)

private
  dot-⊞ : ∀ u x y → dot u (x ⊞v y) ≡ dot u x ℚ.+ dot u y
  dot-⊞ (u₁ , u₂) (x₁ , x₂) (y₁ , y₂) = go u₁ u₂ x₁ x₂ y₁ y₂
    where
    go : ∀ u₁ u₂ x₁ x₂ y₁ y₂ → u₁ ℚ.* (x₁ ℚ.+ y₁) ℚ.+ u₂ ℚ.* (x₂ ℚ.+ y₂) ≡ (u₁ ℚ.* x₁ ℚ.+ u₂ ℚ.* x₂) ℚ.+ (u₁ ℚ.* y₁ ℚ.+ u₂ ℚ.* y₂)
    go = solve-∀

  dot-⊟ : ∀ u x y → dot u (x ⊟v y) ≡ dot u x ℚ.- dot u y
  dot-⊟ (u₁ , u₂) (x₁ , x₂) (y₁ , y₂) = go u₁ u₂ x₁ x₂ y₁ y₂
    where
    go : ∀ u₁ u₂ x₁ x₂ y₁ y₂ → u₁ ℚ.* (x₁ ℚ.- y₁) ℚ.+ u₂ ℚ.* (x₂ ℚ.- y₂) ≡ (u₁ ℚ.* x₁ ℚ.+ u₂ ℚ.* x₂) ℚ.- (u₁ ℚ.* y₁ ℚ.+ u₂ ℚ.* y₂)
    go = solve-∀

  dot-neg : ∀ u x → dot u (neg x) ≡ ℚ.- dot u x
  dot-neg (u₁ , u₂) (x₁ , x₂) = go u₁ u₂ x₁ x₂
    where
    go : ∀ u₁ u₂ x₁ x₂ → u₁ ℚ.* (ℚ.- x₁) ℚ.+ u₂ ℚ.* (ℚ.- x₂) ≡ ℚ.- (u₁ ℚ.* x₁ ℚ.+ u₂ ℚ.* x₂)
    go = solve-∀

  dot-0v : ∀ u → dot u 0v ≡ 0ℚ
  dot-0v (u₁ , u₂) = go u₁ u₂
    where
    go : ∀ u₁ u₂ → u₁ ℚ.* 0ℚ ℚ.+ u₂ ℚ.* 0ℚ ≡ 0ℚ
    go = solve-∀

  dot-sumˡ : ∀ x y e → dot (x ⊞v y) e ≡ dot x e ℚ.+ dot y e
  dot-sumˡ (x₁ , x₂) (y₁ , y₂) (e₁ , e₂) = go x₁ x₂ y₁ y₂ e₁ e₂
    where
    go : ∀ x₁ x₂ y₁ y₂ e₁ e₂ → (x₁ ℚ.+ y₁) ℚ.* e₁ ℚ.+ (x₂ ℚ.+ y₂) ℚ.* e₂ ≡ (x₁ ℚ.* e₁ ℚ.+ x₂ ℚ.* e₂) ℚ.+ (y₁ ℚ.* e₁ ℚ.+ y₂ ℚ.* e₂)
    go = solve-∀

  qsub-nonneg : ∀ {p q} → q ℚ.≤ p → 0ℚ ℚ.≤ p ℚ.- q
  qsub-nonneg {p} {q} h = subst (ℚ._≤ p ℚ.- q) (Q.+-inverseʳ q) (Q.+-monoˡ-≤ (ℚ.- q) h)

  nonneg-sub : ∀ {p q} → 0ℚ ℚ.≤ p ℚ.- q → q ℚ.≤ p
  nonneg-sub {p} {q} h = subst₂ ℚ._≤_ (Q.+-identityˡ q) e (Q.+-monoˡ-≤ q h)
    where
    e : (p ℚ.- q) ℚ.+ q ≡ p
    e = go p q where
      go : ∀ p q → (p ℚ.- q) ℚ.+ q ≡ p
      go = solve-∀

  -- ⟨A+B,·⟩ ≥ 0 on a gap makes both ⟨A,·⟩, ⟨B,·⟩ nonnegative on it, when the gap is Compat
  mono-sector : ∀ {A B x y} → Compat A B (x ⊟v y) → dot (A ⊞v B) y ℚ.≤ dot (A ⊞v B) x →
    dot A y ℚ.≤ dot A x × dot B y ℚ.≤ dot B x
  mono-sector {A} {B} {x} {y} cp h = nonneg-sub (subst (0ℚ ℚ.≤_) (dot-⊟ A x y) (proj₁ ns)) , nonneg-sub (subst (0ℚ ℚ.≤_) (dot-⊟ B x y) (proj₂ ns))
    where
    ns = compat-nonneg {A} {B} {x ⊟v y} cp (subst (0ℚ ℚ.≤_) (sym (dot-⊟ (A ⊞v B) x y)) (qsub-nonneg h))

  -- the vector e or −e, as chosen by Arithmetic.CroftonSum.signedW
  svGo : Vec → ∀ {c : ℚ} → Dec (0ℚ ℚ.< c) → Vec
  svGo e (yes _) = e
  svGo e (no _)  = neg e

  sv : Vec → Vec → Vec → Vec
  sv A B e = svGo e (0ℚ Q.<? dot (A ⊞v B) e)

  vsum : (Vec → Vec) → List Vec → Vec
  vsum f []       = 0v
  vsum f (e ∷ es) = f e ⊞v vsum f es

  -- |⟨u,e⟩| = ⟨u,±e⟩ on a Compat edge
  abs-nonpos : ∀ {p} → p ℚ.≤ 0ℚ → ∣ p ∣ ≡ ℚ.- p
  abs-nonpos {p} h = trans (sym (Q.∣-p∣≡∣p∣ p)) (Q.0≤p⇒∣p∣≡p (Q.neg-antimono-≤ h))

  abs-svGo : ∀ {A B e} (t : Dec (0ℚ ℚ.< dotE (A ⊞v B) e)) → Compat A B e →
    ∣ dot A e ∣ ≡ dot A (svGo e t) × ∣ dot B e ∣ ≡ dot B (svGo e t)
  abs-svGo {A} {B} {e} (yes p) (inj₁ (ha , hb)) = Q.0≤p⇒∣p∣≡p ha , Q.0≤p⇒∣p∣≡p hb
  abs-svGo {A} {B} {e} (yes p) (inj₂ (ha , hb)) = ⊥-elim (Q.≤⇒≯ p≤0 p)
    where
    p≤0 : dotE (A ⊞v B) e ℚ.≤ 0ℚ
    p≤0 = subst (ℚ._≤ 0ℚ) (sym (dot-sumˡ A B e)) (Q.≤-trans (Q.+-mono-≤ ha hb) (Q.≤-reflexive (Q.+-identityˡ 0ℚ)))
  abs-svGo {A} {B} {e} (no ¬p) cp = go cp
    where
    s≤0 : dot A e ℚ.+ dot B e ℚ.≤ 0ℚ
    s≤0 = subst (ℚ._≤ 0ℚ) (dot-sumˡ A B e) (Q.≮⇒≥ ¬p)
    both : Compat A B e → dot A e ℚ.≤ 0ℚ × dot B e ℚ.≤ 0ℚ
    both (inj₂ h) = h
    both (inj₁ (ha , hb)) =
      Q.≤-trans (Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityʳ (dot A e)))) (Q.+-monoʳ-≤ (dot A e) hb)) s≤0 ,
      Q.≤-trans (Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityˡ (dot B e)))) (Q.+-monoˡ-≤ (dot B e) ha)) s≤0
    go : Compat A B e → ∣ dot A e ∣ ≡ dot A (neg e) × ∣ dot B e ∣ ≡ dot B (neg e)
    go c = trans (abs-nonpos (proj₁ (both c))) (sym (dot-neg A e)) , trans (abs-nonpos (proj₂ (both c))) (sym (dot-neg B e))

  abs-vsum : ∀ u (f : Vec → Vec) es → All (λ e → ∣ dot u e ∣ ≡ dot u (f e)) es →
    absSum (map (dot u) es) ≡ dot u (vsum f es)
  abs-vsum u f []       []       = sym (dot-0v u)
  abs-vsum u f (e ∷ es) (h ∷ hs) = trans (cong₂ ℚ._+_ h (abs-vsum u f es hs)) (sym (dot-⊞ u (f e) (vsum f es)))

  sub-zero : ∀ v w → v ℚ.- w ≡ 0ℚ → v ≡ w
  sub-zero v w h = trans (go v w) (trans (cong (ℚ._+ w) h) (Q.+-identityˡ w))
    where
    go : ∀ v w → v ≡ (v ℚ.- w) ℚ.+ w
    go = solve-∀

  sub-zero′ : ∀ {x y : ℚ} → x ≡ y → x ℚ.- y ≡ 0ℚ
  sub-zero′ {x} refl = Q.+-inverseʳ x

  vec-zero : ∀ A B (z : Vec) → crossℚ A B ≢ 0ℚ → dot A z ≡ 0ℚ → dot B z ≡ 0ℚ → z ≡ 0v
  vec-zero A B z c h1 h2 = orth⇒zero A B z c h1 h2

  vec-eq-go : ∀ (V W : Vec) → V ⊟v W ≡ 0v → V ≡ W
  vec-eq-go (v₁ , v₂) (w₁ , w₂) z = cong₂ _,_ (sub-zero v₁ w₁ (cong proj₁ z)) (sub-zero v₂ w₂ (cong proj₂ z))

  -- two vectors with equal projections on independent A, B are equal
  vec-eq : ∀ {A B} (V W : Vec) → crossℚ A B ≢ 0ℚ → dot A V ≡ dot A W → dot B V ≡ dot B W → V ≡ W
  vec-eq {A} {B} V W c ha hb = vec-eq-go V W
    (vec-zero A B (V ⊟v W) c (trans (dot-⊟ A V W) (sub-zero′ ha)) (trans (dot-⊟ B V W) (sub-zero′ hb)))
  twice : ∀ {p p′ q q′ : ℚ} → p ≡ p′ → q ≡ q′ → (p ℚ.- q) ℚ.+ (p ℚ.- q) ≡ (p′ ℚ.- q′) ℚ.+ (p′ ℚ.- q′)
  twice refl refl = refl

  dot-W : ∀ u a b → dot u ((a ⊟v b) ⊞v (a ⊟v b)) ≡ (dot u a ℚ.- dot u b) ℚ.+ (dot u a ℚ.- dot u b)
  dot-W u a b = trans (dot-⊞ u (a ⊟v b) (a ⊟v b)) (cong₂ ℚ._+_ (dot-⊟ u a b) (dot-⊟ u a b))

  -- the projection of the signed edge sum V equals that of the doubled extreme gap
  proj-eq : ∀ u es V a b aU bU →
    absSum (map (dot u) es) ≡ dot u V →
    (dot u aU ℚ.- dot u bU) ℚ.+ (dot u aU ℚ.- dot u bU) ≡ absSum (map (dot u) es) →
    dot u aU ≡ dot u a → dot u bU ≡ dot u b →
    dot u V ≡ dot u ((a ⊟v b) ⊞v (a ⊟v b))
  proj-eq u es V a b aU bU absV eqU ea eb =
    trans (sym absV) (trans (sym eqU) (sym (trans (dot-W u a b) (sym (twice ea eb)))))
  abs-all : ∀ (A B : Vec) (es : List Vec) → All (Compat A B) es →
    All (λ e → ∣ dot A e ∣ ≡ dot A (sv A B e)) es × All (λ e → ∣ dot B e ∣ ≡ dot B (sv A B e)) es
  abs-all A B []       []       = [] , []
  abs-all A B (e ∷ es) (c ∷ cs) =
    proj₁ (abs-svGo {A} {B} {e} (0ℚ Q.<? dotE (A ⊞v B) e) c) ∷ proj₁ (abs-all A B es cs) ,
    proj₂ (abs-svGo {A} {B} {e} (0ℚ Q.<? dotE (A ⊞v B) e) c) ∷ proj₂ (abs-all A B es cs)

  -- The signed edge sum V of a Compat polygon equals the doubled extreme gap 2(a − b).
  -- Everything here is independent of the weight machinery.
  edge-sum-eq : ∀ (A B : Vec) (es : List Vec) (a b aA bA aB bB : Vec) →
    crossℚ A B ≢ 0ℚ → All (Compat A B) es →
    Compat A B (a ⊟v aA) → Compat A B (bA ⊟v b) → Compat A B (a ⊟v aB) → Compat A B (bB ⊟v b) →
    dot (A ⊞v B) aA ℚ.≤ dot (A ⊞v B) a → dot (A ⊞v B) b ℚ.≤ dot (A ⊞v B) bA →
    dot (A ⊞v B) aB ℚ.≤ dot (A ⊞v B) a → dot (A ⊞v B) b ℚ.≤ dot (A ⊞v B) bB →
    dot A a ℚ.≤ dot A aA → dot A bA ℚ.≤ dot A b → dot B a ℚ.≤ dot B aB → dot B bB ℚ.≤ dot B b →
    (dot A aA ℚ.- dot A bA) ℚ.+ (dot A aA ℚ.- dot A bA) ≡ absSum (map (dot A) es) →
    (dot B aB ℚ.- dot B bB) ℚ.+ (dot B aB ℚ.- dot B bB) ≡ absSum (map (dot B) es) →
    vsum (sv A B) es ≡ (a ⊟v b) ⊞v (a ⊟v b)
  edge-sum-eq A B es a b aA bA aB bB cne ce c1 c2 c3 c4 m1 m2 m3 m4 u1 u2 u3 u4 eqA eqB =
    vec-eq {A} {B} (vsum (sv A B) es) ((a ⊟v b) ⊞v (a ⊟v b)) cne
      (proj-eq A es (vsum (sv A B) es) a b aA bA
        (abs-vsum A (sv A B) es (proj₁ (abs-all A B es ce))) eqA
        (Q.≤-antisym (proj₁ (mono-sector {A} {B} c1 m1)) u1)
        (Q.≤-antisym u2 (proj₁ (mono-sector {A} {B} c2 m2))))
      (proj-eq B es (vsum (sv A B) es) a b aB bB
        (abs-vsum B (sv A B) es (proj₂ (abs-all A B es ce))) eqB
        (Q.≤-antisym (proj₂ (mono-sector {A} {B} c3 m3)) u3)
        (Q.≤-antisym u4 (proj₂ (mono-sector {A} {B} c4 m4))))


module _ (K : OrderedDomain) (E : Embedding K) where
  open OrderedDomain K
  open Lemmas K
  open Embedding E
  open EmbeddingLaws K E using (ι-neg)
  open Lengths K E using (IsLenK)
  open IsLenK
  open S using (solve; _:+_; _:*_; :-_; _:=_; con)

  ι-nonneg : ∀ {x} → 0ℚ ℚ.≤ x → 0# ≤ ι x
  ι-nonneg {x} h = subst (_≤ ι x) ι-0 (ι-≤ h)

  ι-nz : ∀ {x} → 0ℚ ℚ.< x → ι x ≢ 0#
  ι-nz {x} p h = Q.<-irrefl (sym (ι-inj0 h)) p

  sq≢0 : ∀ {x} → x ≢ 0# → x * x ≢ 0#
  sq≢0 nz h with no-zero-divisors h
  ... | inj₁ z = nz z
  ... | inj₂ z = nz z

  -- (xb − ya)(ab + D) = cr (bq + ap), from  x ℓB² = cr p + D y  and  x D = y ℓA² + cr q.
  alg : ∀ a b x y D nA nB cr p q → a * a ≡ nA → b * b ≡ nB →
    x * nB ≡ cr * p + D * y → x * D ≡ y * nA + cr * q →
    (x * b + - (y * a)) * (a * b + D) ≡ cr * (b * q + a * p)
  alg a b x y D .(a * a) .(b * b) cr p q refl refl h1 h2 =
    trans (solve 5 (λ a b x y D → ((x :* b) :+ (:- (y :* a))) :* ((a :* b) :+ D)
             := ((a :* (x :* (b :* b))) :+ (b :* (x :* D))) :+ ((:- (b :* (y :* (a :* a)))) :+ (:- (a :* (y :* D))))) refl a b x y D)
      (trans (cong₂ (λ u v → ((a * u) + (b * v)) + ((- (b * (y * (a * a)))) + (- (a * (y * D))))) h1 h2)
        (solve 7 (λ a b y D cr p q → ((a :* ((cr :* p) :+ (D :* y))) :+ (b :* ((y :* (a :* a)) :+ (cr :* q)))) :+ ((:- (b :* (y :* (a :* a)))) :+ (:- (a :* (y :* D))))
             := cr :* ((b :* q) :+ (a :* p))) refl a b y D cr p q))

  c-prod : ∀ t D cr → t * t ≡ D * D + cr * cr → (t + D) * ((t + t) + - (t + D)) ≡ cr * cr
  c-prod t D cr hyp = trans (solve 2 (λ t D → (t :+ D) :* ((t :+ t) :+ (:- (t :+ D))) := (t :* t) :+ (:- (D :* D))) refl t D)
    (trans (cong (λ s → s + - (D * D)) hyp)
      (solve 2 (λ D cr → (((D :* D) :+ (cr :* cr)) :+ (:- (D :* D))) := cr :* cr) refl D cr))

  -- t + D > 0 when t² = D² + cr², t ≥ 0 and cr ≠ 0.
  c-pos : ∀ t D cr → 0# ≤ t → t * t ≡ D * D + cr * cr → cr ≢ 0# → 0# < t + D
  c-pos t D cr 0≤t hyp nz with ≤-total 0# (t + D)
  ... | inj₁ 0≤c = 0≤c , λ 0≡c → sq≢0 nz (trans (sym prod) (trans (cong (λ c → c * ((t + t) + - (t + D))) (sym 0≡c)) (*-zeroˡ _)))
    where
    prod = c-prod t D cr hyp
  ... | inj₂ c≤0 = ⊥-elim (sq≢0 nz (≤-antisym le (square≥0 cr)))
    where
    c̄≥0 : 0# ≤ (t + t) + - (t + D)
    c̄≥0 = add⁺ (add⁺ 0≤t 0≤t) (neg-nonneg c≤0)
    le : cr * cr ≤ 0#
    le = ≤-trans (≤-reflexive (sym (c-prod t D cr hyp)))
           (≤-trans (≤-reflexive (*-comm (t + D) _)) (≤-trans (*-monoˡ-≤-nonneg ((t + t) + - (t + D)) c̄≥0 c≤0) (≤-reflexive (trans (*-comm _ 0#) (*-zeroˡ _)))))

  -- Core inequality.  a, b are the lengths of A, B; X = cross(A,d), Y = cross(B,d).
  sector-core : ∀ {A B d a b} → IsLenK A a → IsLenK B b → a ≢ 0# → b ≢ 0# →
    0ℚ ℚ.< crossℚ A B → 0ℚ ℚ.≤ dotE A d → 0ℚ ℚ.≤ dotE B d →
    0# ≤ ι (crossℚ A d) * b + - (ι (crossℚ B d) * a)
  sector-core {A} {B} {d} {a} {b} la lb a≢0 b≢0 cr>0 qA qB = N≥0
    where
    N = ι (crossℚ A d) * b + - (ι (crossℚ B d) * a)
    D = ι (dotE A B)
    t = a * b
    t′ = a * b + D
    0≤t : 0# ≤ t
    0≤t = mul⁺ (nonneg la) (nonneg lb)
    h1 : ι (crossℚ A d) * ι (norm² B) ≡ ι (crossℚ A B) * ι (dotE B d) + D * ι (crossℚ B d)
    h1 = trans (sym (ι-* _ _)) (trans (cong ι (rat-I1 A B d)) (trans (ι-+ _ _) (cong₂ _+_ (ι-* _ _) (ι-* _ _))))
    h2 : ι (crossℚ A d) * D ≡ ι (crossℚ B d) * ι (norm² A) + ι (crossℚ A B) * ι (dotE A d)
    h2 = trans (*-comm _ _) (trans (trans (sym (ι-* _ _)) (trans (cong ι (rat-I2 A B d)) (trans (ι-+ _ _) (cong₂ _+_ (ι-* _ _) (ι-* _ _))))) (+-comm _ _))
    main : N * t′ ≡ ι (crossℚ A B) * (b * ι (dotE A d) + a * ι (dotE B d))
    main = alg a b (ι (crossℚ A d)) (ι (crossℚ B d)) D (ι (norm² A)) (ι (norm² B)) (ι (crossℚ A B)) (ι (dotE B d)) (ι (dotE A d))
             (square la) (square lb) h1 h2
    tt : t * t ≡ D * D + ι (crossℚ A B) * ι (crossℚ A B)
    tt = trans (solve 2 (λ a b → (a :* b) :* (a :* b) := (a :* a) :* (b :* b)) refl a b)
           (trans (cong₂ _*_ (square la) (square lb))
             (trans (sym (ι-* _ _)) (trans (cong ι (lag A B)) (trans (ι-+ _ _) (cong₂ _+_ (ι-* _ _) (ι-* _ _))))))
    cr′ = ι (crossℚ A B)
    cr′≢0 = ι-nz cr>0
    c>0 : 0# < t′
    c>0 = c-pos t D cr′ 0≤t tt cr′≢0
    rhs≥0 : 0# ≤ cr′ * (b * ι (dotE A d) + a * ι (dotE B d))
    rhs≥0 = mul⁺ (ι-nonneg (Q.<⇒≤ cr>0)) (add⁺ (mul⁺ (nonneg lb) (ι-nonneg qA)) (mul⁺ (nonneg la) (ι-nonneg qB)))
    N≥0 : 0# ≤ N
    N≥0 = *-cancelˡ-≤-pos t′ c>0 (≤-trans (≤-reflexive (trans (*-comm t′ 0#) (*-zeroˡ t′))) (≤-trans rhs≥0 (≤-reflexive (trans (sym main) (*-comm N t′)))))

  module WithTotal (tl : ∀ v → Σ Carrier (IsLenK v)) where
    open CS.WithTotal K E tl using (wt)
    open CR.WithTotal K E tl using (φV; mkRay; φV-ray)

    -- H2.
    sector-nn : ∀ {A B d} → Compat A B d → 0ℚ ℚ.< crossℚ A B → 0ℚ ℚ.≤ dotE (A ⊞v B) d → FO.P K E (wt d A B)
    sector-nn {A} {B} {d} cp cr>0 hm =
      FO.P-cong K E {z} {wt d A B} (CP.≈-sym K E {wt d A B} {z} (CP.⊟-cong K E {φV d A} {CP.φ K E d RA} {φV d B} {CP.φ K E d RB} (φV-ray d RA) (φV-ray d RB))) pz
      where
      φ = CP.φ K E
      RA = mkRay A (nz-left {A} {B} cr>0)
      RB = mkRay B (nz-right {A} {B} cr>0)
      z = CP._⊟_ K E (φ d RA) (φ d RB)
      qs = compat-nonneg {A} {B} {d} cp hm
      pz : FO.P K E z
      pz = mul⁺ (sector-core {A} {B} {d} (CP.Ray.isLen RA) (CP.Ray.isLen RB) (CP.Ray.len≢0 RA) (CP.Ray.len≢0 RB) cr>0 (proj₁ qs) (proj₂ qs))
                (mul⁺ (nonneg (CP.Ray.isLen RA)) (nonneg (CP.Ray.isLen RB)))

    open CS.WithTotal K E tl using (signedW; signedW-go)
    open WA.WithTotal K E tl using (wt-add)
    open CR.WithTotal K E tl using (φV-go)
    open HG.WithTotal K E tl using (spread-le-wd)

    private
      infix 4 _≈_
      _≈_ = CP._≈_ K E
      _⊞_ = CP._⊞_ K E
      fr = CP.fr K E
      ≈-refl : ∀ {x} → x ≈ x
      ≈-refl {x} = CP.≈-refl K E {x}
      ≈-sym : ∀ {x y} → x ≈ y → y ≈ x
      ≈-sym {x} {y} = CP.≈-sym K E {x} {y}
      ≈-trans : ∀ {x y z} → x ≈ y → y ≈ z → x ≈ z
      ≈-trans {x} {y} {z} = CP.≈-trans K E {x} {y} {z}

      ≡⇒≈ : ∀ {x y} → x ≡ y → x ≈ y
      ≡⇒≈ {x} refl = ≈-refl {x}

      φV-zero-go : ∀ A (t : Dec (A ≡ (0ℚ , 0ℚ))) → φV-go 0v A t ≈ fr 0#
      φV-zero-go A (yes _) = ≈-refl {fr 0#}
      φV-zero-go A (no nz) = trans (cong (λ x → ι x * 1#) (cross-zeroʳ A)) (trans (cong (_* 1#) ι-0) (trans (*-zeroˡ 1#) (sym (*-zeroˡ _))))

    -- wt of the zero gap vanishes.
    wt-zero : ∀ A B → wt 0v A B ≈ fr 0#
    wt-zero A B = ≈-trans {wt 0v A B} {CP._⊟_ K E (fr 0#) (fr 0#)} {fr 0#}
      (CP.⊟-cong K E {φV 0v A} {fr 0#} {φV 0v B} {fr 0#} (φV-zero-go A (CR.isZero? A)) (φV-zero-go B (CR.isZero? B)))
      (CS.⊟F-self K E (fr 0#))

    private
      sumL′ = sumL K E
      Le′ = Le K E

      signedW-sv : ∀ e A B (t : Dec (0ℚ ℚ.< dot (A ⊞v B) e)) → signedW-go e A B t ≡ wt (svGo e t) A B
      signedW-sv e A B (yes _) = refl
      signedW-sv e A B (no _)  = refl

    sumL-wt : ∀ (f : Vec → Vec) es A B → sumL′ (λ e → wt (f e) A B) es ≈ wt (vsum f es) A B
    sumL-wt f []       A B = ≈-sym {wt 0v A B} {fr 0#} (wt-zero A B)
    sumL-wt f (e ∷ es) A B = ≈-trans {wt (f e) A B ⊞ sumL′ (λ x → wt (f x) A B) es} {wt (f e) A B ⊞ wt (vsum f es) A B} {wt (f e ⊞v vsum f es) A B}
      (CP.⊞-congʳ K E {wt (f e) A B} {sumL′ (λ x → wt (f x) A B) es} {wt (vsum f es) A B} (sumL-wt f es A B))
      (≈-sym {wt (f e ⊞v vsum f es) A B} {wt (f e) A B ⊞ wt (vsum f es) A B} (wt-add (f e) (vsum f es) A B))

    -- Assembly of H3 from the vector identity V = 2(a − b).
    sector-bound-from : ∀ (sites : List Vec) (es : List Vec) (A B a b : Vec) →
      a ∈ sites → b ∈ sites →
      0ℚ ℚ.< crossℚ A B →
      (∀ {x y} → x ∈ sites → y ∈ sites → Compat A B (x ⊟v y)) →
      vsum (sv A B) es ≡ (a ⊟v b) ⊞v (a ⊟v b) →
      Le′ (sumL′ (λ e → signedW e (A , B)) es) (CF.Gw K E tl sites (A , B))
    sector-bound-from sites es A B a b a∈ b∈ cr>0 cs VW =
      Le-≈ K E {sumL′ (λ e → signedW e (A , B)) es} {wt (a ⊟v b) A B ⊞ wt (a ⊟v b) A B}
        {CF.Gw K E tl sites (A , B)} {CF.Gw K E tl sites (A , B)} chain₃
        (≈-refl {CF.Gw K E tl sites (A , B)})
        (Le-⊞ K E {wt (a ⊟v b) A B} {CF.wd K E tl A B (orderOn (A ⊞v B) sites)} {wt (a ⊟v b) A B} {CF.wd K E tl A B (orderOn (A ⊞v B) sites)} le le)
      where
      nn : ∀ x y → x ∈ sites → y ∈ sites → dot (A ⊞v B) y ℚ.≤ dot (A ⊞v B) x → FO.P K E (wt (x ⊟v y) A B)
      nn x y x∈ y∈ h = sector-nn {A} {B} (cs x∈ y∈) cr>0 (subst (0ℚ ℚ.≤_) (sym (dot-⊟ (A ⊞v B) x y)) (qsub-nonneg h))
      le : Le′ (wt (a ⊟v b) A B) (CF.wd K E tl A B (orderOn (A ⊞v B) sites))
      le = spread-le-wd A B sites a∈ b∈ nn
      chain₁ : sumL′ (λ e → signedW e (A , B)) es ≈ wt (vsum (sv A B) es) A B
      chain₁ = ≈-trans {sumL′ (λ e → signedW e (A , B)) es} {sumL′ (λ e → wt (sv A B e) A B) es} {wt (vsum (sv A B) es) A B}
                 (sumL-cong K E {f = λ e → signedW e (A , B)} {g = λ e → wt (sv A B e) A B} {xs = es} (λ e → ≡⇒≈ (signedW-sv e A B (0ℚ Q.<? dot (A ⊞v B) e))))
                 (sumL-wt (sv A B) es A B)
      chain₃ : sumL′ (λ e → signedW e (A , B)) es ≈ wt (a ⊟v b) A B ⊞ wt (a ⊟v b) A B
      chain₃ = ≈-trans {sumL′ (λ e → signedW e (A , B)) es} {wt (vsum (sv A B) es) A B} {wt (a ⊟v b) A B ⊞ wt (a ⊟v b) A B} chain₁
                 (≈-trans {wt (vsum (sv A B) es) A B} {wt ((a ⊟v b) ⊞v (a ⊟v b)) A B} {wt (a ⊟v b) A B ⊞ wt (a ⊟v b) A B}
                   (≡⇒≈ (cong (λ w → wt w A B) VW)) (wt-add (a ⊟v b) (a ⊟v b) A B))

    -- H3: the per-sector bound  Σ_edges signedW e (A,B) ≤ Gw sites (A,B).
    -- Hypotheses: gaps of sites and edges are Compat, and cross A B > 0.
    sector-bound : ∀ {sites} (R : HullRep sites) →
      (∀ {v} → v ∈ vertices (HullRep.base R) (edges (HullRep.poly R)) → v ∈ sites) →
      ∀ A B → 0ℚ ℚ.< crossℚ A B →
      (∀ {x y} → x ∈ sites → y ∈ sites → Compat A B (x ⊟v y)) →
      All (Compat A B) (edges (HullRep.poly R)) →
      Le′ (sumL′ (λ e → signedW e (A , B)) (edges (HullRep.poly R))) (CF.Gw K E tl sites (A , B))
    sector-bound {sites} R vin A B cr>0 cs ce =
      sector-bound-from sites es A B a b a∈ b∈ cr>0 cs
        (edge-sum-eq A B es a b aA bA aB bB (λ h → Q.<⇒≢ cr>0 (sym h)) ce
          (cs a∈ aA∈) (cs bA∈ b∈) (cs a∈ aB∈) (cs bB∈ b∈)
          (amax aA∈) (bmin bA∈) (amax aB∈) (bmin bB∈)
          (aAmax a∈) (bAmin b∈) (aBmax a∈) (bBmin b∈) eqA eqB)
      where
      es = edges (HullRep.poly R)
      HM = hull-spread R (A ⊞v B) vin
      HA = hull-spread R (A) vin
      HB = hull-spread R (B) vin
      a = proj₁ (HM)
      b = proj₁ (proj₂ (HM))
      a∈ = proj₁ (proj₂ (proj₂ (HM)))
      b∈ = proj₁ (proj₂ (proj₂ (proj₂ (HM))))
      amax = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (HM)))))
      bmin = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (HM))))))
      eqm = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (HM)))))))
      aA = proj₁ (HA)
      bA = proj₁ (proj₂ (HA))
      aA∈ = proj₁ (proj₂ (proj₂ (HA)))
      bA∈ = proj₁ (proj₂ (proj₂ (proj₂ (HA))))
      aAmax = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (HA)))))
      bAmin = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (HA))))))
      eqA = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (HA)))))))
      aB = proj₁ (HB)
      bB = proj₁ (proj₂ (HB))
      aB∈ = proj₁ (proj₂ (proj₂ (HB)))
      bB∈ = proj₁ (proj₂ (proj₂ (proj₂ (HB))))
      aBmax = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (HB)))))
      bBmin = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (HB))))))
      eqB = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (HB)))))))
