{-# OPTIONS --safe --without-K #-}
-- Stuhler's inequality for Gram determinants over ℚ.
--
-- Let w, u, v be finite families of vectors in ℚⁿ (standard dot product), and write G(f) = det ⟨fᵢ, fⱼ⟩ for the Gram
-- determinant of a family, G([]) = 1. Then
--     G(w,u,v) · G(w) ≤ G(w,u) · G(w,v)                                   (`stuhler`).
-- Reading. If w is a basis of U ∩ V, (w,u) a basis of U and (w,v) a basis of V, then (w,u,v) generates the lattice
-- sum U + V and G is the squared covolume D. So D(U+V)·D(U∩V) ≤ D(U)·D(V). For a basis of the saturation of U+V
-- of index s one has D(U+V) = s²·D(sat); `stuhler-saturated` records the consequence.
-- Proof, by induction on the length of v, appending one vector x at a time.
--   * `gram-snoc`: G(a, x) = G(a)·d(a, x), where d(a, x) = ‖x − projection of x on span a‖² is the Gram–Schmidt
--     residual (Lenstra–Lenstra–Lovász, Math. Ann. 261 (1982), §1; `Lattice.GramDeterminantProduct`).
--   * `Stuhler.Shrink.shrink`: d((w,u,v′), x) ≤ d((w,v′), x), since (w,v′) is a subfamily of (w,u,v′).
--   * Multiply the induction hypothesis by the nonnegative residuals; Gram determinants are nonnegative.
-- No principal angles, square roots or block-matrix inequalities are used.
-- Source of the inequality: U. Stuhler, "Eine Bemerkung zur Reduktionstheorie quadratischer Formen",
-- Arch. Math. 27 (1976), 604–610; for the lattice-sum form see Chen–Yuan, arXiv:2611.28474v2.
-- Not proved here: that the combined family is linearly independent / generates U+V, and D(U+V) = s²·D(sat U+V).
module Stuhler.Inequality {n} where

open import Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Data.Fin.Base using (Fin; inject₁; fromℕ) renaming (zero to fz; suc to fs)
open import Data.Product.Base using (Σ; _,_)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _≤_; _*_; NonNegative; nonNegative)
import Data.Rational.Properties as QP
open QP using (+-*-commutativeRing)
open import Relation.Binary.PropositionalEquality as E using (_≡_; refl; sym; trans; cong; subst)
open import Lattice.GramSchmidt +-*-commutativeRing
open import Stuhler.Rational using (division; anisotropic; self-nonneg)
open import Stuhler.Shrink {n}
open import Lattice.GramDeterminantProduct +-*-commutativeRing division (dot n) using (gram; gram-product)
open import Matrix.Determinant +-*-commutativeRing using (det)
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Matrix.Determinant.Triangular +-*-commutativeRing using (prod; prod-cong)

open Form (dot n)
open Orthogonalize division (dot n)

------------------------------------------------------------------------
-- Appending families.

-- ext a c: the family a followed by c.
ext : ∀ {p m} → (Fin p → V) → (Fin m → V) → Fin (m + p) → V
ext {m = zero} a c = a
ext {m = suc m} a c = snoc (ext a (λ i → c (inject₁ i))) (c (fromℕ m))

Member : ∀ {k} → (Fin k → V) → V → Set
Member f t = Σ _ (λ i → f i ≡ t)

mem-old : ∀ {k} {f : Fin k → V} {t} x → Member f t → Member (snoc f x) t
mem-old {f = f} x (i , e) = inject₁ i , trans (snoc-old f x i) e

mem-new : ∀ {k} (f : Fin k → V) x → Member (snoc f x) x
mem-new {k} f x = fromℕ k , snoc-new f x

ext-left : ∀ {p m} (a : Fin p → V) (c : Fin m → V) i → Member (ext a c) (a i)
ext-left {m = zero} a c i = i , refl
ext-left {m = suc m} a c i = mem-old _ (ext-left a (λ j → c (inject₁ j)) i)

-- Enlarging the first family enlarges the result.
ext-mono : ∀ {p p′ m} {a : Fin p → V} {a′ : Fin p′ → V} (c : Fin m → V) →
  (∀ i → Member a′ (a i)) → ∀ j → Member (ext a′ c) (ext a c j)
ext-mono {m = zero} c h j = h j
ext-mono {m = suc m} {a = a} {a′} c h j with view j
... | old i rewrite snoc-old (ext a (λ l → c (inject₁ l))) (c (fromℕ m)) i = mem-old _ (ext-mono (λ l → c (inject₁ l)) h i)
... | new rewrite snoc-new (ext a (λ l → c (inject₁ l))) (c (fromℕ m)) = mem-new _ _

------------------------------------------------------------------------
-- Gram determinants.

G : ∀ {k} → (Fin k → V) → ℚ
G f = det (gram f)

-- Squared distance from x to the span of a.
d : ∀ {k} → (Fin k → V) → V → ℚ
d a x = ⟨ reduce (gram-schmidt a) x , reduce (gram-schmidt a) x ⟩

private
  ring₁ : ∀ a b c → (a * b) * c ≡ (a * c) * b
  ring₁ = solve-∀

  nn : ∀ {x} → 0ℚ ≤ x → NonNegative x
  nn = nonNegative

  prod-snoc : ∀ {k} (f : Fin k → ℚ) x → prod (snoc f x) ≡ prod f * x
  prod-snoc {zero} f x = trans (QP.*-identityʳ x) (sym (QP.*-identityˡ x))
  prod-snoc {suc k} f x = trans (cong (f fz *_) (prod-snoc (λ i → f (fs i)) x)) (sym (QP.*-assoc (f fz) (prod (λ i → f (fs i))) x))

  snoc-map : ∀ {k} (h : V → ℚ) (f : Fin k → V) y j → h (snoc f y j) ≡ snoc (λ i → h (f i)) (h y) j
  snoc-map {zero} h f y fz = refl
  snoc-map {suc k} h f y fz = refl
  snoc-map {suc k} h f y (fs j) = snoc-map h (λ i → f (fs i)) y j

  vsum-cong : ∀ {k} {f g : Fin k → V} → (∀ i → f i ≡ g i) → vsum f ≡ vsum g
  vsum-cong {zero} e = refl
  vsum-cong {suc k} e = cong₂′ _⊕_ (e fz) (vsum-cong (λ i → e (fs i)))
    where cong₂′ : ∀ {A B C : Set} (h : A → B → C) {a a′ b b′} → a ≡ a′ → b ≡ b′ → h a b ≡ h a′ b′
          cong₂′ h refl refl = refl

  reduce-cong : ∀ {k} {c c′ : Fin k → V} → (∀ i → c i ≡ c′ i) → ∀ u → reduce c u ≡ reduce c′ u
  reduce-cong e u = cong (u ⊖_) (vsum-cong (λ j → cong (λ t → coefficient u t ⊙ t) (e j)))

  snoc-cong : ∀ {k} {f g : Fin k → V} {x y} → (∀ i → f i ≡ g i) → x ≡ y → ∀ j → snoc f x j ≡ snoc g y j
  snoc-cong {zero} e refl fz = refl
  snoc-cong {suc k} e ex fz = e fz
  snoc-cong {suc k} e ex (fs j) = snoc-cong (λ i → e (fs i)) ex j

  gs-cong : ∀ {k} {a b : Fin k → V} → (∀ i → a i ≡ b i) → ∀ j → gram-schmidt a j ≡ gram-schmidt b j
  gs-cong {zero} e ()
  gs-cong {suc k} {a} {b} e = snoc-cong star (trans (cong (λ u → reduce (gram-schmidt (λ i → a (inject₁ i))) u) (e (fromℕ k))) (reduce-cong star (b (fromℕ k))))
    where star = gs-cong {k} (λ i → e (inject₁ i))

  gs-snoc : ∀ {k} (a : Fin k → V) q j → gram-schmidt (snoc a q) j ≡ snoc (gram-schmidt a) (reduce (gram-schmidt a) q) j
  gs-snoc {k} a q = snoc-cong star (trans (cong (λ u → reduce (gram-schmidt (λ i → snoc a q (inject₁ i))) u) (snoc-new a q)) (reduce-cong star q))
    where star = gs-cong (λ i → snoc-old a q i)

-- G(a, x) = G(a)·d(a, x).
gram-snoc : ∀ {k} (a : Fin k → V) x → G (snoc a x) ≡ G a * d a x
gram-snoc {k} a x = trans (gram-product (anisotropic n) (snoc a x))
  (trans (prod-cong {f = λ j → ⟨ gram-schmidt (snoc a x) j , gram-schmidt (snoc a x) j ⟩}
            {g = snoc (λ j → ⟨ star j , star j ⟩) (d a x)}
            (λ j → trans (cong (λ u → ⟨ u , u ⟩) (gs-snoc a x j)) (snoc-map (λ u → ⟨ u , u ⟩) star (reduce star x) j)))
  (trans (prod-snoc (λ j → ⟨ star j , star j ⟩) (d a x)) (cong (_* d a x) (sym (gram-product (anisotropic n) a)))))
  where star = gram-schmidt a

mul-nonneg : ∀ {a b : ℚ} → 0ℚ ≤ a → 0ℚ ≤ b → 0ℚ ≤ a * b
mul-nonneg {a} {b} 0≤a 0≤b = QP.nonNegative⁻¹ (a * b) {{QP.nonNeg*nonNeg⇒nonNeg a {{nn 0≤a}} b {{nn 0≤b}}}}

prod-nonneg : ∀ {k} (f : Fin k → ℚ) → (∀ i → 0ℚ ≤ f i) → 0ℚ ≤ prod f
prod-nonneg {zero} f h = QP.nonNegative⁻¹ 1ℚ
prod-nonneg {suc k} f h = mul-nonneg (h fz) (prod-nonneg (λ i → f (fs i)) (λ i → h (fs i)))

-- G is nonnegative: it is a product of squared lengths.
G-nonneg : ∀ {k} (f : Fin k → V) → 0ℚ ≤ G f
G-nonneg f = subst (0ℚ ≤_) (sym (gram-product (anisotropic n) f)) (prod-nonneg _ (λ j → self-nonneg (gram-schmidt f j)))

d-nonneg : ∀ {k} (a : Fin k → V) x → 0ℚ ≤ d a x
d-nonneg a x = self-nonneg (reduce (gram-schmidt a) x)

------------------------------------------------------------------------
-- Stuhler's inequality.

stuhler : ∀ {p q m} (w : Fin p → V) (u : Fin q → V) (v : Fin m → V) →
  G (ext (ext w u) v) * G w ≤ G (ext w u) * G (ext w v)
stuhler {m = zero} w u v = QP.≤-refl
stuhler {m = suc m} w u v = step
  where
  v′ = λ i → v (inject₁ i)
  x = v (fromℕ m)
  A = ext (ext w u) v′
  B = ext w v′
  wu = ext w u
  cover : ∀ t → (∀ j → ⟨ A j , t ⟩ ≡ 0ℚ) → ∀ j → ⟨ B j , t ⟩ ≡ 0ℚ
  cover t h j with ext-mono {a = w} {a′ = wu} v′ (ext-left w u) j
  ... | i , e = subst (λ z → ⟨ z , t ⟩ ≡ 0ℚ) e (h i)
  ih : G A * G w ≤ G wu * G B
  ih = stuhler w u v′
  sh : d A x ≤ d B x
  sh = shrink B A x cover
  nnc : 0ℚ ≤ G wu * G B
  nnc = mul-nonneg (G-nonneg wu) (G-nonneg B)
  step : G (snoc A x) * G w ≤ G wu * G (snoc B x)
  step = subst₂ _≤_ (sym lhs) (sym rhs)
    (QP.≤-trans (QP.*-monoʳ-≤-nonNeg (d A x) {{nn (d-nonneg A x)}} ih)
      (QP.*-monoˡ-≤-nonNeg (G wu * G B) {{nn nnc}} sh))
    where
    open import Relation.Binary.PropositionalEquality using (subst₂)
    lhs : G (snoc A x) * G w ≡ (G A * G w) * d A x
    lhs = trans (cong (_* G w) (gram-snoc A x)) (swap (G A) (d A x) (G w))
      where swap : ∀ a b c → (a * b) * c ≡ (a * c) * b
            swap = ring₁
    rhs : G wu * G (snoc B x) ≡ (G wu * G B) * d B x
    rhs = trans (cong (G wu *_) (gram-snoc B x)) (sym (QP.*-assoc (G wu) (G B) (d B x)))

-- If G(w,u,v) = s²·D′ (s the index of the lattice generated by (w,u,v) in its saturation, D′ the squared
-- covolume of the saturation), then s²·D′·G(w) ≤ G(w,u)·G(w,v).
stuhler-saturated : ∀ {p q m} (w : Fin p → V) (u : Fin q → V) (v : Fin m → V) (s D′ : ℚ) →
  G (ext (ext w u) v) ≡ s * s * D′ → s * s * D′ * G w ≤ G (ext w u) * G (ext w v)
stuhler-saturated w u v s D′ e = subst (λ z → z * G w ≤ _) e (stuhler w u v)
