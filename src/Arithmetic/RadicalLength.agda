{-# OPTIONS --safe --without-K #-}
-- Euclidean length of rational vectors with values in ℚ[√d].
--
-- `IsLen v a` says a ≥ 0 in the real order of Arithmetic.RadicalOrder and
-- a² = v₁² + v₂². The relation is partial: a vector has a length in ℚ[√d]
-- iff its squared norm is s² or d s² for rational s (then a = s or a = s√d).
-- Vectors with other squared norms have no length in this carrier: for
-- ‖(1,1)‖² = 2 and ‖(1,2)‖² = 5 one needs √2 and √5, and 2·5 is not a
-- square, so no single ℚ[√d] contains both.
--
-- Towers. Several radicands need Arithmetic.RadicalTowerOrder, where the
-- order of Arithmetic.RadicalOrderOver is stated over an ordered domain K and
-- the lengths of Arithmetic.OrderedDomainLength give length laws in
-- ℚ[√d₁,…,√dₖ].
--
-- All laws of `LengthLaws` hold, in particular Minkowski's inequality
-- ‖v + w‖ ≤ ‖v‖ + ‖w‖, proved as in Arithmetic.EuclidLength (Cauchy–Schwarz,
-- Lagrange identity, `sqrt-monotone`) with the ordered ring ℚ[√d] in place
-- of ℚ. `strict-minkowski` adds: equality forces v₁w₂ = v₂w₁.
module Arithmetic.RadicalLength where

open import Arithmetic.ConvexSplit using (Point; add)
open import Arithmetic.EuclidLength using (norm²; dot; lagrange)
open import Arithmetic.LengthLaws using (LengthLaws; neg)
open import Arithmetic.OrderedGroup using (OrderedAbelianGroup)
open import Arithmetic.RadicalOrder
open import Arithmetic.RationalSquareOrder using (square≥0; sq-neg)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; _+_; _*_; -_; _≤_; _<_)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Level using () renaming (zero to lzero)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)

module Over (d : ℚ) (0<d : 0ℚ < d)
  (irr : ∀ a b → a * a ≡ d * (b * b) → a ≡ 0ℚ × b ≡ 0ℚ) where
  open Order d 0<d irr

  private
    R≡ : ∀ {p q p' q' : ℚ} → p ≡ p' → q ≡ q' → (p , q) ≡ (p' , q')
    R≡ refl refl = refl

  radicalGroup : OrderedAbelianGroup lzero lzero
  radicalGroup = record
    { Carrier = R ; _≤_ = _≤R_ ; _+_ = _⊕_ ; 0# = zeroR ; -_ = ⊖_
    ; +-assoc = ⊕-assoc ; +-comm = ⊕-comm ; +-identityˡ = ⊕-identityˡ
    ; +-inverseʳ = ⊕-inverseʳ
    ; ≤-reflexive = λ {x} {y} e → ≤R-reflexive {x} {y} e
    ; ≤-trans = λ {x} {y} {z} h k → ≤R-trans {x} {y} {z} h k
    ; ≤-antisym = λ {x} {y} h k → ≤R-antisym {x} {y} h k
    ; +-mono-≤ = λ {x} {y} {u} {v} h k → +-mono-≤R {x} {y} {u} {v} h k }

  -- ring identities of ℚ[√d] used below
  private
    ⊗-expand : ∀ x y → (x ⊕ y) ⊗ (x ⊕ y) ≡ (x ⊗ x ⊕ y ⊗ y) ⊕ (x ⊗ y ⊕ x ⊗ y)
    ⊗-expand (p , q) (r , s) = R≡ (e₁ d p q r s) (e₂ p q r s)
      where
      e₁ : ∀ d p q r s → (p + r) * (p + r) + d * ((q + s) * (q + s))
           ≡ ((p * p + d * (q * q)) + (r * r + d * (s * s))) + ((p * r + d * (q * s)) + (p * r + d * (q * s)))
      e₁ = solve-∀
      e₂ : ∀ p q r s → (p + r) * (q + s) + (q + s) * (p + r)
           ≡ ((p * q + q * p) + (r * s + s * r)) + ((p * s + q * r) + (p * s + q * r))
      e₂ = solve-∀

    ⊗-comm' : ∀ x y → x ⊗ y ≡ y ⊗ x
    ⊗-comm' (a , b) (c , e) = R≡ (c₁ d a b c e) (c₂ a b c e)
      where
      c₁ : ∀ d a b c e → a * c + d * (b * e) ≡ c * a + d * (e * b)
      c₁ = solve-∀
      c₂ : ∀ a b c e → a * e + b * c ≡ c * b + e * a
      c₂ = solve-∀

    ⊗-assoc : ∀ x y z → (x ⊗ y) ⊗ z ≡ x ⊗ (y ⊗ z)
    ⊗-assoc (a , b) (c , e) (f , g) = R≡ (s₁ d a b c e f g) (s₂ d a b c e f g)
      where
      s₁ : ∀ d a b c e f g → (a * c + d * (b * e)) * f + d * ((a * e + b * c) * g)
           ≡ a * (c * f + d * (e * g)) + d * (b * (c * g + e * f))
      s₁ = solve-∀
      s₂ : ∀ d a b c e f g → (a * c + d * (b * e)) * g + (a * e + b * c) * f
           ≡ a * (c * g + e * f) + b * (c * f + d * (e * g))
      s₂ = solve-∀

    cancel-id : ∀ P Q A D → ((P ⊕ Q) ⊕ (A ⊕ A)) ⊕ ⊖ ((P ⊕ Q) ⊕ (D ⊕ D)) ≡ (A ⊕ ⊖ D) ⊕ (A ⊕ ⊖ D)
    cancel-id (p , p') (q , q') (a , a') (d₁ , d₂) = R≡ (k p q a d₁) (k p' q' a' d₂)
      where
      k : ∀ p q a d → ((p + q) + (a + a)) + - ((p + q) + (d + d)) ≡ (a + - d) + (a + - d)
      k = solve-∀

    nonneg-from : ∀ {a} → NN a → zeroR ≤R a
    nonneg-from {a} h = subst NN (sym (trans (⊕-comm a (⊖ zeroR)) (⊕-identityˡ a))) h

    nonneg-to : ∀ {a} → zeroR ≤R a → NN a
    nonneg-to {a} h = subst NN (trans (⊕-comm a (⊖ zeroR)) (⊕-identityˡ a)) h

    ⊗-sq : ∀ a b → (a ⊗ b) ⊗ (a ⊗ b) ≡ (a ⊗ a) ⊗ (b ⊗ b)
    ⊗-sq a b = trans (⊗-assoc a b (a ⊗ b))
      (trans (cong (a ⊗_) (trans (sym (⊗-assoc b a b)) (trans (cong (_⊗ b) (⊗-comm' b a)) (⊗-assoc a b b))))
        (sym (⊗-assoc a a (b ⊗ b))))

    norm²-add : ∀ v w → norm² (add v w) ≡ norm² v + norm² w + (dot v w + dot v w)
    norm²-add (x₁ , y₁) (x₂ , y₂) = go x₁ y₁ x₂ y₂
      where
      go : ∀ x₁ y₁ x₂ y₂ → (x₁ + x₂) * (x₁ + x₂) + (y₁ + y₂) * (y₁ + y₂)
        ≡ (x₁ * x₁ + y₁ * y₁) + (x₂ * x₂ + y₂ * y₂) + ((x₁ * x₂ + y₁ * y₂) + (x₁ * x₂ + y₁ * y₂))
      go = solve-∀

  -- a is a Euclidean length of v in ℚ[√d].
  record IsLenR (v : Point) (a : R) : Set where
    constructor mkLen
    field
      nonneg : NN a
      square : a ⊗ a ≡ emb (norm² v)
  open IsLenR

  private
    cs-core : ∀ {v w a b} → IsLenR v a → IsLenR w b → zeroR ≤R emb (dot v w) → emb (dot v w) ≤R a ⊗ b
    cs-core {v@(x₁ , y₁)} {w@(x₂ , y₂)} {a} {b} (mkLen na sa) (mkLen nb sb) h =
      sqrt-monotone-R {emb (dot v w)} {a ⊗ b} (nonneg-to {emb (dot v w)} h) (mul-NN {a} {b} na nb) (subst NN (sym eq) (emb-NN (square≥0 (x₁ * y₂ + - (x₂ * y₁)))))
      where
      step₁ : (a ⊗ b) ⊗ (a ⊗ b) ≡ emb (norm² v * norm² w)
      step₁ = trans (⊗-sq a b) (trans (cong₂ _⊗_ sa sb) (emb-⊗ (norm² v) (norm² w)))
      eq : (a ⊗ b) ⊗ (a ⊗ b) ⊕ ⊖ (emb (dot v w) ⊗ emb (dot v w)) ≡ emb ((x₁ * y₂ + - (x₂ * y₁)) * (x₁ * y₂ + - (x₂ * y₁)))
      eq = trans (cong₂ (λ u t → u ⊕ ⊖ t) step₁ (emb-⊗ (dot v w) (dot v w)))
             (cong emb (lagrange x₁ y₁ x₂ y₂))

    -- Cauchy–Schwarz: v·w ≤ ‖v‖‖w‖.
    cauchy : ∀ {v w a b} → IsLenR v a → IsLenR w b → emb (dot v w) ≤R a ⊗ b
    cauchy {v} {w} {a} {b} A B = go (≤R-total (emb (dot v w)) zeroR)
      where
      go : emb (dot v w) ≤R zeroR ⊎ zeroR ≤R emb (dot v w) → emb (dot v w) ≤R a ⊗ b
      go (inj₁ h) = ≤R-trans {emb (dot v w)} {zeroR} {a ⊗ b} h (nonneg-from {a ⊗ b} (mul-NN {a} {b} (nonneg A) (nonneg B)))
      go (inj₂ h) = cs-core A B h

  private
    -- (‖v‖ + ‖w‖)² − ‖v + w‖² = 2 (‖v‖‖w‖ − v·w)
    gap : ∀ {v w a b c} → IsLenR v a → IsLenR w b → IsLenR (add v w) c →
      (a ⊕ b) ⊗ (a ⊕ b) ⊕ ⊖ (c ⊗ c) ≡ (a ⊗ b ⊕ ⊖ emb (dot v w)) ⊕ (a ⊗ b ⊕ ⊖ emb (dot v w))
    gap {v} {w} {a} {b} {c} A B C = eq
      where
      cc : c ⊗ c ≡ (emb (norm² v) ⊕ emb (norm² w)) ⊕ (emb (dot v w) ⊕ emb (dot v w))
      cc = trans (square C) (trans (cong emb (norm²-add v w)) refl)
      xx : (a ⊕ b) ⊗ (a ⊕ b) ≡ (emb (norm² v) ⊕ emb (norm² w)) ⊕ (a ⊗ b ⊕ a ⊗ b)
      xx = trans (⊗-expand a b) (cong (λ u → u ⊕ (a ⊗ b ⊕ a ⊗ b)) (cong₂ _⊕_ (square A) (square B)))
      eq : (a ⊕ b) ⊗ (a ⊕ b) ⊕ ⊖ (c ⊗ c) ≡ (a ⊗ b ⊕ ⊖ emb (dot v w)) ⊕ (a ⊗ b ⊕ ⊖ emb (dot v w))
      eq = trans (cong₂ (λ u t → u ⊕ ⊖ t) xx cc)
             (cancel-id (emb (norm² v)) (emb (norm² w)) (a ⊗ b) (emb (dot v w)))

    mink : ∀ {v w a b c} → IsLenR v a → IsLenR w b → IsLenR (add v w) c → c ≤R a ⊕ b
    mink {v} {w} {a} {b} {c} A B C = sqrt-monotone-R {c} {a ⊕ b} (nonneg C) (add-NN {a} {b} (nonneg A) (nonneg B))
      (subst NN (sym (gap A B C)) (add-NN {a ⊗ b ⊕ ⊖ emb (dot v w)} {a ⊗ b ⊕ ⊖ emb (dot v w)} E E))
      where
      E : NN (a ⊗ b ⊕ ⊖ emb (dot v w))
      E = cauchy A B

    uniq : ∀ {v a b} → IsLenR v a → IsLenR v b → a ≡ b
    uniq {v} {a} {b} (mkLen na sa) (mkLen nb sb) = ≤R-antisym {a} {b} (le na nb eq) (le nb na (sym eq))
      where
      eq : a ⊗ a ≡ b ⊗ b
      eq = trans sa (sym sb)
      le : ∀ {x y} → NN x → NN y → x ⊗ x ≡ y ⊗ y → x ≤R y
      le {x} {y} nx ny e = sqrt-monotone-R nx ny
        (subst NN (sym (trans (cong (λ u → y ⊗ y ⊕ ⊖ u) e) (⊕-inverseʳ (y ⊗ y)))) zero-NN)

    len-zero' : IsLenR (0ℚ , 0ℚ) zeroR
    len-zero' = mkLen zero-NN (cong₂ _,_ (trans (cong (0ℚ +_) (Q.*-zeroʳ d)) refl) refl)

    len-neg' : ∀ {v a} → IsLenR v a → IsLenR (neg v) a
    len-neg' {x , y} (mkLen na sa) = mkLen na (trans sa (cong emb (sym (n x y))))
      where
      n : ∀ x y → (- x) * (- x) + (- y) * (- y) ≡ x * x + y * y
      n = solve-∀

  -- ℚ[√d]-valued Euclidean lengths satisfy the length laws.
  radicalLengths : LengthLaws radicalGroup
  radicalLengths = record
    { IsLen = IsLenR
    ; len-nonneg = λ {v} {a} A → nonneg-from {a} (nonneg A)
    ; len-unique = uniq
    ; len-zero = len-zero'
    ; len-neg = len-neg'
    ; len-triangle = mink }

  private
    sq-zero : ∀ t → t * t ≡ 0ℚ → t ≡ 0ℚ
    sq-zero t h = go (Q.p*q≡0⇒p≡0∨q≡0 {t} {t} h)
      where
      go : t ≡ 0ℚ ⊎ t ≡ 0ℚ → t ≡ 0ℚ
      go (inj₁ z) = z
      go (inj₂ z) = z

  -- ‖v + w‖ = ‖v‖ + ‖w‖ forces v·w = ‖v‖‖w‖ (equality in Cauchy-Schwarz).
  parallel-dot : ∀ {x₁ y₁ x₂ y₂ a b c} →
    IsLenR (x₁ , y₁) a → IsLenR (x₂ , y₂) b → IsLenR (add (x₁ , y₁) (x₂ , y₂)) c →
    c ≡ a ⊕ b → emb (dot (x₁ , y₁) (x₂ , y₂)) ≡ a ⊗ b
  parallel-dot {x₁} {y₁} {x₂} {y₂} {a} {b} {c} A B C c≡ = ab≡
    where
    v = x₁ , y₁
    w = x₂ , y₂
    E : R
    E = a ⊗ b ⊕ ⊖ emb (dot v w)
    NE : NN E
    NE = cauchy A B
    gap0 : E ⊕ E ≡ zeroR
    gap0 = trans (sym (gap A B C))
      (trans (cong (λ u → (a ⊕ b) ⊗ (a ⊕ b) ⊕ ⊖ (u ⊗ u)) c≡) (⊕-inverseʳ ((a ⊕ b) ⊗ (a ⊕ b))))
    E0 : E ≡ zeroR
    E0 = antisym-NN {E} NE (subst NN (sum-zero E E gap0) NE)
    ab≡ : emb (dot v w) ≡ a ⊗ b
    ab≡ = diff-zero {emb (dot v w)} {a ⊗ b} E0

  -- Strict Minkowski law. ‖v + w‖ = ‖v‖ + ‖w‖ forces the cross product
  -- v₁w₂ − w₁v₂ to vanish.
  strict-minkowski : ∀ {x₁ y₁ x₂ y₂ a b c} →
    IsLenR (x₁ , y₁) a → IsLenR (x₂ , y₂) b → IsLenR (add (x₁ , y₁) (x₂ , y₂)) c →
    c ≡ a ⊕ b → x₁ * y₂ + - (x₂ * y₁) ≡ 0ℚ
  strict-minkowski {x₁} {y₁} {x₂} {y₂} {a} {b} A B C c≡ = cross0
    where
    v = x₁ , y₁
    w = x₂ , y₂
    ab≡ : emb (dot v w) ≡ a ⊗ b
    ab≡ = parallel-dot A B C c≡
    sqe : emb (dot v w * dot v w) ≡ emb (norm² v * norm² w)
    sqe = trans (sym (emb-⊗ (dot v w) (dot v w)))
      (trans (cong₂ _⊗_ ab≡ ab≡)
        (trans (⊗-sq a b) (trans (cong₂ _⊗_ (square A) (square B)) (emb-⊗ (norm² v) (norm² w)))))
    eq2 : dot v w * dot v w ≡ norm² v * norm² w
    eq2 = cong proj₁ sqe
    sq0 : (x₁ * y₂ + - (x₂ * y₁)) * (x₁ * y₂ + - (x₂ * y₁)) ≡ 0ℚ
    sq0 = trans (sym (lagrange x₁ y₁ x₂ y₂))
      (trans (cong (λ u → norm² v * norm² w + - u) eq2')  (Q.+-inverseʳ (norm² v * norm² w)))
      where
      eq2' : dot v w * dot v w ≡ norm² v * norm² w
      eq2' = eq2
    cross0 : x₁ * y₂ + - (x₂ * y₁) ≡ 0ℚ
    cross0 = sq-zero (x₁ * y₂ + - (x₂ * y₁)) sq0

  -- Under equality in Minkowski, v·w = ‖v‖‖w‖ ≥ 0.
  strict-minkowski-dot : ∀ {x₁ y₁ x₂ y₂ a b c} →
    IsLenR (x₁ , y₁) a → IsLenR (x₂ , y₂) b → IsLenR (add (x₁ , y₁) (x₂ , y₂)) c →
    c ≡ a ⊕ b → 0ℚ ≤ dot (x₁ , y₁) (x₂ , y₂)
  strict-minkowski-dot {x₁} {y₁} {x₂} {y₂} {a} {b} A B C c≡ =
    emb-reflect (subst NN (sym (parallel-dot A B C c≡)) (mul-NN {a} {b} (nonneg A) (nonneg B)))
    where
    emb-reflect : ∀ {r} → NN (emb r) → 0ℚ ≤ r
    emb-reflect (inj₁ (h , _)) = h
    emb-reflect {r} (inj₂ (_ , h)) = Q.≤-reflexive (sym (sq-zero r (Q.≤-antisym
      (Q.≤-trans h (Q.≤-reflexive (trans (cong (d *_) (Q.*-zeroˡ 0ℚ)) (Q.*-zeroʳ d)))) (square≥0 r))))
