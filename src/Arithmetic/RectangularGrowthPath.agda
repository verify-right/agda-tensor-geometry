{-# OPTIONS --safe --without-K #-}
-- Growth paths of a rectangle and standard tableaux.
--
-- Shape a × k with d boxes.  A growth path t : SYT d (rect a k) and a standard tableau s : StdTab a k are two descriptions of
-- one filling: the box in row r and column c gets the number of steps before it, or the entry s(c, r).
--
-- Results.
--   * `toTableau`, `toTableau-entry`:  the tableau with the entries of a path.
--   * `fromTableau`, `fromTableau-entry`:  the path with the entries of a tableau.
--   * `from-to`, `to-from`:  these maps are inverse to each other, for equality of paths and of the entries of tableaux.
--   * `swap⇒raising`:  if `Swap t u`, then t = u, or `toTableau u` arises from `toTableau t` by a raising exchange
--     (`Arithmetic.SeminormalProduct.Raising`), or the reverse.
--   * `raising⇒swap`:  a raising exchange from `toTableau t` to `toTableau u` is a swap of t and u.
-- The proofs specialise `Arithmetic.GrowthPathFilling` and `Arithmetic.GrowthPathExchange` to ν = (k, …, k).
module Arithmetic.RectangularGrowthPath where

open import Data.Nat.Base as ℕ using (ℕ; suc)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin; toℕ; fromℕ<; _<_)
open import Data.Fin.Properties using (toℕ-injective; toℕ<n; toℕ-fromℕ<; fromℕ<-toℕ; _≟_)
open import Data.Vec.Base using (lookup; replicate)
open import Data.Vec.Properties using (lookup-replicate)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬_; Dec; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst; subst₂)
open import Tensor.WordBasis using (Perm)
open import Tensor.SpechtColumns using (size)
open import Arithmetic.AdjacentSwap using (swap; swap-x; swap-y; swap-other)
open import Arithmetic.SpechtVector using (box) renaming (rect to columns)
open import Arithmetic.SpechtStandard using (StdTab; tab; col-inc; row-inc; _≈π_; box-col-injective)
open import Arithmetic.SeminormalProduct using (col; row; box-col-row; col-box; row-box; Raising)
import Arithmetic.StandardTableauPaths as Paths
open import Arithmetic.YoungDiagram using (SYT)
open import Arithmetic.SYTConnect using (Swap)
open import Arithmetic.RectangularSYT using (rect)
open import Arithmetic.GrowthPathFilling
open import Arithmetic.GrowthPathExchange

module _ {a k : ℕ} where
  private
    d = size (columns a k)

    b[_,_] : Fin k → Fin a → Fin d
    b[ c , r ] = box {a} {k} c r

    value : StdTab a k → Fin d → Fin d
    value s = Perm.π (tab s)

    inside : ∀ {r : Fin a} (c : Fin k) → toℕ c ℕ.< lookup (replicate a k) r
    inside {r} c = subst (toℕ c ℕ.<_) (sym (lookup-replicate r k)) (toℕ<n c)

    -- A column index of the rectangle is an element of Fin k.
    column : ∀ {r : Fin a} {j} → j ℕ.< lookup (replicate a k) r → Σ (Fin k) (λ c → toℕ c ≡ j)
    column {r} {j} lt = fromℕ< lt′ , toℕ-fromℕ< lt′
      where
      lt′ : j ℕ.< k
      lt′ = subst (j ℕ.<_) (lookup-replicate r k) lt

    by-box : (P : Fin d → Set) → (∀ c r → P b[ c , r ]) → ∀ b → P b
    by-box P h b = subst P (box-col-row {a} {k} b) (h (col {a} {k} b) (row {a} {k} b))

  ----------------------------------------------------------------------
  -- From fillings to tableaux

  module _ {E : Filling a} (F : IsFilling d (replicate a k) E) where
    private
      module F = IsFilling F

      π : Fin d → Fin d
      π b = fromℕ< (F.bound (inside {row {a} {k} b} (col {a} {k} b)))

      π-value : ∀ c r → toℕ (π b[ c , r ]) ≡ E r (toℕ c)
      π-value c r = trans (toℕ-fromℕ< _) (cong₂ (λ r′ c′ → E r′ (toℕ c′)) (row-box {a} {k} c r) (col-box {a} {k} c r))

      preimage : ∀ i → Σ (Fin d) (λ b → π b ≡ i)
      preimage i = go (F.onto (toℕ<n i))
        where
        go : (Σ (Fin a) λ r → Σ ℕ λ j → j ℕ.< lookup (replicate a k) r × E r j ≡ toℕ i) → Σ (Fin d) (λ b → π b ≡ i)
        go (r , j , lt , e) = b[ proj₁ (column {r} lt) , r ] ,
          toℕ-injective (trans (π-value (proj₁ (column {r} lt)) r) (trans (cong (E r) (proj₂ (column {r} lt))) e))

      π-injective : ∀ b b′ → π b ≡ π b′ → b ≡ b′
      π-injective = by-box (λ b → ∀ b′ → π b ≡ π b′ → b ≡ b′) (λ c r → by-box (λ b′ → π b[ c , r ] ≡ π b′ → b[ c , r ] ≡ b′) (λ c′ r′ e →
        same (F.injective (inside {r} c) (inside {r′} c′) (trans (sym (π-value c r)) (trans (cong toℕ e) (π-value c′ r′))))))
        where
        same : ∀ {c c′ r r′} → r ≡ r′ × toℕ c ≡ toℕ c′ → b[ c , r ] ≡ b[ c′ , r′ ]
        same (p , q) = cong₂ b[_,_] (toℕ-injective q) p

    tableau : StdTab a k
    tableau = record
      { tab = record { π = π ; π⁻¹ = λ i → proj₁ (preimage i) ; π⁻¹π = λ b → π-injective _ b (proj₂ (preimage (π b))) ; ππ⁻¹ = λ i → proj₂ (preimage i) }
      ; col-inc = λ c r r′ lt → subst₂ ℕ._<_ (sym (π-value c r)) (sym (π-value c r′)) (F.down lt (inside {r′} c))
      ; row-inc = λ r c c′ lt → subst₂ ℕ._<_ (sym (π-value c r)) (sym (π-value c′ r)) (F.right lt (inside {r} c′)) }

    tableau-value : ∀ c r → toℕ (value tableau b[ c , r ]) ≡ E r (toℕ c)
    tableau-value = π-value

  toTableau : SYT d (rect a k) → StdTab a k
  toTableau t = tableau (filling t)

  toTableau-entry : ∀ t c r → toℕ (value (toTableau t) b[ c , r ]) ≡ entry t r (toℕ c)
  toTableau-entry t = tableau-value (filling t)

  ----------------------------------------------------------------------
  -- From tableaux to paths

  module _ (s : StdTab a k) where
    private
      -- The entry s(j, r), and 0 outside the rectangle.
      at : ∀ {j} → Fin a → Dec (j ℕ.< k) → ℕ
      at r (yes lt) = toℕ (value s b[ fromℕ< lt , r ])
      at r (no _) = 0

    values : Filling a
    values r j = at r (j NP.<? k)

    values-entry : ∀ c r → values r (toℕ c) ≡ toℕ (value s b[ c , r ])
    values-entry c r = go (toℕ c NP.<? k)
      where
      go : (p : Dec (toℕ c ℕ.< k)) → at r p ≡ toℕ (value s b[ c , r ])
      go (yes lt) = cong (λ c′ → toℕ (value s b[ c′ , r ])) (fromℕ<-toℕ c lt)
      go (no n) = ⊥-elim (n (toℕ<n c))

    values-filling : IsFilling d (replicate a k) values
    values-filling = record
      { bound = λ {r} lt → bound r (column {r} lt)
      ; right = λ {r} l lt → right r (column {r} (NP.<-trans l lt)) (column {r} lt) l
      ; down = λ {r} {q} l lt → down (column {q} lt) l
      ; injective = λ {r} {q} lt lt′ → injective (column {r} lt) (column {q} lt′)
      ; onto = onto }
      where
      bound : ∀ r {j} → Σ (Fin k) (λ c → toℕ c ≡ j) → values r j ℕ.< d
      bound r (c , refl) = subst (ℕ._< d) (sym (values-entry c r)) (toℕ<n _)
      right : ∀ r {j j′} → Σ (Fin k) (λ c → toℕ c ≡ j) → Σ (Fin k) (λ c → toℕ c ≡ j′) → j ℕ.< j′ → values r j ℕ.< values r j′
      right r (c , refl) (c′ , refl) l = subst₂ ℕ._<_ (sym (values-entry c r)) (sym (values-entry c′ r)) (row-inc s r c c′ l)
      down : ∀ {r q j} → Σ (Fin k) (λ c → toℕ c ≡ j) → r < q → values r j ℕ.< values q j
      down {r} {q} (c , refl) l = subst₂ ℕ._<_ (sym (values-entry c r)) (sym (values-entry c q)) (col-inc s c r q l)
      injective : ∀ {r q j j′} → Σ (Fin k) (λ c → toℕ c ≡ j) → Σ (Fin k) (λ c → toℕ c ≡ j′) → values r j ≡ values q j′ → r ≡ q × j ≡ j′
      injective {r} {q} (c , refl) (c′ , refl) e = trans (sym (row-box {a} {k} c r)) (trans (cong (row {a} {k}) same) (row-box {a} {k} c′ q)) ,
          cong toℕ (box-col-injective {a} {k} same)
        where
        same : b[ c , r ] ≡ b[ c′ , q ]
        same = Paths.entry-injective a k s (toℕ-injective (trans (sym (values-entry c r)) (trans e (values-entry c′ q))))
      onto : ∀ {i} → i ℕ.< d → Σ (Fin a) λ r → Σ ℕ λ j → j ℕ.< lookup (replicate a k) r × values r j ≡ i
      onto {i} lt = r , toℕ c , inside {r} c , trans (values-entry c r) (trans (cong (λ z → toℕ (value s z)) (box-col-row {a} {k} b))
          (trans (cong toℕ (Perm.ππ⁻¹ (tab s) (fromℕ< lt))) (toℕ-fromℕ< lt)))
        where
        b = Perm.π⁻¹ (tab s) (fromℕ< lt)
        c = col {a} {k} b
        r = row {a} {k} b

    fromTableau : SYT d (rect a k)
    fromTableau = build d (rect a k) values-filling

    fromTableau-entry : ∀ c r → entry fromTableau r (toℕ c) ≡ toℕ (value s b[ c , r ])
    fromTableau-entry c r = trans (entry-build d (rect a k) values-filling (inside {r} c)) (values-entry c r)

  ----------------------------------------------------------------------
  -- The two maps are inverse

  to-from : ∀ s → toTableau (fromTableau s) ≈π s
  to-from s = by-box (λ b → value (toTableau (fromTableau s)) b ≡ value s b)
    (λ c r → toℕ-injective (trans (toTableau-entry (fromTableau s) c r) (fromTableau-entry s c r)))

  private
    agree : ∀ (t u : SYT d (rect a k)) → (∀ c r → entry t r (toℕ c) ≡ entry u r (toℕ c)) → t ≡ u
    agree t u h = unique t u (λ {r} lt → at r (column {r} lt))
      where
      at : ∀ r {j} → Σ (Fin k) (λ c → toℕ c ≡ j) → entry t r j ≡ entry u r j
      at r (c , refl) = h c r

  from-to : ∀ t → fromTableau (toTableau t) ≡ t
  from-to t = agree (fromTableau (toTableau t)) t (λ c r → trans (fromTableau-entry (toTableau t) c r) (toTableau-entry t c r))

  ----------------------------------------------------------------------
  -- Exchanges

  exchange⇒raising : ∀ t u → Exchange (replicate a k) (entry t) (entry u) → Raising (toTableau t) (toTableau u)
  exchange⇒raising t u X = go (column {X.r} X.in-upper) (column {X.s} X.in-lower)
    where
    module X = Exchange X
    T U : Fin d → Fin d
    T = value (toTableau t)
    U = value (toTableau u)
    go : Σ (Fin k) (λ c → toℕ c ≡ X.c) → Σ (Fin k) (λ c → toℕ c ≡ X.e) → Raising (toTableau t) (toTableau u)
    go (c , p) (e , q) = record { x = x ; y = y ; next = next ; c = c ; e = e ; r = X.r ; s = X.s ; right = subst₂ ℕ._<_ (sym q) (sym p) X.leftward
      ; above = X.above ; at-x = refl ; at-y = refl ; entries = by-box (λ b → U b ≡ swap x y (T b)) (λ c′ r′ → entries c′ r′ (b[ c′ , r′ ] ≟ b[ c , X.r ]) (b[ c′ , r′ ] ≟ b[ e , X.s ])) }
      where
      x y : Fin d
      x = T b[ c , X.r ]
      y = T b[ e , X.s ]
      x-value : toℕ x ≡ X.x
      x-value = trans (toTableau-entry t c X.r) (trans (cong (entry t X.r) p) X.upper)
      y-value : toℕ y ≡ suc X.x
      y-value = trans (toTableau-entry t e X.s) (trans (cong (entry t X.s) q) X.lower)
      next : toℕ y ≡ suc (toℕ x)
      next = trans y-value (cong suc (sym x-value))
      entries : ∀ c′ r′ → Dec (b[ c′ , r′ ] ≡ b[ c , X.r ]) → Dec (b[ c′ , r′ ] ≡ b[ e , X.s ]) → U b[ c′ , r′ ] ≡ swap x y (T b[ c′ , r′ ])
      entries c′ r′ (yes h) _ = trans (cong U h) (trans (toℕ-injective (trans (toTableau-entry u c X.r) (trans (cong (entry u X.r) p) (trans X.upper′ (sym y-value)))))
        (sym (trans (cong (λ b → swap x y (T b)) h) (swap-x next))))
      entries c′ r′ (no _) (yes h) = trans (cong U h) (trans (toℕ-injective (trans (toTableau-entry u e X.s) (trans (cong (entry u X.s) q) (trans X.lower′ (sym x-value)))))
        (sym (trans (cong (λ b → swap x y (T b)) h) (swap-y next))))
      entries c′ r′ (no n) (no n′) = trans (toℕ-injective (trans (toTableau-entry u c′ r′) (trans (sym (X.others (inside {r′} c′)
          (λ (i , j) → n (cong₂ b[_,_] (toℕ-injective (trans j (sym p))) i)) (λ (i , j) → n′ (cong₂ b[_,_] (toℕ-injective (trans j (sym q))) i))))
          (sym (toTableau-entry t c′ r′)))))
        (sym (swap-other next (λ i → n (Paths.entry-injective a k (toTableau t) i)) (λ i → n′ (Paths.entry-injective a k (toTableau t) i))))

  raising⇒exchange : ∀ t u → Raising (toTableau t) (toTableau u) → Exchange (replicate a k) (entry t) (entry u)
  raising⇒exchange t u E = record { x = toℕ x ; r = r ; s = s ; c = toℕ c ; e = toℕ e ; above = above ; leftward = right
    ; in-upper = inside {r} c ; in-lower = inside {s} e
    ; upper = trans (sym (toTableau-entry t c r)) (cong toℕ at-x)
    ; lower = trans (sym (toTableau-entry t e s)) (trans (cong toℕ at-y) next)
    ; upper′ = trans (sym (toTableau-entry u c r)) (trans (cong toℕ (trans (entries b[ c , r ]) (trans (cong (swap x y) at-x) (swap-x next)))) next)
    ; lower′ = trans (sym (toTableau-entry u e s)) (cong toℕ (trans (entries b[ e , s ]) (trans (cong (swap x y) at-y) (swap-y next))))
    ; others = λ {q} lt → others q (column {q} lt) }
    where
    open Raising E
    others : ∀ q {j} → Σ (Fin k) (λ c′ → toℕ c′ ≡ j) → ¬ (q ≡ r × j ≡ toℕ c) → ¬ (q ≡ s × j ≡ toℕ e) → entry t q j ≡ entry u q j
    others q (c′ , refl) h h′ = trans (sym (toTableau-entry t c′ q)) (trans (cong toℕ (sym (trans (entries b[ c′ , q ])
        (swap-other next (λ i → h (boxes (trans i (sym at-x)))) (λ i → h′ (boxes (trans i (sym at-y)))))))) (toTableau-entry u c′ q))
      where
      boxes : ∀ {c″ r″} → value (toTableau t) b[ c′ , q ] ≡ value (toTableau t) b[ c″ , r″ ] → q ≡ r″ × toℕ c′ ≡ toℕ c″
      boxes {c″} {r″} i = trans (sym (row-box {a} {k} c′ q)) (trans (cong (row {a} {k}) same) (row-box {a} {k} c″ r″)) , cong toℕ (box-col-injective {a} {k} same)
        where
        same : b[ c′ , q ] ≡ b[ c″ , r″ ]
        same = Paths.entry-injective a k (toTableau t) i

  swap⇒raising : ∀ {t u : SYT d (rect a k)} → Swap t u → t ≡ u ⊎ Raising (toTableau t) (toTableau u) ⊎ Raising (toTableau u) (toTableau t)
  swap⇒raising {t} {u} S = go (swap⇒exchange S)
    where
    go : t ≡ u ⊎ Exchange (replicate a k) (entry t) (entry u) ⊎ Exchange (replicate a k) (entry u) (entry t) → _
    go (inj₁ e) = inj₁ e
    go (inj₂ (inj₁ X)) = inj₂ (inj₁ (exchange⇒raising t u X))
    go (inj₂ (inj₂ X)) = inj₂ (inj₂ (exchange⇒raising u t X))

  raising⇒swap : ∀ t u → Raising (toTableau t) (toTableau u) → Swap t u
  raising⇒swap t u E = exchange⇒swap t u (raising⇒exchange t u E)
