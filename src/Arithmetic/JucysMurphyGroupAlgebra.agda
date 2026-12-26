{-# OPTIONS --safe --without-K #-}
-- Jucys–Murphy elements in the group algebra ℤ[Perm], and their commutation with the low transpositions.
--
-- X_m = Σ_{j<m} (j m) is the formal sum of the transpositions (j m), j < m (`jmE m`). With s = (m m+1) we
-- prove in the ring ℤ[Perm] of `Arithmetic.PermGroupAlgebra`:
--   * `recursionE`:       X_{m+1} ≃ s + s·X_m·s          (Arithmetic.JucysMurphyRecursion, `recursion`, lifted
--                                                         from lists of permutations to the ring identity),
--   * `conj-fixed`:       s_j·X_m·s_j ≃ X_m  for s_j = (j j+1), j+1 < m,
--   * `commutes-low`:     s_j·X_m ≃ X_m·s_j  for j+1 < m,
-- and, for any module over ℤ[Perm] given by an action on a set X (`Arithmetic.PermGroupAlgebra.Action`),
--   * `recursion-action`: X_{m+1}•v ≃ s•v + s•(X_m•(s•v)),
--   * `commutes-low-action`: s_j•(X_m•v) ≃ X_m•(s_j•v).
-- The commutation is the reindexing i ↦ s_j(i) of the terms of X_m: s_j (i m) s_j = (s_j(i) m) for i < m and
-- s_j permutes {0,…,m−1}. The sum is compared as a multiset by evaluation under respecting functionals, so
-- the swap of two summands is the commutativity of ℤ.
-- Example action: `tabAct`, Perm acting on entries of lists of rows (formal tableaux, rows ordered). The
-- tabloid module is the quotient by permuting each row; this quotient is not formalised here.
-- Source: Jucys, Rep. Math. Phys. 5 (1974); Murphy, J. Algebra 69 (1981) 287–297; Okounkov–Vershik,
-- Selecta Math. 2 (1996) 581–605, §2. Not here: X_m commute with X_k, centrality of X_m in ℤ[S_m], and the
-- action on the Young basis (see reports/S8-groupalg-blocker.md).
module Arithmetic.JucysMurphyGroupAlgebra where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _<_; _≤_; s≤s)
open import Data.Nat.Properties using (<⇒≢; <-trans; n<1+n; <⇒≤; ≤-refl; m≤n⇒m<n∨m≡n)
open import Data.Integer.Base using (ℤ; +_; _+_; _*_)
import Data.Integer.Properties as Z
open import Data.Integer.Solver
open +-*-Solver
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Data.List.Base using (List; []; _∷_; map; _++_)
import Data.List.Properties as L
open import Data.List.Relation.Binary.Pointwise using (Pointwise)
open import Data.Product.Base using (_,_; proj₂)
open import Function.Base using (id)
open import Relation.Nullary.Decidable using (Dec; yes; no)
open import Relation.Binary.Structures using (IsEquivalence)
open import Relation.Binary.Bundles using (Setoid)
import Relation.Binary.Reasoning.Setoid as SetoidReasoning
open import Relation.Binary.PropositionalEquality
open import Algebra.Structures using (IsRing)

open import Arithmetic.PermGroupAlgebra
open import Arithmetic.JucysMurphyRecursion using (tr; jm; jm₀; conj; recursion; _≈ₗ_)
open import Data.Nat.Properties using (_≟_)

------------------------------------------------------------------------
-- Transpositions: three evaluation rules and conjugation by an involution

private
  tr-l : ∀ a b → tr a b a ≡ b
  tr-l a b with a ≟ a
  ... | yes _ = refl
  ... | no a≢a = ⊥-elim (a≢a refl)

  tr-r : ∀ a b → b ≢ a → tr a b b ≡ a
  tr-r a b b≢a with b ≟ a
  ... | yes e = ⊥-elim (b≢a e)
  ... | no _ with b ≟ b
  ...   | yes _ = refl
  ...   | no b≢b = ⊥-elim (b≢b refl)

  tr-o : ∀ a b x → x ≢ a → x ≢ b → tr a b x ≡ x
  tr-o a b x x≢a x≢b with x ≟ a
  ... | yes e = ⊥-elim (x≢a e)
  ... | no _ with x ≟ b
  ...   | yes e = ⊥-elim (x≢b e)
  ...   | no _ = refl

-- (a b) is an involution
tr-invol : ∀ a b → a ≢ b → ∀ x → tr a b (tr a b x) ≡ x
tr-invol a b a≢b x = go (x ≟ a) (x ≟ b)
  where
  go : Dec (x ≡ a) → Dec (x ≡ b) → tr a b (tr a b x) ≡ x
  go (yes e) _ = trans (cong (λ z → tr a b (tr a b z)) e)
    (trans (cong (tr a b) (tr-l a b)) (trans (tr-r a b (λ q → a≢b (sym q))) (sym e)))
  go (no _) (yes e) = trans (cong (λ z → tr a b (tr a b z)) e)
    (trans (cong (tr a b) (tr-r a b (λ q → a≢b (sym q)))) (trans (tr-l a b) (sym e)))
  go (no x≢a) (no x≢b) = trans (cong (tr a b) (tr-o a b x x≢a x≢b)) (tr-o a b x x≢a x≢b)

-- s (a b) s = (s a  s b) for an involution s and a ≠ b
conj-tr : ∀ (s : Perm) → (∀ x → s (s x) ≡ x) → ∀ a b → a ≢ b → ∀ x → s (tr a b (s x)) ≡ tr (s a) (s b) x
conj-tr s inv a b a≢b x = go (s x ≟ a) (s x ≟ b)
  where
  sa≢sb : s a ≢ s b
  sa≢sb e = a≢b (trans (sym (inv a)) (trans (cong s e) (inv b)))
  x=sa : s x ≡ a → x ≡ s a
  x=sa e = trans (sym (inv x)) (cong s e)
  go : Dec (s x ≡ a) → Dec (s x ≡ b) → s (tr a b (s x)) ≡ tr (s a) (s b) x
  go (yes e) _ = trans (cong (λ z → s (tr a b z)) e)
    (trans (cong s (tr-l a b)) (sym (trans (cong (tr (s a) (s b)) (x=sa e)) (tr-l (s a) (s b)))))
  go (no _) (yes e) = trans (cong (λ z → s (tr a b z)) e)
    (trans (cong s (tr-r a b (λ q → a≢b (sym q))))
      (sym (trans (cong (tr (s a) (s b)) (x=sa' e)) (tr-r (s a) (s b) (λ q → sa≢sb (sym q))))))
    where x=sa' : s x ≡ b → x ≡ s b
          x=sa' e' = trans (sym (inv x)) (cong s e')
  go (no x≢a) (no x≢b) = trans (cong s (tr-o a b (s x) x≢a x≢b)) (trans (inv x) (sym (tr-o (s a) (s b) x n1 n2)))
    where
    n1 : x ≢ s a
    n1 e = x≢a (trans (cong s e) (inv a))
    n2 : x ≢ s b
    n2 e = x≢b (trans (cong s e) (inv b))

------------------------------------------------------------------------
-- Jucys–Murphy elements as formal sums

gen : Perm → Elt Perm
gen s = (+ 1 , s) ∷ []

mapOne : List Perm → Elt Perm
mapOne [] = []
mapOne (g ∷ gs) = (+ 1 , g) ∷ mapOne gs

jmE : ℕ → Elt Perm
jmE m = mapOne (jm m)

sumP : (Perm → ℤ) → List Perm → ℤ
sumP φ [] = + 0
sumP φ (g ∷ gs) = φ g + sumP φ gs

eval-mapOne : ∀ φ l → eval φ (mapOne l) ≡ sumP φ l
eval-mapOne φ [] = refl
eval-mapOne φ (g ∷ gs) = cong₂ _+_ (Z.*-identityˡ (φ g)) (eval-mapOne φ gs)

sumP-map : ∀ φ (k : Perm → Perm) l → sumP φ (map k l) ≡ sumP (λ g → φ (k g)) l
sumP-map φ k [] = refl
sumP-map φ k (g ∷ gs) = cong (λ z → φ (k g) + z) (sumP-map φ k gs)

sumP-cong : ∀ {φ} → Inv _≈_ φ → ∀ {l l'} → l ≈ₗ l' → sumP φ l ≡ sumP φ l'
sumP-cong i Pointwise.[] = refl
sumP-cong i (e Pointwise.∷ es) = cong₂ _+_ (i e) (sumP-cong i es)

unit : ∀ z → + 1 * z + + 0 ≡ z
unit z = trans (cong (λ w → w + + 0) (Z.*-identityˡ z)) (Z.+-identityʳ z)

-- evaluation of a conjugated sum: s·x·s has the terms s g s
conj-eval : ∀ φ s x → eval φ (gen s ⊛ (x ⊛ gen s)) ≡ eval (λ g → φ (conj s g)) x
conj-eval φ s x =
  trans (trans (eval-bil _∙_ φ (gen s) (x ⊛ gen s)) (unit _))
    (trans (eval-bil _∙_ (λ b → φ (s ∙ b)) x (gen s))
      (eval-ext (λ g → unit (φ (s ∙ (g ∙ s)))) x))

-- X_{m+1} = s + s X_m s in ℤ[Perm]
recursionE : ∀ m → jmE (suc m) ≃ (gen (tr m (suc m)) ++ (gen (tr m (suc m)) ⊛ (jmE m ⊛ gen (tr m (suc m)))))
recursionE m φ i = begin
  eval φ (jmE (suc m))
    ≡⟨ eval-mapOne φ (jm (suc m)) ⟩
  sumP φ (jm (suc m))
    ≡⟨ sumP-cong i (recursion m) ⟩
  φ s + sumP φ (map (conj s) (jm m))
    ≡⟨ cong (λ z → φ s + z) (sumP-map φ (conj s) (jm m)) ⟩
  φ s + sumP (λ g → φ (conj s g)) (jm m)
    ≡⟨ cong₂ _+_ (sym (unit (φ s))) (sym (eval-mapOne (λ g → φ (conj s g)) (jm m))) ⟩
  eval φ (gen s) + eval (λ g → φ (conj s g)) (jmE m)
    ≡⟨ cong (λ z → eval φ (gen s) + z) (sym (conj-eval φ s (jmE m))) ⟩
  eval φ (gen s) + eval φ (gen s ⊛ (jmE m ⊛ gen s))
    ≡⟨ sym (eval-++ φ (gen s) (gen s ⊛ (jmE m ⊛ gen s))) ⟩
  eval φ (gen s ++ (gen s ⊛ (jmE m ⊛ gen s))) ∎
  where
  open ≡-Reasoning
  s : Perm
  s = tr m (suc m)

------------------------------------------------------------------------
-- s_j X_m s_j = X_m for j+1 < m

module Fixed (φ : Perm → ℤ) (i : Inv _≈_ φ) (m j : ℕ) where

  sj : Perm
  sj = tr j (suc j)

  A B C : ℕ → ℤ
  A k = sumP φ (jm₀ k m)
  B k = sumP (λ g → φ (conj sj g)) (jm₀ k m)
  C zero = + 0
  C (suc k) = φ (tr (sj k) m) + C k

  sj-lt : ∀ k → k < j → sj k ≡ k
  sj-lt k k<j = tr-o j (suc j) k (λ e → <⇒≢ k<j e) (λ e → <⇒≢ (<-trans k<j (n<1+n j)) e)

  sj-ge : ∀ k → suc j < k → sj k ≡ k
  sj-ge k h = tr-o j (suc j) k (λ e → <⇒≢ (<-trans (n<1+n j) h) (sym e)) (λ e → <⇒≢ h (sym e))

  sj-invol : ∀ x → sj (sj x) ≡ x
  sj-invol = tr-invol j (suc j) (λ e → <⇒≢ (n<1+n j) e)

  CA-lt : ∀ k → k ≤ j → C k ≡ A k
  CA-lt zero _ = refl
  CA-lt (suc k) h = cong₂ _+_ (cong (λ z → φ (tr z m)) (sj-lt k h)) (CA-lt k (<⇒≤ h))

  CA-j2 : C (suc (suc j)) ≡ A (suc (suc j))
  CA-j2 =
    trans (cong₂ _+_ (cong (λ z → φ (tr z m)) (tr-r j (suc j) (λ e → <⇒≢ (n<1+n j) (sym e))))
                     (cong₂ _+_ (cong (λ z → φ (tr z m)) (tr-l j (suc j))) (CA-lt j ≤-refl)))
      (solve 3 (λ a b c → a :+ (b :+ c) := b :+ (a :+ c)) refl (φ (tr j m)) (φ (tr (suc j) m)) (A j))

  CA-ge : ∀ k → suc (suc j) ≤ k → C k ≡ A k
  CA-ge (suc k) (s≤s h) = go (m≤n⇒m<n∨m≡n h)
    where
    go : suc j < k ⊎ suc j ≡ k → C (suc k) ≡ A (suc k)
    go (inj₂ e) = subst (λ z → C (suc z) ≡ A (suc z)) e CA-j2
    go (inj₁ lt) = cong₂ _+_ (cong (λ z → φ (tr z m)) (sj-ge k lt)) (CA-ge k lt)

  -- the terms of X_m are moved by s_j to the terms of s_j X_m s_j
  BC : suc (suc j) ≤ m → ∀ k → k ≤ m → B k ≡ C k
  BC hm zero _ = refl
  BC hm (suc k) k<m = cong₂ _+_ (i term) (BC hm k (<⇒≤ k<m))
    where
    sm : sj m ≡ m
    sm = sj-ge m hm
    term : ∀ x → conj sj (tr k m) x ≡ tr (sj k) m x
    term x = trans (conj-tr sj sj-invol k m (<⇒≢ k<m) x) (cong (λ z → tr (sj k) z x) sm)

  sum-fixed : suc (suc j) ≤ m → B m ≡ A m
  sum-fixed hm = trans (BC hm m ≤-refl) (CA-ge m hm)

-- s_j X_m s_j = X_m, for s_j = (j j+1) and j+1 < m
conj-fixed : ∀ j m → suc (suc j) ≤ m →
  (gen (tr j (suc j)) ⊛ (jmE m ⊛ gen (tr j (suc j)))) ≃ jmE m
conj-fixed j m hm φ i =
  trans (conj-eval φ sj (jmE m))
    (trans (eval-mapOne (λ g → φ (conj sj g)) (jm m))
      (trans (Fixed.sum-fixed φ i m j hm) (sym (eval-mapOne φ (jm m)))))
  where sj = tr j (suc j)

private
  module R = IsRing isRing

  ≃-setoid : Setoid _ _
  ≃-setoid = record { Carrier = Elt Perm ; _≈_ = _≃_ ; isEquivalence = R.isEquivalence }

-- s_j s_j = 1
gen-invol : ∀ j → (gen (tr j (suc j)) ⊛ gen (tr j (suc j))) ≃ one
gen-invol j φ i =
  trans (trans (eval-bil _∙_ φ (gen sj) (gen sj)) (unit _))
    (trans (unit (φ (sj ∙ sj))) (trans (i (tr-invol j (suc j) (λ e → <⇒≢ (n<1+n j) e))) (sym (unit (φ id)))))
  where sj = tr j (suc j)

-- explicit-argument forms of the ring laws, for use in equational reasoning
private
  refl≃ : ∀ x → x ≃ x
  refl≃ x = R.refl {x}
  sym≃ : ∀ x y → x ≃ y → y ≃ x
  sym≃ x y = R.sym {x} {y}
  ⊛-cong : ∀ x x' y y' → x ≃ x' → y ≃ y' → (x ⊛ y) ≃ (x' ⊛ y')
  ⊛-cong x x' y y' = R.*-cong {x} {x'} {y} {y'}
  ⊛-assoc : ∀ x y z → ((x ⊛ y) ⊛ z) ≃ (x ⊛ (y ⊛ z))
  ⊛-assoc = R.*-assoc

-- X_m commutes with s_j for j+1 < m
commutes-low : ∀ j m → suc (suc j) ≤ m → (gen (tr j (suc j)) ⊛ jmE m) ≃ (jmE m ⊛ gen (tr j (suc j)))
commutes-low j m hm = begin
  s ⊛ X                  ≈⟨ sym≃ ((s ⊛ X) ⊛ one) (s ⊛ X) (⊛-identityʳ (s ⊛ X)) ⟩
  (s ⊛ X) ⊛ one          ≈⟨ ⊛-cong (s ⊛ X) (s ⊛ X) one (s ⊛ s) (refl≃ (s ⊛ X)) (sym≃ (s ⊛ s) one (gen-invol j)) ⟩
  (s ⊛ X) ⊛ (s ⊛ s)      ≈⟨ sym≃ (((s ⊛ X) ⊛ s) ⊛ s) ((s ⊛ X) ⊛ (s ⊛ s)) (⊛-assoc (s ⊛ X) s s) ⟩
  ((s ⊛ X) ⊛ s) ⊛ s      ≈⟨ ⊛-cong ((s ⊛ X) ⊛ s) (s ⊛ (X ⊛ s)) s s (⊛-assoc s X s) (refl≃ s) ⟩
  (s ⊛ (X ⊛ s)) ⊛ s      ≈⟨ ⊛-cong (s ⊛ (X ⊛ s)) X s s (conj-fixed j m hm) (refl≃ s) ⟩
  X ⊛ s                  ∎
  where
  open SetoidReasoning ≃-setoid
  s = gen (tr j (suc j))
  X = jmE m

------------------------------------------------------------------------
-- Action on formal tableaux: Perm acts on the entries of a list of rows

map-comp : ∀ {A B C : Set} (f : B → C) (g : A → B) xs → map (λ x → f (g x)) xs ≡ map f (map g xs)
map-comp f g [] = refl
map-comp f g (x ∷ xs) = cong (f (g x) ∷_) (map-comp f g xs)

Tableaux : Set
Tableaux = List (List ℕ)

tabAct : Perm → Tableaux → Tableaux
tabAct g = map (map g)

module Tab = Action {Tableaux} _≡_ (λ _ → refl) tabAct
  (λ {g} {g'} {t} {t'} e r → trans (cong (tabAct g) r) (L.map-cong (λ row → L.map-cong e row) t'))
  (λ t → trans (L.map-cong L.map-id t) (L.map-id t))
  (λ g h t → trans (L.map-cong (λ row → map-comp g h row) t) (map-comp (map g) (map h) t))

private
  open Tab using (_•_)
  module AG = AdditiveGroup {Tableaux} _≡_

  cong++ : ∀ {x x' y y' : Elt Tableaux} → Eq _≡_ x x' → Eq _≡_ y y' → Eq _≡_ (x ++ y) (x' ++ y')
  cong++ {x} {x'} {y} {y'} = AG.++-cong {x} {x'} {y} {y'}

  tab-setoid : Setoid _ _
  tab-setoid = record { Carrier = Elt Tableaux ; _≈_ = Eq _≡_ ; isEquivalence = AG.≃-isEquivalence }

  rf : ∀ (x : Elt Tableaux) → Eq _≡_ x x
  rf x = IsEquivalence.refl AG.≃-isEquivalence {x}

  symT : ∀ (x y : Elt Tableaux) → Eq _≡_ x y → Eq _≡_ y x
  symT x y = IsEquivalence.sym AG.≃-isEquivalence {x} {y}

-- X_{m+1} v = s v + s X_m s v, for every formal sum v of tableaux
recursion-action : ∀ m (v : Elt Tableaux) →
  Eq _≡_ (jmE (suc m) • v) ((gen (tr m (suc m)) • v) ++ (gen (tr m (suc m)) • (jmE m • (gen (tr m (suc m)) • v))))
recursion-action m v = begin
  jmE (suc m) • v                                   ≈⟨ Tab.•-cong {jmE (suc m)} {s ++ (s ⊛ (X ⊛ s))} {v} {v} (recursionE m) (rf v) ⟩
  (s ++ (s ⊛ (X ⊛ s))) • v                          ≈⟨ Tab.•-distribʳ s (s ⊛ (X ⊛ s)) v ⟩
  (s • v) ++ ((s ⊛ (X ⊛ s)) • v)                    ≈⟨ cong++ {s • v} {s • v} {(s ⊛ (X ⊛ s)) • v} {s • ((X ⊛ s) • v)} (rf (s • v)) (Tab.•-assoc s (X ⊛ s) v) ⟩
  (s • v) ++ (s • ((X ⊛ s) • v))                    ≈⟨ cong++ {s • v} {s • v} {s • ((X ⊛ s) • v)} {s • (X • (s • v))} (rf (s • v)) (Tab.•-cong {s} {s} {(X ⊛ s) • v} {X • (s • v)} (refl≃ s) (Tab.•-assoc X s v)) ⟩
  (s • v) ++ (s • (X • (s • v)))                    ∎
  where
  open SetoidReasoning tab-setoid
  s = gen (tr m (suc m))
  X = jmE m

-- s_j X_m v = X_m s_j v for j+1 < m
commutes-low-action : ∀ j m → suc (suc j) ≤ m → ∀ (v : Elt Tableaux) →
  Eq _≡_ (gen (tr j (suc j)) • (jmE m • v)) (jmE m • (gen (tr j (suc j)) • v))
commutes-low-action j m hm v = begin
  s • (X • v)    ≈⟨ symT ((s ⊛ X) • v) (s • (X • v)) (Tab.•-assoc s X v) ⟩
  (s ⊛ X) • v    ≈⟨ Tab.•-cong {s ⊛ X} {X ⊛ s} {v} {v} (commutes-low j m hm) (rf v) ⟩
  (X ⊛ s) • v    ≈⟨ Tab.•-assoc X s v ⟩
  X • (s • v)    ∎
  where
  open SetoidReasoning tab-setoid
  s = gen (tr j (suc j))
  X = jmE m
