{-# OPTIONS --safe --without-K #-}

-- The number of permutations that preserve a colouring.
--
-- Let f, g : Fin n → ℕ have the same number of points of every colour c, and let all colours of g be below B.
-- `matching-count`: exactly ∏_{c < B} m_c! permutations ρ satisfy f(ρ x) = g(x) for all x, where m_c is the number
-- of x with g(x) = c (`multiplicity`).  For f = g these permutations form a Young subgroup.  Applications:
--   * `columnGroup-order`: the order of the column group of a tableau given by the positions of its entries;
--   * `column-multiplicity`: column c of a shape has `colLen cs c` cells.
--
-- Proof.  By induction on n.  The point ρ(0) = j is one of the m_{g(0)} points with f(j) = g(0).  Removing 0 and j
-- leaves f and g with the same multiplicities, and m_{g(0)} is smaller by one.
--
-- Reference: B. E. Sagan, The Symmetric Group (2nd ed., 2001), §2.1.

module Arithmetic.YoungSubgroupOrder where

import Algebra.Properties.CommutativeMonoid.Sum as Sum
open import Data.Fin.Base as Fin using (Fin; zero; suc; punchIn; _↑ˡ_; _↑ʳ_)
import Data.Fin.Permutation as FP
open FP using (Permutation; insert; _⟨$⟩ʳ_; _⟨$⟩ˡ_)
import Data.Fin.Properties as FinP
open import Data.List.Base using ([]; _∷_; _++_; map; filter; length; tabulate; product)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _!; _<_; s≤s; z≤n)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (_×_; _,_; proj₁)
open import Function.Base using (_∘_)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst; module ≡-Reasoning)
open import Relation.Nullary using (¬_; Dec; yes; no)

open import Arithmetic.ColumnGroup using (ColumnGroup)
open import Arithmetic.ColumnReadOrder using (size; cell)
open import Arithmetic.DecidableCount using (flag; flag-yes; flag-no; #)
open import Arithmetic.GarnirTableau using (colOf)
open import Arithmetic.GarnirWiring using (colLen)
open import Arithmetic.PermutationEnumeration using (allPerms; blocks)
open import Arithmetic.SignedPermutationList using (sp)
open import Arithmetic.TableauBlocks using (cell-↑ˡ; cell-↑ʳ)

private
  module N = Sum ℕP.+-0-commutativeMonoid

------------------------------------------------------------------------
-- Products over the colours

-- ∏_{c < B} h(c)
productBelow : ℕ → (ℕ → ℕ) → ℕ
productBelow zero    h = 1
productBelow (suc B) h = h 0 * productBelow B (h ∘ suc)

productBelow-cong : ∀ B {h k : ℕ → ℕ} → (∀ c → h c ≡ k c) → productBelow B h ≡ productBelow B k
productBelow-cong zero    e = refl
productBelow-cong (suc B) e = cong₂ _*_ (e 0) (productBelow-cong B (e ∘ suc))

productBelow-ones : ∀ B {h : ℕ → ℕ} → (∀ c → h c ≡ 1) → productBelow B h ≡ 1
productBelow-ones zero    e = refl
productBelow-ones (suc B) e = cong₂ _*_ (e 0) (productBelow-ones B (e ∘ suc))

-- two products that differ in one factor
productBelow-change : ∀ B {h k : ℕ → ℕ} c w → c < B → h c ≡ w * k c → (∀ d → d ≢ c → h d ≡ k d) →
  productBelow B h ≡ w * productBelow B k
productBelow-change (suc B) {h} {k} zero w _ here other = trans
  (cong₂ _*_ here (productBelow-cong B (λ d → other (suc d) (λ ()))))
  (ℕP.*-assoc w (k 0) (productBelow B (k ∘ suc)))
productBelow-change (suc B) {h} {k} (suc c) w (s≤s lt) here other = trans
  (cong₂ _*_ (other 0 (λ ())) (productBelow-change B c w lt here (λ d ne → other (suc d) (ne ∘ ℕP.suc-injective))))
  (trans (sym (ℕP.*-assoc (k 0) w rest)) (trans (cong (_* rest) (ℕP.*-comm (k 0) w)) (ℕP.*-assoc w (k 0) rest)))
  where
  rest : ℕ
  rest = productBelow B (k ∘ suc)

------------------------------------------------------------------------
-- Lengths of filtered lists

private
  module _ {A : Set} {P : A → Set} (P? : ∀ a → Dec (P a)) where

    filter-cons : ∀ a l → length (filter P? (a ∷ l)) ≡ flag (P? a) + length (filter P? l)
    filter-cons a l with P? a
    ... | yes _ = refl
    ... | no _  = refl

    filter-++ : ∀ l k → length (filter P? (l ++ k)) ≡ length (filter P? l) + length (filter P? k)
    filter-++ []      k = refl
    filter-++ (a ∷ l) k = trans (filter-cons a (l ++ k)) (trans (cong (flag (P? a) +_) (filter-++ l k))
      (trans (sym (ℕP.+-assoc (flag (P? a)) (length (filter P? l)) (length (filter P? k))))
        (cong (_+ length (filter P? k)) (sym (filter-cons a l)))))

  flag-cong : ∀ {P Q : Set} (d : Dec P) (e : Dec Q) → (P → Q) → (Q → P) → flag d ≡ flag e
  flag-cong (yes p) e f g = sym (flag-yes e (f p))
  flag-cong (no ¬p) e f g = sym (flag-no e (¬p ∘ g))

  filter-map : ∀ {A B : Set} {P : B → Set} {Q : A → Set} (P? : ∀ b → Dec (P b)) (Q? : ∀ a → Dec (Q a)) (h : A → B) →
    (∀ a → P (h a) → Q a) → (∀ a → Q a → P (h a)) → ∀ l → length (filter P? (map h l)) ≡ length (filter Q? l)
  filter-map P? Q? h f g []      = refl
  filter-map P? Q? h f g (a ∷ l) = trans (filter-cons P? (h a) (map h l))
    (trans (cong₂ _+_ (flag-cong (P? (h a)) (Q? a) (f a) (g a)) (filter-map P? Q? h f g l)) (sym (filter-cons Q? a l)))

  filter-none : ∀ {A B : Set} {P : B → Set} (P? : ∀ b → Dec (P b)) (h : A → B) → (∀ a → ¬ P (h a)) →
    ∀ l → length (filter P? (map h l)) ≡ 0
  filter-none P? h none []      = refl
  filter-none P? h none (a ∷ l) = trans (filter-cons P? (h a) (map h l))
    (cong₂ _+_ (flag-no (P? (h a)) (none a)) (filter-none P? h none l))

------------------------------------------------------------------------
-- Matchings of two colourings

-- the number of points of colour c
multiplicity : ∀ {n} → (Fin n → ℕ) → ℕ → ℕ
multiplicity f c = # (λ x → f x ℕP.≟ c)

Matching : ∀ {n} → (Fin n → ℕ) → (Fin n → ℕ) → Permutation n n → Set
Matching f g ρ = ∀ x → f (ρ ⟨$⟩ʳ x) ≡ g x

matching? : ∀ {n} (f g : Fin n → ℕ) ρ → Dec (Matching f g ρ)
matching? f g ρ = FinP.all? (λ x → f (ρ ⟨$⟩ʳ x) ℕP.≟ g x)

private
  multiplicity-remove : ∀ {n} (f : Fin (suc n) → ℕ) j c →
    multiplicity f c ≡ flag (f j ℕP.≟ c) + multiplicity (f ∘ punchIn j) c
  multiplicity-remove f j c = N.sum-remove {i = j} (λ x → flag (f x ℕP.≟ c))

  module _ {n : ℕ} (f g : Fin (suc n) → ℕ) where

    extend : ∀ j → f j ≡ g zero → ∀ ρ → Matching (f ∘ punchIn j) (g ∘ suc) ρ → Matching f g (insert zero j ρ)
    extend j e ρ h zero    = e
    extend j e ρ h (suc x) = trans (cong f (FP.insert-punchIn zero j ρ x)) (h x)

    restrict : ∀ j ρ → Matching f g (insert zero j ρ) → Matching (f ∘ punchIn j) (g ∘ suc) ρ
    restrict j ρ h x = trans (cong f (sym (FP.insert-punchIn zero j ρ x))) (h (suc x))

    block-count : ∀ L K → (∀ j → f j ≡ g zero → length (filter (matching? (f ∘ punchIn j) (g ∘ suc)) L) ≡ K) →
      ∀ j → length (filter (matching? f g) (map (insert zero j) L)) ≡ flag (f j ℕP.≟ g zero) * K
    block-count L K h j = go (f j ℕP.≟ g zero)
      where
      go : (d : Dec (f j ≡ g zero)) → length (filter (matching? f g) (map (insert zero j) L)) ≡ flag d * K
      go (yes e) = trans (filter-map (matching? f g) (matching? (f ∘ punchIn j) (g ∘ suc)) (insert zero j)
        (restrict j) (extend j e) L) (trans (h j e) (sym (ℕP.*-identityˡ K)))
      go (no ne) = filter-none (matching? f g) (insert zero j) (λ ρ m → ne (m zero)) L

    blocks-count : ∀ L K → (∀ j → f j ≡ g zero → length (filter (matching? (f ∘ punchIn j) (g ∘ suc)) L) ≡ K) →
      ∀ {m} (js : Fin m → Fin (suc n)) →
      length (filter (matching? f g) (blocks L (tabulate js))) ≡ N.sum (λ i → flag (f (js i) ℕP.≟ g zero)) * K
    blocks-count L K h {zero}  js = refl
    blocks-count L K h {suc m} js = trans
      (filter-++ (matching? f g) (map (insert zero (js zero)) L) (blocks L (tabulate (js ∘ suc))))
      (trans (cong₂ _+_ (block-count L K h (js zero)) (blocks-count L K h (js ∘ suc)))
        (sym (ℕP.*-distribʳ-+ K (flag (f (js zero) ℕP.≟ g zero)) (N.sum (λ i → flag (f (js (suc i)) ℕP.≟ g zero))))))

matching-count : ∀ {n} (f g : Fin n → ℕ) B → (∀ c → multiplicity f c ≡ multiplicity g c) → (∀ x → g x < B) →
  length (filter (matching? f g) (allPerms n)) ≡ productBelow B (λ c → multiplicity g c !)
matching-count {zero} f g B same bound = trans
  (trans (filter-cons (matching? f g) FP.id []) (cong (_+ 0) (flag-yes (matching? f g FP.id) (λ ()))))
  (sym (productBelow-ones B (λ _ → refl)))
matching-count {suc n} f g B same bound = begin
  length (filter (matching? f g) (allPerms (suc n)))
    ≡⟨ blocks-count f g (allPerms n) K tail (λ i → i) ⟩
  multiplicity f (g zero) * K
    ≡⟨ cong (_* K) (same (g zero)) ⟩
  multiplicity g (g zero) * K
    ≡⟨ productBelow-change B (g zero) (multiplicity g (g zero)) (bound zero) first other ⟨
  productBelow B (λ c → multiplicity g c !) ∎
  where
  open ≡-Reasoning
  K : ℕ
  K = productBelow B (λ c → multiplicity (g ∘ suc) c !)

  tail : ∀ j → f j ≡ g zero → length (filter (matching? (f ∘ punchIn j) (g ∘ suc)) (allPerms n)) ≡ K
  tail j e = matching-count (f ∘ punchIn j) (g ∘ suc) B
    (λ c → ℕP.+-cancelˡ-≡ (flag (g zero ℕP.≟ c)) _ _
      (trans (cong (λ a → flag (a ℕP.≟ c) + multiplicity (f ∘ punchIn j) c) (sym e))
        (trans (sym (multiplicity-remove f j c)) (same c))))
    (bound ∘ suc)

  factorial-step : ∀ a m k → a ≡ 1 → m ≡ a + k → m ! ≡ m * (k !)
  factorial-step a m k refl refl = refl

  first : multiplicity g (g zero) ! ≡ multiplicity g (g zero) * (multiplicity (g ∘ suc) (g zero) !)
  first = factorial-step (flag (g zero ℕP.≟ g zero)) _ _ (flag-yes (g zero ℕP.≟ g zero) refl) refl

  other : ∀ d → d ≢ g zero → multiplicity g d ! ≡ multiplicity (g ∘ suc) d !
  other d ne = cong (λ a → (a + multiplicity (g ∘ suc) d) !) (flag-no (g zero ℕP.≟ d) (λ e → ne (sym e)))

------------------------------------------------------------------------
-- The column group

columnGroup-order : ∀ {n ℓ} (pos : Fin n → Fin ℓ × ℕ) B → (∀ x → colOf pos x < B) →
  length (ColumnGroup ℕP._≟_ pos) ≡ productBelow B (λ c → multiplicity (colOf pos) c !)
columnGroup-order {n} pos B bound = trans
  (filter-map _ (matching? (colOf pos) (colOf pos)) sp
    (λ ρ (_ , c) x → trans (sym (c (ρ ⟨$⟩ʳ x))) (cong (colOf pos) (FP.inverseˡ ρ)))
    (λ ρ m → refl , λ x → trans (sym (m (ρ ⟨$⟩ˡ x))) (cong (colOf pos) (FP.inverseʳ ρ)))
    (allPerms n))
  (matching-count (colOf pos) (colOf pos) B (λ _ → refl) bound)

-- a bijection keeps the multiplicities
multiplicity-permute : ∀ {n} (f : Fin n → ℕ) (ρ : Permutation n n) c →
  multiplicity (λ x → f (ρ ⟨$⟩ʳ x)) c ≡ multiplicity f c
multiplicity-permute f ρ c = sym (N.sum-permute (λ x → flag (f x ℕP.≟ c)) ρ)

private
  sum-blocks : ∀ h {m} (f : Fin (h + m) → ℕ) → N.sum f ≡ N.sum (λ i → f (i ↑ˡ m)) + N.sum (λ j → f (h ↑ʳ j))
  sum-blocks zero    f = refl
  sum-blocks (suc h) f = trans (cong (f zero +_) (sum-blocks h (f ∘ suc)))
    (sym (ℕP.+-assoc (f zero) _ _))

  sum-ones : ∀ h {f : Fin h → ℕ} → (∀ i → f i ≡ 1) → N.sum f ≡ h
  sum-ones zero    e = refl
  sum-ones (suc h) e = cong₂ _+_ (e zero) (sum-ones h (e ∘ suc))

  sum-none : ∀ h {f : Fin h → ℕ} → (∀ i → f i ≡ 0) → N.sum f ≡ 0
  sum-none zero    e = refl
  sum-none (suc h) e = cong₂ _+_ (e zero) (sum-none h (e ∘ suc))

column-multiplicity : ∀ cs c → multiplicity (λ i → proj₁ (cell cs i)) c ≡ colLen cs c
column-multiplicity []       c = refl
column-multiplicity (h ∷ cs) c = trans (sum-blocks h (λ i → flag (proj₁ (cell (h ∷ cs) i) ℕP.≟ c))) (go c)
  where
  left : ∀ i c → flag (proj₁ (cell (h ∷ cs) (i ↑ˡ size cs)) ℕP.≟ c) ≡ flag (0 ℕP.≟ c)
  left i c = cong (λ p → flag (proj₁ p ℕP.≟ c)) (cell-↑ˡ h cs i)
  right : ∀ j c → flag (proj₁ (cell (h ∷ cs) (h ↑ʳ j)) ℕP.≟ c) ≡ flag (suc (proj₁ (cell cs j)) ℕP.≟ c)
  right j c = cong (λ p → flag (proj₁ p ℕP.≟ c)) (cell-↑ʳ h cs j)
  go : ∀ c → N.sum (λ i → flag (proj₁ (cell (h ∷ cs) (i ↑ˡ size cs)) ℕP.≟ c)) +
             N.sum (λ j → flag (proj₁ (cell (h ∷ cs) (h ↑ʳ j)) ℕP.≟ c)) ≡ colLen (h ∷ cs) c
  go zero = trans (cong₂ _+_ (sum-ones h (λ i → trans (left i 0) refl))
    (sum-none (size cs) (λ j → trans (right j 0) (flag-no (suc (proj₁ (cell cs j)) ℕP.≟ 0) (λ ())))))
    (ℕP.+-identityʳ h)
  go (suc c) = trans (cong (_+ N.sum (λ j → flag (proj₁ (cell (h ∷ cs) (h ↑ʳ j)) ℕP.≟ suc c)))
      (sum-none h (λ i → trans (left i (suc c)) (flag-no (0 ℕP.≟ suc c) (λ ())))))
    (trans (N.sum-cong-≗ (λ j → trans (right j (suc c)) (flag-cong (suc (proj₁ (cell cs j)) ℕP.≟ suc c)
      (proj₁ (cell cs j) ℕP.≟ c) ℕP.suc-injective (cong suc)))) (column-multiplicity cs c))

column-bound : ∀ cs i → proj₁ (cell cs i) < length cs
column-bound (h ∷ cs) i = go (Fin.splitAt h i) (FinP.join-splitAt h (size cs) i)
  where
  open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
  go : (s : Fin h ⊎ Fin (size cs)) → Fin.join h (size cs) s ≡ i → proj₁ (cell (h ∷ cs) i) < suc (length cs)
  go (inj₁ k) refl = subst (_< suc (length cs)) (sym (cong proj₁ (cell-↑ˡ h cs k))) (s≤s z≤n)
  go (inj₂ j) refl = subst (_< suc (length cs)) (sym (cong proj₁ (cell-↑ʳ h cs j))) (s≤s (column-bound cs j))

-- ∏_c h_c! over the column lengths of a shape
columnFactorials : ∀ cs → productBelow (length cs) (λ c → colLen cs c !) ≡ product (map _! cs)
columnFactorials []       = refl
columnFactorials (h ∷ cs) = cong (h ! *_) (columnFactorials cs)
