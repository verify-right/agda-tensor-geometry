{-# OPTIONS --safe --without-K #-}
-- Rectangular block-diagonal sum of sparse-plus-low-rank factorizations.
--
-- `dsum A B = [[A, 0], [0, B]]` for A : m×n and B : m′×n′. Then
--   dsum A B ⊞ dsum A′ B′ ≋ dsum (A ⊞ A′) (B ⊞ B′),   dsum A B · dsum C D ≋ dsum (A·C) (B·D).
-- If M = S + U·V and M′ = S′ + U′·V′ then dsum M M′ = dsum S S′ + dsum U U′ · dsum V V′ (`⊕w`), with
-- support the disjoint union of the two supports, shifted by `↑ˡ` and `↑ʳ`. Budgets:
--   `⊕-Tot`: SF r s and SF r′ s′ give SF (r+r′) (s+s′);
--   `⊕-Per`: SFτ r τ and SFτ r′ τ′ give SFτ (r+r′) (τ ⊔ τ′): a row or column meets only one of the blocks.
open import Algebra.Bundles using (CommutativeRing)
module Matrix.SparseFactorSum {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R
open import Matrix.SparseFactor R
open import Matrix.Base semiring using (Matrix; sum; sum-cong-≋; sum-zero; _·_; _≋_; ≋-refl; ≋-sym; ≋-trans)
open import Matrix.BlockCat semiring using (vcat; hcat; vcat-↑ˡ; vcat-↑ʳ; hcat-↑ˡ; hcat-↑ʳ; fin-cases)
open import Matrix.Addition semiring using (_⊞_)
open import Algebra.FinSumBlocks +-monoid using () renaming (sum-+ to sum-split)
open import Data.Nat.Base as ℕ using (ℕ; _≤_; z≤n)
import Data.Nat.Properties as ℕP
open import Data.Fin.Base using (Fin; _↑ˡ_; _↑ʳ_; splitAt)
import Data.Fin.Properties as FP
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.List.Base using (List; []; _∷_; _++_; map; length)
import Data.List.Properties as LP
open import Data.List.Membership.Propositional using (_∈_; _∉_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ; ∈-map⁺)
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary.Decidable using (yes; no; ⌊_⌋)
import Relation.Binary.PropositionalEquality as P
open P using (_≡_; refl; cong)
open import Relation.Binary.Reasoning.Setoid setoid

private
  Zm : ∀ {m n} → Matrix m n
  Zm _ _ = 0#

dsum : ∀ {m n m′ n′} → Matrix m n → Matrix m′ n′ → Matrix (m ℕ.+ m′) (n ℕ.+ n′)
dsum {m} {n} {m′} {n′} A B = vcat (hcat A (Zm {m} {n′})) (hcat (Zm {m′} {n}) B)

------------------------------------------------------------------------
-- Entries

ds-ll : ∀ {m n m′ n′} (A : Matrix m n) (B : Matrix m′ n′) i j → dsum A B (i ↑ˡ m′) (j ↑ˡ n′) ≡ A i j
ds-ll {m} {n} {m′} {n′} A B i j =
  P.trans (vcat-↑ˡ (hcat A (Zm {m} {n′})) (hcat (Zm {m′} {n}) B) i (j ↑ˡ n′)) (hcat-↑ˡ A (Zm {m} {n′}) i j)

ds-lr : ∀ {m n m′ n′} (A : Matrix m n) (B : Matrix m′ n′) i j → dsum A B (i ↑ˡ m′) (n ↑ʳ j) ≡ 0#
ds-lr {m} {n} {m′} {n′} A B i j =
  P.trans (vcat-↑ˡ (hcat A (Zm {m} {n′})) (hcat (Zm {m′} {n}) B) i (n ↑ʳ j)) (hcat-↑ʳ A (Zm {m} {n′}) i j)

ds-rl : ∀ {m n m′ n′} (A : Matrix m n) (B : Matrix m′ n′) i j → dsum A B (m ↑ʳ i) (j ↑ˡ n′) ≡ 0#
ds-rl {m} {n} {m′} {n′} A B i j =
  P.trans (vcat-↑ʳ (hcat A (Zm {m} {n′})) (hcat (Zm {m′} {n}) B) i (j ↑ˡ n′)) (hcat-↑ˡ (Zm {m′} {n}) B i j)

ds-rr : ∀ {m n m′ n′} (A : Matrix m n) (B : Matrix m′ n′) i j → dsum A B (m ↑ʳ i) (n ↑ʳ j) ≡ B i j
ds-rr {m} {n} {m′} {n′} A B i j =
  P.trans (vcat-↑ʳ (hcat A (Zm {m} {n′})) (hcat (Zm {m′} {n}) B) i (n ↑ʳ j)) (hcat-↑ʳ (Zm {m′} {n}) B i j)

-- Case analysis on a pair of block indices.
cases : ∀ {a} {m n m′ n′} (Pr : Fin (m ℕ.+ m′) → Fin (n ℕ.+ n′) → Set a) →
  (∀ i j → Pr (i ↑ˡ m′) (j ↑ˡ n′)) → (∀ i j → Pr (i ↑ˡ m′) (n ↑ʳ j)) →
  (∀ i j → Pr (m ↑ʳ i) (j ↑ˡ n′)) → (∀ i j → Pr (m ↑ʳ i) (n ↑ʳ j)) → ∀ i j → Pr i j
cases {m = m} {n} {m′} {n′} Pr ll lr rl rr i j =
  fin-cases m m′ (λ i → ∀ j → Pr i j)
    (λ i₀ j → fin-cases n n′ (Pr (i₀ ↑ˡ m′)) (ll i₀) (lr i₀) j)
    (λ i₁ j → fin-cases n n′ (Pr (m ↑ʳ i₁)) (rl i₁) (rr i₁) j) i j

------------------------------------------------------------------------
-- Laws

dsum-⊞ : ∀ {m n m′ n′} (A A′ : Matrix m n) (B B′ : Matrix m′ n′) →
  (dsum A B ⊞ dsum A′ B′) ≋ dsum (A ⊞ A′) (B ⊞ B′)
dsum-⊞ {m} {n} {m′} {n′} A A′ B B′ = cases (λ i j → (dsum A B ⊞ dsum A′ B′) i j ≈ dsum (A ⊞ A′) (B ⊞ B′) i j)
  (λ i j → trans (+-cong (reflexive (ds-ll A B i j)) (reflexive (ds-ll A′ B′ i j))) (reflexive (P.sym (ds-ll (A ⊞ A′) (B ⊞ B′) i j))))
  (λ i j → trans (+-cong (reflexive (ds-lr A B i j)) (reflexive (ds-lr A′ B′ i j))) (trans (+-identityˡ 0#) (reflexive (P.sym (ds-lr (A ⊞ A′) (B ⊞ B′) i j)))))
  (λ i j → trans (+-cong (reflexive (ds-rl A B i j)) (reflexive (ds-rl A′ B′ i j))) (trans (+-identityˡ 0#) (reflexive (P.sym (ds-rl (A ⊞ A′) (B ⊞ B′) i j)))))
  (λ i j → trans (+-cong (reflexive (ds-rr A B i j)) (reflexive (ds-rr A′ B′ i j))) (reflexive (P.sym (ds-rr (A ⊞ A′) (B ⊞ B′) i j))))

private
  szero : ∀ k (f : Fin k → Carrier) → (∀ l → f l ≈ 0#) → sum {k} f ≈ 0#
  szero k f z = trans (sum-cong-≋ {k} z) (sum-zero k)

dsum-· : ∀ {m k n m′ k′ n′} (A : Matrix m k) (B : Matrix m′ k′) (C : Matrix k n) (D : Matrix k′ n′) →
  (dsum A B · dsum C D) ≋ dsum (A · C) (B · D)
dsum-· {m} {k} {n} {m′} {k′} {n′} A B C D = cases (λ i j → (dsum A B · dsum C D) i j ≈ dsum (A · C) (B · D) i j)
  (λ i j → trans (sum-split k k′ _)
    (trans (+-cong (sum-cong-≋ {k} (λ l → reflexive (P.cong₂ _*_ (ds-ll A B i l) (ds-ll C D l j))))
                   (szero k′ _ (λ l → trans (*-congˡ (reflexive (ds-rl C D l j))) (zeroʳ _))))
           (trans (+-identityʳ _) (reflexive (P.sym (ds-ll (A · C) (B · D) i j))))))
  (λ i j → trans (sum-split k k′ _)
    (trans (+-cong (szero k _ (λ l → trans (*-congˡ (reflexive (ds-lr C D l j))) (zeroʳ _)))
                   (szero k′ _ (λ l → trans (*-congʳ (reflexive (ds-lr A B i l))) (zeroˡ _))))
           (trans (+-identityˡ 0#) (reflexive (P.sym (ds-lr (A · C) (B · D) i j))))))
  (λ i j → trans (sum-split k k′ _)
    (trans (+-cong (szero k _ (λ l → trans (*-congʳ (reflexive (ds-rl A B i l))) (zeroˡ _)))
                   (szero k′ _ (λ l → trans (*-congˡ (reflexive (ds-rl C D l j))) (zeroʳ _))))
           (trans (+-identityˡ 0#) (reflexive (P.sym (ds-rl (A · C) (B · D) i j))))))
  (λ i j → trans (sum-split k k′ _)
    (trans (+-cong (szero k _ (λ l → trans (*-congʳ (reflexive (ds-rl A B i l))) (zeroˡ _)))
                   (sum-cong-≋ {k′} (λ l → reflexive (P.cong₂ _*_ (ds-rr A B i l) (ds-rr C D l j)))))
           (trans (+-identityˡ _) (reflexive (P.sym (ds-rr (A · C) (B · D) i j))))))

dsum-cong : ∀ {m n m′ n′} {A A′ : Matrix m n} {B B′ : Matrix m′ n′} → A ≋ A′ → B ≋ B′ → dsum A B ≋ dsum A′ B′
dsum-cong {A = A} {A′} {B} {B′} e f = cases (λ i j → dsum A B i j ≈ dsum A′ B′ i j)
  (λ i j → trans (reflexive (ds-ll A B i j)) (trans (e i j) (reflexive (P.sym (ds-ll A′ B′ i j)))))
  (λ i j → trans (reflexive (ds-lr A B i j)) (reflexive (P.sym (ds-lr A′ B′ i j))))
  (λ i j → trans (reflexive (ds-rl A B i j)) (reflexive (P.sym (ds-rl A′ B′ i j))))
  (λ i j → trans (reflexive (ds-rr A B i j)) (trans (f i j) (reflexive (P.sym (ds-rr A′ B′ i j)))))

------------------------------------------------------------------------
-- Supports and the factorization

inlP : ∀ {m n} m′ n′ → Pos m n → Pos (m ℕ.+ m′) (n ℕ.+ n′)
inlP m′ n′ p = proj₁ p ↑ˡ m′ , proj₂ p ↑ˡ n′

inrP : ∀ {m′ n′} m n → Pos m′ n′ → Pos (m ℕ.+ m′) (n ℕ.+ n′)
inrP m n p = m ↑ʳ proj₁ p , n ↑ʳ proj₂ p

⊕w : ∀ {m n m′ n′ r r′ B B′ B″} {M : Matrix m n} {M′ : Matrix m′ n′} →
  (∀ {L L′} → B L → B′ L′ → B″ (map (inlP m′ n′) L ++ map (inrP m n) L′)) →
  SFw r B M → SFw r′ B′ M′ → SFw (r ℕ.+ r′) B″ (dsum M M′)
⊕w {m} {n} {m′} {n′} bb X Y = record
  { S = dsum (S X) (S Y) ; U = dsum (U X) (U Y) ; V = dsum (V X) (V Y)
  ; L = map (inlP m′ n′) (L X) ++ map (inrP m n) (L Y) ; bud = bb (bud X) (bud Y)
  ; off = λ i j nin → offs i j nin
  ; eq = ≋-trans (dsum-cong (eq X) (eq Y)) (≋-trans (≋-sym (dsum-⊞ (S X) (U X · V X) (S Y) (U Y · V Y)))
      (⊞-cong′ (≋-refl {A = dsum (S X) (S Y)}) (≋-sym (dsum-· (U X) (U Y) (V X) (V Y))))) }
  where
  ⊞-cong′ : ∀ {p q} {A A′ B B′ : Matrix p q} → A ≋ A′ → B ≋ B′ → (A ⊞ B) ≋ (A′ ⊞ B′)
  ⊞-cong′ e f i j = +-cong (e i j) (f i j)
  offs : ∀ i j → (i , j) ∉ (map (inlP m′ n′) (L X) ++ map (inrP m n) (L Y)) → dsum (S X) (S Y) i j ≈ 0#
  offs = cases (λ i j → (i , j) ∉ (map (inlP m′ n′) (L X) ++ map (inrP m n) (L Y)) → dsum (S X) (S Y) i j ≈ 0#)
    (λ i j nin → trans (reflexive (ds-ll (S X) (S Y) i j)) (off X i j (λ h → nin (∈-++⁺ˡ (∈-map⁺ (inlP m′ n′) h)))))
    (λ i j nin → reflexive (ds-lr (S X) (S Y) i j))
    (λ i j nin → reflexive (ds-rl (S X) (S Y) i j))
    (λ i j nin → trans (reflexive (ds-rr (S X) (S Y) i j)) (off Y i j (λ h → nin (∈-++⁺ʳ _ (∈-map⁺ (inrP m n) h)))))

⊕-Tot : ∀ {m n m′ n′ r r′ s s′} {M : Matrix m n} {M′ : Matrix m′ n′} →
  SF r s M → SF r′ s′ M′ → SF (r ℕ.+ r′) (s ℕ.+ s′) (dsum M M′)
⊕-Tot {m} {n} {m′} {n′} {s = s} {s′ = s′} X Y = ⊕w {B = Tot s} {B′ = Tot s′} {B″ = Tot (s ℕ.+ s′)} (λ {L} {L′} → bb {L} {L′}) X Y
  where
  bb : ∀ {L L′} → Tot s L → Tot s′ L′ → Tot (s ℕ.+ s′) (map (inlP m′ n′) L ++ map (inrP m n) L′)
  bb {L} {L′} a b = P.subst (_≤ s ℕ.+ s′) (P.sym (P.trans (LP.length-++ (map (inlP m′ n′) L) {map (inrP m n) L′})
      (P.cong₂ ℕ._+_ (LP.length-map (inlP m′ n′) L) (LP.length-map (inrP m n) L′)))) (ℕP.+-mono-≤ a b)

------------------------------------------------------------------------
-- Per-row/column budget: a row or column meets only one block

private
  cnt-pt : ∀ {A : Set} {P Q : A → Bool} → (∀ p → P p ≡ Q p) → ∀ L → cnt P L ≡ cnt Q L
  cnt-pt e [] = P.refl
  cnt-pt e (p ∷ L) = P.cong₂ (λ b k → (if b then 1 else 0) ℕ.+ k) (e p) (cnt-pt e L)

  eqb-inj : ∀ {k K} (h : Fin k → Fin K) → (∀ a b → h a ≡ h b → a ≡ b) → ∀ a b → ⌊ h a FP.≟ h b ⌋ ≡ ⌊ a FP.≟ b ⌋
  eqb-inj h inj a b with a FP.≟ b | h a FP.≟ h b
  ... | yes e | yes _ = P.refl
  ... | no _ | no _ = P.refl
  ... | yes e | no n = ⊥-elim (n (cong h e))
  ... | no n | yes e = ⊥-elim (n (inj a b e))

  sideL : ∀ {A : Set} {k K} (π : A → Fin k) (h : Fin k → Fin K) → (∀ a b → h a ≡ h b → a ≡ b) → ∀ x L →
    cnt (λ p → ⌊ h (π p) FP.≟ h x ⌋) L ≡ cnt (λ p → ⌊ π p FP.≟ x ⌋) L
  sideL π h inj x L = cnt-pt (λ p → eqb-inj h inj (π p) x) L

  sideN : ∀ {A : Set} {k K} (π : A → Fin k) (h : Fin k → Fin K) (i : Fin K) → (∀ a → ⌊ h a FP.≟ i ⌋ ≡ false) → ∀ L →
    cnt (λ p → ⌊ h (π p) FP.≟ i ⌋) L ≡ 0
  sideN π h i z [] = P.refl
  sideN π h i z (p ∷ L) rewrite z (π p) = sideN π h i z L

  ˡ≢ʳ : ∀ p q (a : Fin p) (b : Fin q) → a ↑ˡ q ≡ p ↑ʳ b → ⊥
  ˡ≢ʳ p q a b e with P.trans (P.sym (FP.splitAt-↑ˡ p a q)) (P.trans (cong (splitAt p) e) (FP.splitAt-↑ʳ p q b))
  ... | ()

  disjˡʳ : ∀ p q (a : Fin p) (b : Fin q) → ⌊ a ↑ˡ q FP.≟ p ↑ʳ b ⌋ ≡ false
  disjˡʳ p q a b with a ↑ˡ q FP.≟ p ↑ʳ b
  ... | no _ = P.refl
  ... | yes e = ⊥-elim (ˡ≢ʳ p q a b e)

  disjʳˡ : ∀ p q (a : Fin p) (b : Fin q) → ⌊ p ↑ʳ b FP.≟ a ↑ˡ q ⌋ ≡ false
  disjʳˡ p q a b with p ↑ʳ b FP.≟ a ↑ˡ q
  ... | no _ = P.refl
  ... | yes e = ⊥-elim (ˡ≢ʳ p q a b (P.sym e))

⊕-Per : ∀ {m n m′ n′ r r′ τ τ′} {M : Matrix m n} {M′ : Matrix m′ n′} →
  SFτ r τ M → SFτ r′ τ′ M′ → SFτ (r ℕ.+ r′) (τ ℕ.⊔ τ′) (dsum M M′)
⊕-Per {m} {n} {m′} {n′} {τ = τ} {τ′ = τ′} X Y = ⊕w {B = Per τ} {B′ = Per τ′} {B″ = Per (τ ℕ.⊔ τ′)} (λ {L} {L′} → bb {L} {L′}) X Y
  where
  bb : ∀ {L L′} → Per τ L → Per τ′ L′ → Per (τ ℕ.⊔ τ′) (map (inlP m′ n′) L ++ map (inrP m n) L′)
  bb {L} {L′} (rb , cb) (rb′ , cb′) = rows , cols
    where
    ≤⊔ˡ : ∀ {x} → x ≤ τ → x ≤ τ ℕ.⊔ τ′
    ≤⊔ˡ h = ℕP.≤-trans h (ℕP.m≤m⊔n τ τ′)
    ≤⊔ʳ : ∀ {x} → x ≤ τ′ → x ≤ τ ℕ.⊔ τ′
    ≤⊔ʳ h = ℕP.≤-trans h (ℕP.n≤m⊔n τ τ′)
    -- left block count equals the count in L, right block count is 0 (and vice versa)
    rows : ∀ i → cnt (rowIs i) (map (inlP m′ n′) L ++ map (inrP m n) L′) ≤ τ ℕ.⊔ τ′
    rows = fin-cases m m′ (λ i → cnt (rowIs i) (map (inlP m′ n′) L ++ map (inrP m n) L′) ≤ τ ℕ.⊔ τ′)
      (λ i₀ → ≤⊔ˡ (ℕP.≤-trans (ℕP.≤-reflexive (P.trans (cnt-++ (rowIs (i₀ ↑ˡ m′)) (map (inlP m′ n′) L) (map (inrP m n) L′))
          (P.cong₂ ℕ._+_ (P.trans (cnt-map (inlP m′ n′) (rowIs (i₀ ↑ˡ m′)) L) (sideL proj₁ (_↑ˡ m′) (FP.↑ˡ-injective m′) i₀ L))
             (P.trans (cnt-map (inrP m n) (rowIs (i₀ ↑ˡ m′)) L′) (sideN proj₁ (m ↑ʳ_) (i₀ ↑ˡ m′) (λ a → disjʳˡ m m′ i₀ a) L′)))))
          (ℕP.≤-trans (ℕP.≤-reflexive (ℕP.+-identityʳ _)) (rb i₀))))
      (λ i₁ → ≤⊔ʳ (ℕP.≤-trans (ℕP.≤-reflexive (P.trans (cnt-++ (rowIs (m ↑ʳ i₁)) (map (inlP m′ n′) L) (map (inrP m n) L′))
          (P.cong₂ ℕ._+_ (P.trans (cnt-map (inlP m′ n′) (rowIs (m ↑ʳ i₁)) L) (sideN proj₁ (_↑ˡ m′) (m ↑ʳ i₁) (λ a → disjˡʳ m m′ a i₁) L))
             (P.trans (cnt-map (inrP m n) (rowIs (m ↑ʳ i₁)) L′) (sideL proj₁ (m ↑ʳ_) (FP.↑ʳ-injective m) i₁ L′)))))
          (rb′ i₁)))
    cols : ∀ j → cnt (colIs j) (map (inlP m′ n′) L ++ map (inrP m n) L′) ≤ τ ℕ.⊔ τ′
    cols = fin-cases n n′ (λ j → cnt (colIs j) (map (inlP m′ n′) L ++ map (inrP m n) L′) ≤ τ ℕ.⊔ τ′)
      (λ j₀ → ≤⊔ˡ (ℕP.≤-trans (ℕP.≤-reflexive (P.trans (cnt-++ (colIs (j₀ ↑ˡ n′)) (map (inlP m′ n′) L) (map (inrP m n) L′))
          (P.cong₂ ℕ._+_ (P.trans (cnt-map (inlP m′ n′) (colIs (j₀ ↑ˡ n′)) L) (sideL proj₂ (_↑ˡ n′) (FP.↑ˡ-injective n′) j₀ L))
             (P.trans (cnt-map (inrP m n) (colIs (j₀ ↑ˡ n′)) L′) (sideN proj₂ (n ↑ʳ_) (j₀ ↑ˡ n′) (λ a → disjʳˡ n n′ j₀ a) L′)))))
          (ℕP.≤-trans (ℕP.≤-reflexive (ℕP.+-identityʳ _)) (cb j₀))))
      (λ j₁ → ≤⊔ʳ (ℕP.≤-trans (ℕP.≤-reflexive (P.trans (cnt-++ (colIs (n ↑ʳ j₁)) (map (inlP m′ n′) L) (map (inrP m n) L′))
          (P.cong₂ ℕ._+_ (P.trans (cnt-map (inlP m′ n′) (colIs (n ↑ʳ j₁)) L) (sideN proj₂ (_↑ˡ n′) (n ↑ʳ j₁) (λ a → disjˡʳ n n′ a j₁) L))
             (P.trans (cnt-map (inrP m n) (colIs (n ↑ʳ j₁)) L′) (sideL proj₂ (n ↑ʳ_) (FP.↑ʳ-injective n) j₁ L′)))))
          (cb′ j₁)))
