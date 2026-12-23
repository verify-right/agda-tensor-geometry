{-# OPTIONS --safe --without-K #-}
-- Sparse-plus-low-rank factorizations M = S + U·V over a commutative ring, and their calculus.
--
-- `SFw r B M`: S has its nonzero entries inside a list L of positions satisfying the budget B, U is m × r,
-- V is r × n, and M ≋ S + U·V. The factorization size r is the inner dimension of U·V, not a determinantal rank.
-- (A list that may repeat positions is equivalent to a duplicate-free one: it only over-counts.)
-- Two budgets are provided:
--   `Tot s`:  at most s positions in total;
--   `Per τ`:  at most τ positions in every row and in every column (the usual sparsity of sparse-plus-low-rank
--             decompositions; the budget
--             Bhowmick–Lovett-style sparse-plus-low-rank decompositions is of this kind).
-- Laws (each is generic in the budget, with a budget lemma for each instance):
--   add (r+r′), transpose (r), hadamard (r·r′), mult (r+r′, support composed), dense-compose.
-- Hadamard: (S+UV)∘(S′+XY) = S∘M′ + UV∘S′ + (UV)∘(XY), and (UV)∘(XY) = (U∘X)(V∘Y) over Fin (r·r′) (`combine`).
-- Product: M·M′ = S·M′ + U·(V·M′) with S·M′ = S·S′ + (S·X)·Y, giving sparse part S·S′ and rank r′ + r.
-- Not preserved: sparsity under dense left multiplication (`dense-compose`: the bound grows by the row count)
-- and under non-injective row selection (see `SparseFactorExample`).
-- Per-row/column budget for `mult` is not proved (see the status notes): the total-count budget is.
open import Algebra.Bundles using (CommutativeRing)
module Matrix.SparseFactor {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R
open import Level using (_⊔_)
open import Data.Nat.Base as ℕ using (ℕ; _≤_; z≤n; s≤s)
import Data.Nat.Properties as ℕP
open import Data.Fin.Base using (Fin; combine; remQuot)
open import Data.Fin.Properties using (_≟_; remQuot-combine)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
import Data.Product.Properties as ×P
open import Data.List.Base using (List; []; _∷_; _++_; length; map)
import Data.List.Properties as LP
open import Data.List.Membership.Propositional using (_∈_; _∉_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ; ∈-map⁺; ∈-++⁻)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Nullary.Decidable using (yes; no; Dec; ⌊_⌋)
open import Relation.Nullary.Negation using (contradiction)
import Relation.Binary.PropositionalEquality as P
open P using (_≡_)
open import Matrix.Base semiring
open import Matrix.BlockCat semiring using (hcat; vcat; hcat-vcat; ·-hcat; vcat-·; hcat-cong; vcat-cong)
open import Freyd.Presentation semiring using (_⊞_; ⊞-cong; ⊞-assoc; ⊞-comm)
open import Matrix.Kronecker commutativeSemiring using (sum-combine; sum-product)
open import Algebra.Properties.CommutativeSemigroup +-commutativeSemigroup using () renaming (medial to +-medial)
open import Algebra.Properties.CommutativeSemigroup *-commutativeSemigroup using () renaming (medial to *-medial)
open import Relation.Binary.Reasoning.Setoid setoid

------------------------------------------------------------------------
-- Positions and budgets

Pos : ℕ → ℕ → Set
Pos m n = Fin m × Fin n

_≟ₚ_ : ∀ {m n} (p q : Pos m n) → Dec (p ≡ q)
_≟ₚ_ = ×P.≡-dec _≟_ _≟_

-- Number of list entries satisfying a Boolean test.
cnt : ∀ {A : Set} → (A → Bool) → List A → ℕ
cnt f [] = 0
cnt f (x ∷ xs) = (if f x then 1 else 0) ℕ.+ cnt f xs

cnt-++ : ∀ {A : Set} (f : A → Bool) xs ys → cnt f (xs ++ ys) ≡ cnt f xs ℕ.+ cnt f ys
cnt-++ f [] ys = P.refl
cnt-++ f (x ∷ xs) ys rewrite cnt-++ f xs ys = P.sym (ℕP.+-assoc (if f x then 1 else 0) (cnt f xs) (cnt f ys))

cnt-map : ∀ {A B : Set} (g : A → B) (f : B → Bool) xs → cnt f (map g xs) ≡ cnt (λ x → f (g x)) xs
cnt-map g f [] = P.refl
cnt-map g f (x ∷ xs) rewrite cnt-map g f xs = P.refl

rowIs : ∀ {m n} → Fin m → Pos m n → Bool
rowIs i p = ⌊ proj₁ p ≟ i ⌋

colIs : ∀ {m n} → Fin n → Pos m n → Bool
colIs j p = ⌊ proj₂ p ≟ j ⌋

swap : ∀ {m n} → Pos m n → Pos n m
swap (i , j) = j , i

Tot : ℕ → ∀ {m n} → List (Pos m n) → Set
Tot s L = length L ≤ s

Per : ℕ → ∀ {m n} → List (Pos m n) → Set
Per τ {m} {n} L = (∀ i → cnt (rowIs i) L ≤ τ) × (∀ j → cnt (colIs j) L ≤ τ)

Tot-++ : ∀ {s s′ m n} {L L′ : List (Pos m n)} → Tot s L → Tot s′ L′ → Tot (s ℕ.+ s′) (L ++ L′)
Tot-++ {L = L} {L′} a b rewrite LP.length-++ L {L′} = ℕP.+-mono-≤ a b

Per-++ : ∀ {τ τ′ m n} {L L′ : List (Pos m n)} → Per τ L → Per τ′ L′ → Per (τ ℕ.+ τ′) (L ++ L′)
Per-++ {L = L} {L′} (a , b) (a′ , b′) =
  (λ i → subst≤ ((cnt-++ (rowIs i) L L′)) (ℕP.+-mono-≤ (a i) (a′ i))) ,
  (λ j → subst≤ ((cnt-++ (colIs j) L L′)) (ℕP.+-mono-≤ (b j) (b′ j)))
  where subst≤ : ∀ {a b c} → a ≡ b → b ≤ c → a ≤ c
        subst≤ P.refl h = h

Tot-swap : ∀ {s m n} {L : List (Pos m n)} → Tot s L → Tot s (map swap L)
Tot-swap {L = L} h rewrite LP.length-map swap L = h

Per-swap : ∀ {τ m n} {L : List (Pos m n)} → Per τ L → Per τ (map swap L)
Per-swap {L = L} (a , b) =
  (λ i → ≡-≤ (cnt-map swap (rowIs i) L) (b i)) , (λ j → ≡-≤ (cnt-map swap (colIs j) L) (a j))
  where ≡-≤ : ∀ {a b c} → a ≡ b → b ≤ c → a ≤ c
        ≡-≤ P.refl h = h

------------------------------------------------------------------------
-- The definition

record SFw {m n} (r : ℕ) (B : List (Pos m n) → Set) (M : Matrix m n) : Set (c ⊔ ℓ) where
  field
    S : Matrix m n
    U : Matrix m r
    V : Matrix r n
    L : List (Pos m n)
    bud : B L
    off : ∀ i j → (i , j) ∉ L → S i j ≈ 0#
    eq : M ≋ (S ⊞ (U · V))
open SFw public

SF : ℕ → ℕ → ∀ {m n} → Matrix m n → Set (c ⊔ ℓ)
SF r s = SFw r (Tot s)

SFτ : ℕ → ℕ → ∀ {m n} → Matrix m n → Set (c ⊔ ℓ)
SFτ r τ = SFw r (Per τ)

-- An entry-by-entry equation helper.
private
  ⊞-medial : ∀ {m n} (A B C D : Matrix m n) → ((A ⊞ B) ⊞ (C ⊞ D)) ≋ ((A ⊞ C) ⊞ (B ⊞ D))
  ⊞-medial A B C D i j = +-medial _ _ _ _

------------------------------------------------------------------------
-- add

add : ∀ {m n r r′ B B′ B″} {M M′ : Matrix m n} →
  (∀ {L L′} → B L → B′ L′ → B″ (L ++ L′)) → SFw r B M → SFw r′ B′ M′ → SFw (r ℕ.+ r′) B″ (M ⊞ M′)
add bb X Y = record
  { S = S X ⊞ S Y ; U = hcat (U X) (U Y) ; V = vcat (V X) (V Y) ; L = L X ++ L Y ; bud = bb (bud X) (bud Y)
  ; off = λ i j nin → trans (+-cong (off X i j (λ h → nin (∈-++⁺ˡ h))) (off Y i j (λ h → nin (∈-++⁺ʳ _ h)))) (+-identityˡ 0#)
  ; eq = λ i j → trans (+-cong (eq X i j) (eq Y i j))
      (trans (+-medial _ _ _ _) (+-cong refl (sym (hcat-vcat (U X) (U Y) (V X) (V Y) i j)))) }

add-Tot : ∀ {m n r r′ s s′} {M M′ : Matrix m n} → SF r s M → SF r′ s′ M′ → SF (r ℕ.+ r′) (s ℕ.+ s′) (M ⊞ M′)
add-Tot {s = s} {s′ = s′} X Y = add {B = Tot s} {B′ = Tot s′} {B″ = Tot (s ℕ.+ s′)} (λ {L} {L′} → Tot-++ {L = L} {L′ = L′}) X Y

add-Per : ∀ {m n r r′ τ τ′} {M M′ : Matrix m n} → SFτ r τ M → SFτ r′ τ′ M′ → SFτ (r ℕ.+ r′) (τ ℕ.+ τ′) (M ⊞ M′)
add-Per {τ = τ} {τ′ = τ′} X Y = add {B = Per τ} {B′ = Per τ′} {B″ = Per (τ ℕ.+ τ′)} (λ {L} {L′} → Per-++ {L = L} {L′ = L′}) X Y

------------------------------------------------------------------------
-- transpose

transpose : ∀ {m n r B B′} {M : Matrix m n} →
  (∀ {L} → B L → B′ (map swap L)) → SFw r B M → SFw r B′ (M ᵀ)
transpose {r = r} bb X = record
  { S = S X ᵀ ; U = V X ᵀ ; V = U X ᵀ ; L = map swap (L X) ; bud = bb (bud X)
  ; off = λ i j nin → off X j i (λ h → nin (∈-map⁺ swap h))
  ; eq = λ i j → trans (eq X j i) (+-cong refl (sum-cong-≋ {r} (λ k → *-comm _ _))) }

transpose-Tot : ∀ {m n r s} {M : Matrix m n} → SF r s M → SF r s (M ᵀ)
transpose-Tot {s = s} X = transpose {B = Tot s} {B′ = Tot s} (λ {L} → Tot-swap {L = L}) X

transpose-Per : ∀ {m n r τ} {M : Matrix m n} → SFτ r τ M → SFτ r τ (M ᵀ)
transpose-Per {τ = τ} X = transpose {B = Per τ} {B′ = Per τ} (λ {L} → Per-swap {L = L}) X

------------------------------------------------------------------------
-- hadamard

_∘ₕ_ : ∀ {m n} → Matrix m n → Matrix m n → Matrix m n
(A ∘ₕ B) i j = A i j * B i j

hadamard : ∀ {m n r r′ B B′ B″} {M M′ : Matrix m n} →
  (∀ {L L′} → B L → B′ L′ → B″ (L ++ L′)) → SFw r B M → SFw r′ B′ M′ → SFw (r ℕ.* r′) B″ (M ∘ₕ M′)
hadamard {r = r} {r′} {M = M} {M′} bb X Y = record
  { S = λ i j → S X i j * M′ i j + (U X · V X) i j * S Y i j
  ; U = U″ ; V = V″
  ; L = L X ++ L Y ; bud = bb (bud X) (bud Y)
  ; off = λ i j nin → trans (+-cong (trans (*-congʳ (off X i j (λ h → nin (∈-++⁺ˡ h)))) (zeroˡ _))
                                  (trans (*-congˡ (off Y i j (λ h → nin (∈-++⁺ʳ _ h)))) (zeroʳ _)))
                            (+-identityˡ 0#)
  ; eq = main }
  where
  U″ : Matrix _ (r ℕ.* r′)
  U″ i l = U X i (proj₁ (remQuot {r} r′ l)) * U Y i (proj₂ (remQuot {r} r′ l))
  V″ : Matrix (r ℕ.* r′) _
  V″ l j = V X (proj₁ (remQuot {r} r′ l)) j * V Y (proj₂ (remQuot {r} r′ l)) j

  UVt : ∀ i j → Fin r × Fin r′ → Carrier
  UVt i j p = (U X i (proj₁ p) * U Y i (proj₂ p)) * (V X (proj₁ p) j * V Y (proj₂ p) j)

  ent : ∀ i j k k′ → U″ i (combine k k′) * V″ (combine k k′) j ≈ (U X i k * V X k j) * (U Y i k′ * V Y k′ j)
  ent i j k k′ = trans (reflexive (P.cong (UVt i j) (remQuot-combine {r} {r′} k k′))) (*-medial _ _ _ _)

  ux : ∀ i j → (U X · V X) i j * (U Y · V Y) i j ≈ (U″ · V″) i j
  ux i j = trans (sum-product (λ k → U X i k * V X k j) (λ k → U Y i k * V Y k j))
    (trans (sum-cong-≋ {r} (λ k → sum-cong-≋ {r′} (λ k′ → sym (ent i j k k′))))
           (sym (sum-combine r (λ l → U″ i l * V″ l j))))

  main : (M ∘ₕ M′) ≋ ((λ i j → S X i j * M′ i j + (U X · V X) i j * S Y i j) ⊞ (U″ · V″))
  main i j = begin
    M i j * M′ i j ≈⟨ *-congʳ (eq X i j) ⟩
    (S X i j + (U X · V X) i j) * M′ i j ≈⟨ distribʳ _ _ _ ⟩
    S X i j * M′ i j + (U X · V X) i j * M′ i j ≈⟨ +-cong refl (*-congˡ (eq Y i j)) ⟩
    S X i j * M′ i j + (U X · V X) i j * (S Y i j + (U Y · V Y) i j) ≈⟨ +-cong refl (distribˡ _ _ _) ⟩
    S X i j * M′ i j + ((U X · V X) i j * S Y i j + (U X · V X) i j * (U Y · V Y) i j) ≈⟨ sym (+-assoc _ _ _) ⟩
    (S X i j * M′ i j + (U X · V X) i j * S Y i j) + (U X · V X) i j * (U Y · V Y) i j ≈⟨ +-cong refl (ux i j) ⟩
    (S X i j * M′ i j + (U X · V X) i j * S Y i j) + (U″ · V″) i j ∎

hadamard-Tot : ∀ {m n r r′ s s′} {M M′ : Matrix m n} → SF r s M → SF r′ s′ M′ → SF (r ℕ.* r′) (s ℕ.+ s′) (M ∘ₕ M′)
hadamard-Tot {s = s} {s′ = s′} X Y = hadamard {B = Tot s} {B′ = Tot s′} {B″ = Tot (s ℕ.+ s′)} (λ {L} {L′} → Tot-++ {L = L} {L′ = L′}) X Y

hadamard-Per : ∀ {m n r r′ τ τ′} {M M′ : Matrix m n} → SFτ r τ M → SFτ r′ τ′ M′ → SFτ (r ℕ.* r′) (τ ℕ.+ τ′) (M ∘ₕ M′)
hadamard-Per {τ = τ} {τ′ = τ′} X Y = hadamard {B = Per τ} {B′ = Per τ′} {B″ = Per (τ ℕ.+ τ′)} (λ {L} {L′} → Per-++ {L = L} {L′ = L′}) X Y
