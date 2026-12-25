{-# OPTIONS --safe --without-K #-}
-- Block exchange in normal products.
--
-- In the setting of `Algebra.Wick` with creators and annihilators that
-- anticommute among themselves,
--
--   hcc : C x * C y + C y * C x = 0,   haa : A x * A y + A y * A x = 0,
--
-- exchanging two adjacent fields of a normal word changes its sign
-- (`normal-swap-adjacent`), a field moves across a block r with sign
-- (-1)^|r| (`normal-move-one`), and two blocks l, r exchange with sign
-- (-1)^(|l||r|) in any context (`normal-swap-blocks`). The special case is
--
--   `normal-append-swap`:  normal (l ++ r) = (-1)^(|l||r|) • normal (r ++ l).
--
-- Source: Lean `Fermion.normal_swap_adjacent`, `normal_move_one`,
-- `normal_swap_blocks`, `normal_append_swap` in openai_math
-- `lean/OAI/LinearAlgebra/SpectralBooks/Fermion/WickSkew.lean`
-- (https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/LinearAlgebra/SpectralBooks/Fermion/WickSkew.lean).
-- Differences: the Lean statements use `(-1 : k) ^ n • `; here the sign is
-- `sp n` of `Algebra.Wick`, with `sp-+` giving the power law. Words are
-- right-nested (`p ++ l ++ r ++ s` is `p ++ (l ++ (r ++ s))`).
open import Algebra.Bundles using (CommutativeRing; Ring)
open import Algebra.Wick using (CentralEmbedding; module Algebra)
open import Data.List.Base using (List; []; _∷_; _++_; length)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)

module Algebra.WickSkew {c ℓ d m} (K : CommutativeRing c ℓ) (E : Ring d m)
                        (S : CentralEmbedding K E) {a} {α : Set a}
                        (C A : α → Ring.Carrier E)
                        (hcc : ∀ x y → Ring._≈_ E (Ring._+_ E (Ring._*_ E (C x) (C y)) (Ring._*_ E (C y) (C x))) (Ring.0# E))
                        (haa : ∀ x y → Ring._≈_ E (Ring._+_ E (Ring._*_ E (A x) (A y)) (Ring._*_ E (A y) (A x))) (Ring.0# E))
                        where

private module K = CommutativeRing K
open Ring E
open CentralEmbedding S
open Algebra K E S
open Fields {α = α} C A
import Algebra.Properties.Ring K.ring as KR
open import Algebra.Properties.Ring E using (-‿distribˡ-*)
import Algebra.NoncommutativeSolver E as NS
open import Data.Fin.Base as F using (Fin)
open import Data.Vec.Base using (Vec; []; _∷_; lookup)
open import Data.List.Properties using (++-assoc; ++-identityʳ; length-++)
open import Relation.Binary.PropositionalEquality as P using (_≡_)
open import Relation.Binary.Reasoning.Setoid setoid

------------------------------------------------------------------------
-- Signs

sp-+ : ∀ p q → sp (p ℕ.+ q) K.≈ sp p K.* sp q
sp-+ zero    q = K.sym (K.*-identityˡ _)
sp-+ (suc p) q = K.trans (K.-‿cong (sp-+ p q)) (KR.-‿distribˡ-* _ _)

normal-≡ : ∀ {u v} → u ≡ v → normal u ≈ normal v
normal-≡ P.refl = refl

------------------------------------------------------------------------
-- A common sign passes through a prefix of equal-length words

normal-prefix-smul : ∀ p l r s → length l ≡ length r → normal l ≈ s • normal r →
                     normal (p ++ l) ≈ s • normal (p ++ r)
normal-prefix-smul []      l r s e h = h
normal-prefix-smul (x ∷ p) l r s e h = begin
  C x * normal (p ++ l) + sp (length (p ++ l)) • (normal (p ++ l) * A x)
    ≈⟨ +-cong (*-congˡ ih) (•-cong (K.reflexive (P.cong sp el)) (*-congʳ ih)) ⟩
  C x * (s • N') + sp (length (p ++ r)) • ((s • N') * A x)
    ≈⟨ +-cong (*-• _ s _) (•-cong K.refl (•-*ʳ s _ _)) ⟩
  s • (C x * N') + sp (length (p ++ r)) • (s • (N' * A x))
    ≈⟨ +-congˡ (trans (sym (•-* _ s _)) (trans (•-cong (K.*-comm _ s) refl) (•-* s _ _))) ⟩
  s • (C x * N') + s • (sp (length (p ++ r)) • (N' * A x))
    ≈⟨ sym (•-+ʳ s _ _) ⟩
  s • (C x * N' + sp (length (p ++ r)) • (N' * A x)) ∎
  where
    N' = normal (p ++ r)
    ih = normal-prefix-smul p l r s e h
    el : length (p ++ l) ≡ length (p ++ r)
    el = P.trans (length-++ p) (P.trans (P.cong (length p ℕ.+_) e) (P.sym (length-++ p)))

------------------------------------------------------------------------
-- Adjacent exchange

-- Core identity in E. z is a central square root of 1 (the sign (-1)^|s|).
core : ∀ Cx Cy Ax Ay N z → z * z ≈ 1# → z * Cx ≈ Cx * z → z * Cy ≈ Cy * z →
       Cx * Cy + Cy * Cx ≈ 0# → Ay * Ax + Ax * Ay ≈ 0# →
       (Cx * (Cy * N + z * (N * Ay)) + - (z * ((Cy * N + z * (N * Ay)) * Ax)))
       + (Cy * (Cx * N + z * (N * Ax)) + - (z * ((Cx * N + z * (N * Ax)) * Ay))) ≈ 0#
core Cx Cy Ax Ay N z zz zCx zCy hc ha = begin
  LHS ≈⟨ NS.solve ρ e1 e2 _ ⟩
  (((Cx * Cy + Cy * Cx) * N + (Cx * (z * (N * Ay)) + - (z * ((Cx * N) * Ay))))
    + (Cy * (z * (N * Ax)) + - (z * ((Cy * N) * Ax))))
    + (- (z * ((z * (N * Ay)) * Ax)) + - (z * ((z * (N * Ax)) * Ay)))
    ≈⟨ +-cong (+-cong (+-cong (*-congʳ hc) (p2 Cx Ay zCx)) (p2 Cy Ax zCy)) p4 ⟩
  ((0# * N + 0#) + 0#) + 0#
    ≈⟨ trans (+-identityʳ _) (trans (+-identityʳ _) (trans (+-identityʳ _) (zeroˡ N))) ⟩
  0# ∎
  where
    LHS = (Cx * (Cy * N + z * (N * Ay)) + - (z * ((Cy * N + z * (N * Ay)) * Ax)))
          + (Cy * (Cx * N + z * (N * Ax)) + - (z * ((Cx * N + z * (N * Ax)) * Ay)))
    ρ : Fin 6 → Carrier
    ρ = lookup (Cx ∷ Cy ∷ Ax ∷ Ay ∷ N ∷ z ∷ [])
    open NS using (var; _⊕_; _⊗_; ⊝_)
    cx = var F.zero
    cy = var (F.suc F.zero)
    ax = var (F.suc (F.suc F.zero))
    ay = var (F.suc (F.suc (F.suc F.zero)))
    nn = var (F.suc (F.suc (F.suc (F.suc F.zero))))
    zz' = var (F.suc (F.suc (F.suc (F.suc (F.suc F.zero)))))
    e1 = (cx ⊗ (cy ⊗ nn ⊕ zz' ⊗ (nn ⊗ ay)) ⊕ ⊝ (zz' ⊗ ((cy ⊗ nn ⊕ zz' ⊗ (nn ⊗ ay)) ⊗ ax)))
         ⊕ (cy ⊗ (cx ⊗ nn ⊕ zz' ⊗ (nn ⊗ ax)) ⊕ ⊝ (zz' ⊗ ((cx ⊗ nn ⊕ zz' ⊗ (nn ⊗ ax)) ⊗ ay)))
    e2 = (((cx ⊗ cy ⊕ cy ⊗ cx) ⊗ nn ⊕ (cx ⊗ (zz' ⊗ (nn ⊗ ay)) ⊕ ⊝ (zz' ⊗ ((cx ⊗ nn) ⊗ ay))))
         ⊕ (cy ⊗ (zz' ⊗ (nn ⊗ ax)) ⊕ ⊝ (zz' ⊗ ((cy ⊗ nn) ⊗ ax))))
         ⊕ (⊝ (zz' ⊗ ((zz' ⊗ (nn ⊗ ay)) ⊗ ax)) ⊕ ⊝ (zz' ⊗ ((zz' ⊗ (nn ⊗ ax)) ⊗ ay)))
    -- z commutes past a creator: the two cross terms cancel.
    p2 : ∀ X Y → z * X ≈ X * z → X * (z * (N * Y)) + - (z * ((X * N) * Y)) ≈ 0#
    p2 X Y zX = trans (+-congˡ (-‿cong (sym lem))) (-‿inverseʳ _)
      where
        lem : X * (z * (N * Y)) ≈ z * ((X * N) * Y)
        lem = begin
          X * (z * (N * Y)) ≈⟨ sym (*-assoc X z _) ⟩
          (X * z) * (N * Y) ≈⟨ *-congʳ (sym zX) ⟩
          (z * X) * (N * Y) ≈⟨ *-assoc z X _ ⟩
          z * (X * (N * Y)) ≈⟨ *-congˡ (sym (*-assoc X N Y)) ⟩
          z * ((X * N) * Y) ∎
    p4 : - (z * ((z * (N * Ay)) * Ax)) + - (z * ((z * (N * Ax)) * Ay)) ≈ 0#
    p4 = begin
      - (z * ((z * (N * Ay)) * Ax)) + - (z * ((z * (N * Ax)) * Ay))
        ≈⟨ NS.solve ρ (⊝ (zz' ⊗ ((zz' ⊗ (nn ⊗ ay)) ⊗ ax)) ⊕ ⊝ (zz' ⊗ ((zz' ⊗ (nn ⊗ ax)) ⊗ ay)))
                      (⊝ ((zz' ⊗ zz') ⊗ (nn ⊗ (ay ⊗ ax ⊕ ax ⊗ ay)))) _ ⟩
      - ((z * z) * (N * (Ay * Ax + Ax * Ay)))
        ≈⟨ -‿cong (trans (*-congʳ zz) (trans (*-identityˡ _) (trans (*-congˡ ha) (zeroʳ N)))) ⟩
      - 0# ≈⟨ -0#≈0# ⟩
      0# ∎
      where open import Algebra.Properties.Ring E using (-0#≈0#)

normal-swap-adjacent' : ∀ x y s →
  normal (x ∷ y ∷ s) ≈ sp 1 • normal (y ∷ x ∷ s)
normal-swap-adjacent' x y s = begin
  normal (x ∷ y ∷ s) ≈⟨ +-congˡ (neg-• s0 _) ⟩
  A' ≈⟨ sub (core (C x) (C y) (A x) (A y) N z zz zCx zCy (hcc x y) (haa y x)) ⟩
  0# + - B' ≈⟨ trans (+-identityˡ _) (-‿cong refl) ⟩
  - B' ≈⟨ sym (trans (neg-• K.1# B'') (-‿cong (trans (1-• B'') (+-congˡ (neg-• s0 _))))) ⟩
  (K.- K.1#) • B'' ∎
  where
    s0 = sp (length s)
    N = normal s
    z = ι s0
    zz : z * z ≈ 1#
    zz = trans (sym (ι-* s0 s0)) (trans (ι-cong (sp-sp (length s))) ι-1)
    zCx = central s0 (C x)
    zCy = central s0 (C y)
    A' = C x * (C y * N + z * (N * A y)) + - (z * ((C y * N + z * (N * A y)) * A x))
    B' = C y * (C x * N + z * (N * A x)) + - (z * ((C x * N + z * (N * A x)) * A y))
    B'' = normal (y ∷ x ∷ s)
    -- p ≈ 0 + - q from p + q ≈ 0
    sub : A' + B' ≈ 0# → A' ≈ 0# + - B'
    sub e = begin
      A' ≈⟨ sym (+-identityʳ A') ⟩
      A' + 0# ≈⟨ +-congˡ (sym (-‿inverseʳ B')) ⟩
      A' + (B' + - B') ≈⟨ sym (+-assoc A' B' (- B')) ⟩
      (A' + B') + - B' ≈⟨ +-congʳ e ⟩
      0# + - B' ∎

-- Adjacent exchange in any context.
normal-swap-adjacent : ∀ p x y s →
  normal (p ++ x ∷ y ∷ s) ≈ sp 1 • normal (p ++ y ∷ x ∷ s)
normal-swap-adjacent p x y s =
  normal-prefix-smul p (x ∷ y ∷ s) (y ∷ x ∷ s) (sp 1) P.refl (normal-swap-adjacent' x y s)

------------------------------------------------------------------------
-- Moving one field across a block

normal-move-one : ∀ p x r s →
  normal (p ++ x ∷ (r ++ s)) ≈ sp (length r) • normal ((p ++ r) ++ x ∷ s)
normal-move-one p x []      s = trans (sym (1-• _)) (•-cong K.refl (normal-≡ (P.cong (λ q → q ++ x ∷ s) (P.sym (++-identityʳ p)))))
normal-move-one p x (y ∷ r) s = begin
  normal (p ++ x ∷ y ∷ (r ++ s))
    ≈⟨ normal-swap-adjacent p x y (r ++ s) ⟩
  sp 1 • normal (p ++ y ∷ x ∷ (r ++ s))
    ≈⟨ •-cong K.refl (normal-≡ (P.sym (++-assoc p (y ∷ []) (x ∷ (r ++ s))))) ⟩
  sp 1 • normal ((p ++ y ∷ []) ++ x ∷ (r ++ s))
    ≈⟨ •-cong K.refl (normal-move-one (p ++ y ∷ []) x r s) ⟩
  sp 1 • (sp (length r) • normal (((p ++ y ∷ []) ++ r) ++ x ∷ s))
    ≈⟨ sym (•-* _ _ _) ⟩
  (sp 1 K.* sp (length r)) • normal (((p ++ y ∷ []) ++ r) ++ x ∷ s)
    ≈⟨ •-cong (K.sym (sp-+ 1 (length r))) (normal-≡ (P.cong (λ q → q ++ x ∷ s) (++-assoc p (y ∷ []) r))) ⟩
  sp (suc (length r)) • normal ((p ++ y ∷ r) ++ x ∷ s) ∎

------------------------------------------------------------------------
-- Exchanging blocks

normal-swap-blocks : ∀ p l r s →
  normal (p ++ l ++ r ++ s) ≈ sp (length l ℕ.* length r) • normal (p ++ r ++ l ++ s)
normal-swap-blocks p []      r s = trans (sym (1-• _)) (•-cong K.refl (normal-≡ (P.cong (λ q → p ++ r ++ q) P.refl)))
normal-swap-blocks p (x ∷ l) r s = begin
  normal (p ++ x ∷ (l ++ r ++ s))
    ≈⟨ normal-≡ (P.sym (++-assoc p (x ∷ []) (l ++ r ++ s))) ⟩
  normal ((p ++ x ∷ []) ++ l ++ r ++ s)
    ≈⟨ normal-swap-blocks (p ++ x ∷ []) l r s ⟩
  sp (length l ℕ.* length r) • normal ((p ++ x ∷ []) ++ r ++ l ++ s)
    ≈⟨ •-cong K.refl (normal-≡ (++-assoc p (x ∷ []) (r ++ l ++ s))) ⟩
  sp (length l ℕ.* length r) • normal (p ++ x ∷ (r ++ (l ++ s)))
    ≈⟨ •-cong K.refl (normal-move-one p x r (l ++ s)) ⟩
  sp (length l ℕ.* length r) • (sp (length r) • normal ((p ++ r) ++ x ∷ (l ++ s)))
    ≈⟨ sym (•-* _ _ _) ⟩
  (sp (length l ℕ.* length r) K.* sp (length r)) • normal ((p ++ r) ++ x ∷ (l ++ s))
    ≈⟨ •-cong (K.trans (K.*-comm _ _) (K.sym (sp-+ (length r) (length l ℕ.* length r))))
              (normal-≡ (++-assoc p r (x ∷ (l ++ s)))) ⟩
  sp (length r ℕ.+ length l ℕ.* length r) • normal (p ++ r ++ x ∷ l ++ s) ∎

-- Exchange of two normal words.
normal-append-swap : ∀ l r → normal (l ++ r) ≈ sp (length l ℕ.* length r) • normal (r ++ l)
normal-append-swap l r =
  trans (normal-≡ (P.sym (P.cong (l ++_) (++-identityʳ r))))
  (trans (normal-swap-blocks [] l r [])
         (•-cong K.refl (normal-≡ (P.cong (r ++_) (++-identityʳ l)))))
