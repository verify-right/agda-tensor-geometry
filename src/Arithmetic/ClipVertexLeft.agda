{-# OPTIONS --safe --without-K #-}
-- Every vertex of a closed walk lies to the left of each of its edges.
--
-- Let a closed walk from s list the edges E₁ ++ a ∷ E₂ and put q = s + ΣE₁ (the
-- start of the edge a). If no negative cross a · precedes a positive one along
-- the cyclic list a ∷ E₂ ++ E₁ (`NBP a`, Arithmetic.ClipChordSide), then
--
-- Theorem `left-of`. cross a (v − q) ≥ 0 for every vertex v of the walk.
--
-- Proof. A vertex is q + Σ(prefix of the cyclic list a ∷ E₂ ++ E₁). Every prefix has
-- cross a-sum ≥ 0 (Arithmetic.ClipChordSide.prefix).
module Arithmetic.ClipVertexLeft where

open import Arithmetic.ClipChordSide using (NBP; gs; gs-sumV; prefix)
open import Arithmetic.ConvexSplit using (Point; add; diff)
open import Arithmetic.PolygonPerimeter using (sumV; sumV-++)
open import Arithmetic.PolygonRotate using (vertices-split)
open import Arithmetic.ProjectionChain using (Vec; cross; vertices)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Properties using (++-assoc)
open import Data.List.Relation.Unary.AllPairs using (AllPairs)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product.Base using (_×_; _,_; ∃)
open import Data.Rational.Base using (ℚ; 0ℚ; _+_; _-_; _*_; _≤_)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)

private
  -- A vertex of a walk is the start plus the sum of a prefix.
  vertex-prefix : ∀ p E {v} → v ∈ vertices p E → ∃ λ P → ∃ λ R → E ≡ P ++ R × v ≡ add p (sumV P)
  vertex-prefix p [] (here eq) = [] , [] , refl , trans eq (cong₂ _,_ (sym (Q.+-identityʳ _)) (sym (Q.+-identityʳ _)))
  vertex-prefix p (e ∷ E) (here eq) = [] , e ∷ E , refl , trans eq (cong₂ _,_ (sym (Q.+-identityʳ _)) (sym (Q.+-identityʳ _)))
  vertex-prefix p (e ∷ E) (there m) with vertex-prefix _ E m
  ... | P , R , eq , ve = e ∷ P , R , cong (e ∷_) eq , trans ve (step p e (sumV P))
    where
    step : ∀ p e s → add (add p e) s ≡ add p (add e s)
    step (a , b) (c , d) (e , f) = cong₂ _,_ (Q.+-assoc a c e) (Q.+-assoc b d f)

  diff-add : ∀ q p → diff (add q p) q ≡ p
  diff-add (a , b) (c , d) = cong₂ _,_ (l a c) (l b d)
    where
    l : ∀ a c → (a + c) - a ≡ c
    l = solve-∀

  -- With S₁ + S₂ = 0: (s + P) − (s + S₁) = S₂ + P.
  diff-shift : ∀ s P S₁ S₂ → add S₁ S₂ ≡ (0ℚ , 0ℚ) → diff (add s P) (add s S₁) ≡ add S₂ P
  diff-shift (s₁ , s₂) (p₁ , p₂) (a₁ , a₂) (b₁ , b₂) h = cong₂ _,_ (l s₁ p₁ a₁ b₁ (cong proj₁′ h)) (l s₂ p₂ a₂ b₂ (cong proj₂′ h))
    where
    proj₁′ = λ { (x , _) → x }
    proj₂′ = λ { (_ , y) → y }
    l : ∀ s p a b → a + b ≡ 0ℚ → (s + p) - (s + a) ≡ b + p
    l s p a b e = trans (idn s p a b) (trans (cong (λ z → (b + p) - z) e) (sub0 (b + p)))
      where
      idn : ∀ s p a b → (s + p) - (s + a) ≡ (b + p) - (a + b)
      idn = solve-∀
      sub0 : ∀ x → x - 0ℚ ≡ x
      sub0 = solve-∀

  cross-zero : ∀ a → cross a (0ℚ , 0ℚ) ≡ 0ℚ
  cross-zero (a₁ , a₂) = z a₁ a₂
    where
    z : ∀ a₁ a₂ → a₁ * 0ℚ - a₂ * 0ℚ ≡ 0ℚ
    z = solve-∀

  cancel : ∀ A B → add A B ≡ (0ℚ , 0ℚ) → add B A ≡ (0ℚ , 0ℚ)
  cancel (a , b) (c , d) h = trans (cong₂ _,_ (Q.+-comm c a) (Q.+-comm d b)) h

  -- add s Σ ≡ s gives Σ ≡ 0.
  closed : ∀ s A → add s A ≡ s → A ≡ (0ℚ , 0ℚ)
  closed (s₁ , s₂) (a , b) h = cong₂ _,_ (l s₁ a (cong (λ { (x , _) → x }) h)) (l s₂ b (cong (λ { (_ , y) → y }) h))
    where
    l : ∀ s a → s + a ≡ s → a ≡ 0ℚ
    l s a e = trans (idn s a) (trans (cong (λ z → z - s) e) (Q.+-inverseʳ s))
      where
      idn : ∀ s a → a ≡ (s + a) - s
      idn = solve-∀

-- Theorem. Every vertex of the closed walk E₁ ++ a ∷ E₂ from s lies on the left of the edge a.
left-of : ∀ {a} s E₁ E₂ → AllPairs (NBP a) (a ∷ E₂ ++ E₁) → add s (sumV (E₁ ++ a ∷ E₂)) ≡ s →
  ∀ {v} → v ∈ vertices s (E₁ ++ a ∷ E₂) → 0ℚ ≤ cross a (diff v (add s (sumV E₁)))
left-of {a} s E₁ E₂ ap cl {v} m = go (vertices-split s E₁ (a ∷ E₂) m)
  where
  h : add (sumV E₁) (sumV (a ∷ E₂)) ≡ (0ℚ , 0ℚ)
  h = trans (sym (sumV-++ E₁ (a ∷ E₂))) (closed s _ cl)

  tot : gs a ((a ∷ E₂) ++ E₁) ≡ 0ℚ
  tot = trans (sym (gs-sumV a ((a ∷ E₂) ++ E₁)))
          (trans (cong (cross a) (trans (sumV-++ (a ∷ E₂) E₁) (cancel (sumV E₁) (sumV (a ∷ E₂)) h))) (cross-zero a))

  go : v ∈ vertices s E₁ ⊎ v ∈ vertices (add s (sumV E₁)) (a ∷ E₂) → 0ℚ ≤ cross a (diff v (add s (sumV E₁)))
  go (inj₂ m′) = finish (vertex-prefix _ (a ∷ E₂) m′)
    where
    finish : (∃ λ P → ∃ λ R → a ∷ E₂ ≡ P ++ R × v ≡ add (add s (sumV E₁)) (sumV P)) →
      0ℚ ≤ cross a (diff v (add s (sumV E₁)))
    finish (P , R , eq , ve) = subst (0ℚ ≤_) (sym e)
        (prefix a P (R ++ E₁) (subst (AllPairs (NBP a)) eqL ap) (subst (λ l → gs a l ≡ 0ℚ) eqL tot))
      where
      eqL : (a ∷ E₂) ++ E₁ ≡ P ++ (R ++ E₁)
      eqL = trans (cong (_++ E₁) eq) (++-assoc P R E₁)
      e : cross a (diff v (add s (sumV E₁))) ≡ gs a P
      e = trans (cong (λ z → cross a (diff z (add s (sumV E₁)))) ve)
            (trans (cong (cross a) (diff-add (add s (sumV E₁)) (sumV P))) (gs-sumV a P))
  go (inj₁ m′) = finish (vertex-prefix s E₁ m′)
    where
    finish : (∃ λ P → ∃ λ R → E₁ ≡ P ++ R × v ≡ add s (sumV P)) → 0ℚ ≤ cross a (diff v (add s (sumV E₁)))
    finish (P , R , eq , ve) = subst (0ℚ ≤_) (sym e)
        (prefix a ((a ∷ E₂) ++ P) R (subst (AllPairs (NBP a)) eqL ap) (subst (λ l → gs a l ≡ 0ℚ) eqL tot))
      where
      eqL : (a ∷ E₂) ++ E₁ ≡ ((a ∷ E₂) ++ P) ++ R
      eqL = trans (cong ((a ∷ E₂) ++_) eq) (sym (++-assoc (a ∷ E₂) P R))
      e : cross a (diff v (add s (sumV E₁))) ≡ gs a ((a ∷ E₂) ++ P)
      e = trans (cong (λ z → cross a (diff z (add s (sumV E₁)))) ve)
            (trans (cong (cross a) (diff-shift s (sumV P) (sumV E₁) (sumV (a ∷ E₂)) h))
              (trans (cong (cross a) (sym (sumV-++ (a ∷ E₂) P))) (gs-sumV a ((a ∷ E₂) ++ P))))
