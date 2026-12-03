{-# OPTIONS --cubical-compatible --safe #-}

module mul-counterexample where

open import Relation.Binary.PropositionalEquality
open import mul

_*ˡ_ : ℕ → ℕ → ℕ
zero *ˡ y = zero
(suc x) *ˡ y = y + (x *ˡ y)

*ˡ≡* : ∀ x y → (x *ˡ y) ≡ (x * y)
*ˡ≡* zero y = sym (*-comm zero y)
*ˡ≡* (suc x) y = begin
   (suc x) *ˡ y ≡⟨⟩
   y + (x *ˡ y) ≡⟨ cong (λ k → y + k) (*ˡ≡* x y) ⟩
   y + (x * y) ≡⟨ sym (*-distr-l-2 {x} {y}) ⟩
   (suc x) * y ∎ where open ≡-Reasoning

data Atom : Set where
  a : Atom
  b : Atom

xs : List Atom
xs = a ∷ (b ∷ [])

ys : List Atom
ys = b ∷ []

same-length-different-repetition : len (xs ** ys) ≡ len (ys ** xs)
same-length-different-repetition = begin
   len (xs ** ys) ≡⟨ **-len xs ys ⟩
   len xs * len ys ≡⟨ *-comm (len xs) (len ys) ⟩
   len ys * len xs ≡⟨ sym (**-len ys xs) ⟩
   len (ys ** xs) ∎ where open ≡-Reasoning

repetition-order-matters : (xs ** ys) ≢ (ys ** xs)
repetition-order-matters ()
