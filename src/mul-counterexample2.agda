{-# OPTIONS --cubical-compatible --safe #-}

module mul-counterexample2 where

open import Relation.Binary.PropositionalEquality
open import mul

record RightRecursiveMultiplication (_⊗_ : ℕ → ℕ → ℕ) : Set where
  field
    zeroʳ : ∀ x → x ⊗ zero ≡ zero
    sucʳ : ∀ x y → x ⊗ suc y ≡ (x ⊗ y) + x

open RightRecursiveMultiplication

*-right-recursive : RightRecursiveMultiplication _*_
*-right-recursive = record
  { zeroʳ = λ x → refl
  ; sucʳ = λ x y → refl
  }

right-recursive-unique :
  {_⊗_ : ℕ → ℕ → ℕ} →
  RightRecursiveMultiplication _⊗_ →
  ∀ x y → x ⊗ y ≡ x * y
right-recursive-unique {_⊗_ = _⊗_} axi x zero = zeroʳ axi x
right-recursive-unique {_⊗_ = _⊗_} axi x (suc y) = begin
   x ⊗ suc y ≡⟨ sucʳ axi x y ⟩
   (x ⊗ y) + x ≡⟨ cong (λ k → k + x) (right-recursive-unique axi x y) ⟩
   (x * y) + x ≡⟨⟩
   x * suc y ∎ where open ≡-Reasoning

record LeftRecursiveMultiplication (_⊗_ : ℕ → ℕ → ℕ) : Set where
  field
    zeroˡ : ∀ y → zero ⊗ y ≡ zero
    sucˡ : ∀ x y → suc x ⊗ y ≡ y + (x ⊗ y)

open LeftRecursiveMultiplication

_*ˡ_ : ℕ → ℕ → ℕ
zero *ˡ y = zero
(suc x) *ˡ y = y + (x *ˡ y)

*ˡ-left-recursive : LeftRecursiveMultiplication _*ˡ_
*ˡ-left-recursive = record
  { zeroˡ = λ y → refl
  ; sucˡ = λ x y → refl
  }

*ˡ≡* : ∀ x y → x *ˡ y ≡ x * y
*ˡ≡* zero y = sym (*-comm zero y)
*ˡ≡* (suc x) y = begin
   suc x *ˡ y ≡⟨ sucˡ *ˡ-left-recursive x y ⟩
   y + (x *ˡ y) ≡⟨ cong (λ k → y + k) (*ˡ≡* x y) ⟩
   y + (x * y) ≡⟨ sym (*-distr-l-2 {x} {y}) ⟩
   suc x * y ∎ where open ≡-Reasoning

record LengthRealization {A : Set} (_∙_ : List A → List A → List A) : Set where
  field
    len-hom : ∀ xs ys → len (xs ∙ ys) ≡ len xs * len ys

open LengthRealization

repeat-left-realization : {A : Set} → LengthRealization (_**_ {A = A})
repeat-left-realization = record
  { len-hom = **-len
  }

swap-repeat : {A : Set} → List A → List A → List A
swap-repeat xs ys = ys ** xs

swap-repeat-len : {A : Set} → (xs ys : List A) → len (swap-repeat xs ys) ≡ len xs * len ys
swap-repeat-len xs ys = begin
   len (swap-repeat xs ys) ≡⟨⟩
   len (ys ** xs) ≡⟨ **-len ys xs ⟩
   len ys * len xs ≡⟨ *-comm (len ys) (len xs) ⟩
   len xs * len ys ∎ where open ≡-Reasoning

repeat-right-realization : {A : Set} → LengthRealization (swap-repeat {A = A})
repeat-right-realization = record
  { len-hom = swap-repeat-len
  }

same-length-realizations :
  {A : Set} → (xs ys : List A) → len (xs ** ys) ≡ len (swap-repeat xs ys)
same-length-realizations xs ys = begin
   len (xs ** ys) ≡⟨ **-len xs ys ⟩
   len xs * len ys ≡⟨ sym (swap-repeat-len xs ys) ⟩
   len (swap-repeat xs ys) ∎ where open ≡-Reasoning

data Atom : Set where
  a : Atom
  b : Atom
  c : Atom
  d : Atom
  e : Atom

abc : List Atom
abc = a ∷ (b ∷ (c ∷ []))

de : List Atom
de = d ∷ (e ∷ [])

same-length-two-realizations : len (abc ** de) ≡ len (swap-repeat abc de)
same-length-two-realizations = same-length-realizations abc de

abc**de-normal-form : abc ** de ≡ a ∷ (b ∷ (c ∷ (a ∷ (b ∷ (c ∷ [])))))
abc**de-normal-form = refl

swap-repeat-abc-de-normal-form :
  swap-repeat abc de ≡ d ∷ (e ∷ (d ∷ (e ∷ (d ∷ (e ∷ [])))))
swap-repeat-abc-de-normal-form = refl

a∷_≢d∷_ : ∀ {xs ys} → (a ∷ xs) ≢ (d ∷ ys)
a∷_≢d∷_ ()

different-word-realizations : (abc ** de) ≢ (swap-repeat abc de)
different-word-realizations eq =
  a∷_≢d∷_
    (trans
      (sym abc**de-normal-form)
      (trans eq swap-repeat-abc-de-normal-form))
