# `mul-counterexample2.agda` が反論していること

`src/mul-counterexample2.agda` の狙いは、`src/mul.agda` の自然数上の証明を否定することではない。むしろ逆で、まず自然数 `ℕ` の範囲では何がきちんと決まり、そこから先の文字列・リストの話では何が決まらないのかを、公理系に寄せて切り分けている。

反論対象は、

- `x * y = y * x` なんて誰でも知っている
- `"abc" × "de"` と `"de" × "abc"` の見た目が違うのは当たり前だ

といった低い水準の話ではない。問題にしているのは、自然数の乗法についてのペアノ的な再帰公理から、そのまま文字列やリストにおける「正しい掛け方」や「本質的な掛順」まで出てくるか、という点である。

まず `RightRecursiveMultiplication` は

```agda
x ⊗ zero ≡ zero
x ⊗ suc y ≡ (x ⊗ y) + x
```

という、`mul.agda` の `_*_` が満たしている右再帰の公理だけを record として取り出したものだ。続く

```agda
right-recursive-unique :
  RightRecursiveMultiplication _⊗_ →
  ∀ x y → x ⊗ y ≡ x * y
```

は、これらの公理を満たす自然数上の演算は、値として `_*_` に一致することを示している。したがって、このモジュールは「ペアノ風の乗法定義は自然数上で何も決めていない」と言っているのではない。自然数上の関数としての乗法は、ここできちんと押さえている。

ただし、その次が重要だ。同じファイルには

```agda
zero *ˡ y = zero
suc x *ˡ y = y + (x *ˡ y)
```

という左再帰版 `_*ˡ_` があり、

```agda
*ˡ≡* : ∀ x y → x *ˡ y ≡ x * y
```

まで証明してある。つまり、自然数上で同じ関数を与える提示の仕方は一通りではない。右再帰で書いたこと自体から、「この向きが掛け算の本質だ」とまでは言えない。

さらに、文字列やリストへ話を移すと、決定性はもっと弱くなる。`LengthRealization` は

```agda
len (xs ∙ ys) ≡ len xs * len ys
```

だけを要求する。これは「リスト演算が自然数の乗法を長さについて実現する」という条件だが、ここからリスト値そのものの形は決まらない。

実際、このモジュールでは二つの実現を並べている。

- `_**_` : `ys` の長さだけ `xs` を繰り返す
- `swap-repeat xs ys = ys ** xs` : `xs` の長さだけ `ys` を繰り返す

両者はともに長さについては自然数の乗法を実現する。前者は `**-len` で直ちに、後者は `swap-repeat-len` すなわち `**-len` と `*-comm` を組み合わせることで得られる。

```agda
len (xs ** ys) ≡ len xs * len ys
len (swap-repeat xs ys) ≡ len xs * len ys
```

さらに、この二つの実現は任意の入力について長さでは一致する。

```agda
same-length-realizations :
  {A : Set} → (xs ys : List A) →
  len (xs ** ys) ≡ len (swap-repeat xs ys)
```

しかし具体例 `abc` と `de` では、

```agda
same-length-two-realizations :
  len (abc ** de) ≡ len (swap-repeat abc de)

different-word-realizations :
  (abc ** de) ≢ (swap-repeat abc de)
```

が成り立つ。しかもここでの非等値性は抽象的ではなく、実際に

```agda
abc ** de
```

は `a ∷ b ∷ c ∷ a ∷ b ∷ c ∷ []` に簡約され、

```agda
swap-repeat abc de
```

は `d ∷ e ∷ d ∷ e ∷ d ∷ e ∷ []` に簡約される。先頭要素の時点で `a` と `d` が食い違うので、長さが一致していても、語としては別物である。

ここで言いたいのは単純だ。このファイルで切り出した自然数乗法の再帰公理が決めるのは、自然数上の乗法の値までである。そこからさらに

- 文字列の掛け算は必ず左側文字列の反復である
- あるいは必ず右側文字列の反復である
- 掛順の意味は文字列レベルでも本質的に固定される

といった主張は出てこない。そこへ進みたいなら、自然数の公理とは別に、文字列やリストに対する追加の意味論を明示する必要がある。
