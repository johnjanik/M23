/-
The simp set `codes`: lemmas that rewrite the code of a product of named permutations
into a computation on numbers.
-/
import Mathlib.Tactic.Attr.Register

/-- Lemmas that turn `code` of an expression into arithmetic on codes. -/
register_simp_attr codes
