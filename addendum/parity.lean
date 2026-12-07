-- Lecture VI, the parity point, in core Lean 4.36.0 (no Mathlib).
-- Abstract version: an ultrafilter U on ℕ is given by its axioms; hypernaturals are
-- sequences ℕ → ℕ identified when they agree on a set in U; ω is the sequence id.
-- This does NOT construct a non-principal ultrafilter (that needs choice) and is not
-- Mathlib's `Hyperreal`; it checks only the combinatorial core of the parity point.

structure UF where
  mem : (Nat → Prop) → Prop
  univ : mem (fun _ => True)
  empty_not : ¬ mem (fun _ => False)
  up : ∀ {A B : Nat → Prop}, mem A → (∀ n, A n → B n) → mem B
  inter : ∀ {A B : Nat → Prop}, mem A → mem B → mem (fun n => A n ∧ B n)
  ultra : ∀ A : Nat → Prop, mem A ∨ mem (fun n => ¬ A n)

namespace UF
variable (U : UF)

/-- germ equality: f and g agree on a set in U -/
def eq (f g : Nat → Nat) : Prop := U.mem (fun n => f n = g n)

def Even' (n : Nat) : Prop := ∃ k, n = 2 * k

/-- "ω is even": ω (the germ of the identity) equals twice some hypernatural. -/
def omegaEven : Prop := ∃ g : Nat → Nat, U.eq (fun n => n) (fun n => 2 * g n)
/-- "ω is odd": ω equals twice some hypernatural plus one. -/
def omegaOdd : Prop := ∃ g : Nat → Nat, U.eq (fun n => n) (fun n => 2 * g n + 1)

/-- ω is even exactly when the set of even numbers belongs to U. -/
theorem omegaEven_iff : U.omegaEven ↔ U.mem Even' := by
  constructor
  · rintro ⟨g, h⟩
    exact U.up h (fun n hn => ⟨g n, hn⟩)
  · intro h
    refine ⟨fun n => n / 2, U.up h ?_⟩
    intro n ⟨k, hk⟩
    show n = 2 * (n / 2)
    omega

theorem omegaOdd_iff : U.omegaOdd ↔ U.mem (fun n => ¬ Even' n) := by
  constructor
  · rintro ⟨g, h⟩
    refine U.up h ?_
    intro n hn ⟨k, hk⟩
    have hn' : n = 2 * g n + 1 := hn
    omega
  · intro h
    refine ⟨fun n => n / 2, U.up h ?_⟩
    intro n hn
    show n = 2 * (n / 2) + 1
    have : ¬ ∃ k, n = 2 * k := hn
    have h2 : n % 2 = 1 := by
      by_cases h : n % 2 = 0
      · exact absurd ⟨n / 2, by omega⟩ this
      · omega
    omega

/-- Each ultrafilter gives ω a definite parity: even or odd. -/
theorem definite_parity : U.omegaEven ∨ U.omegaOdd := by
  rcases U.ultra Even' with h | h
  · exact Or.inl ((U.omegaEven_iff).2 h)
  · exact Or.inr ((U.omegaOdd_iff).2 h)

/-- And not both. -/
theorem not_both : ¬ (U.omegaEven ∧ U.omegaOdd) := by
  rintro ⟨he, ho⟩
  have h1 := (U.omegaEven_iff).1 he
  have h2 := (U.omegaOdd_iff).1 ho
  exact U.empty_not (U.up (U.inter h1 h2) (fun n ⟨a, b⟩ => absurd a b))

end UF

-- The ultrafilter at 0 (principal) gives ω = 0 even; at 1, odd. So "which ultrafilter" can matter.
def principal (m : Nat) : UF where
  mem A := A m
  univ := trivial
  empty_not := fun h => h
  up := fun h hAB => hAB _ h
  inter := fun ha hb => ⟨ha, hb⟩
  ultra := fun A => by by_cases h : A m <;> simp [h]

example : (principal 0).omegaEven := (UF.omegaEven_iff _).2 ⟨0, rfl⟩
example : (principal 1).omegaOdd := (UF.omegaOdd_iff _).2 (fun ⟨k, hk⟩ => by omega)

#print axioms UF.omegaEven_iff
#print axioms UF.omegaOdd_iff
#print axioms UF.definite_parity
#print axioms UF.not_both
