-- Heidegger-Likeness: Nachprüfungen zu den Aristoteles-Vorlesungen / checks for the Aristotle lectures
-- Lean 4.36.0, core only, no imports, no Mathlib. Run: lean checks.lean  (output in checks.out), 6 Dec 2026.

-- L3: Darapti braucht die Existenz des Mittelbegriffs
theorem darapti {α : Type} (M P S : α → Prop)
    (hM : ∃ x, M x) (h1 : ∀ x, M x → P x) (h2 : ∀ x, M x → S x) :
    ∃ x, S x ∧ P x :=
  match hM with
  | ⟨x, hx⟩ => ⟨x, h2 x hx, h1 x hx⟩

theorem darapti_fails_on_empty :
    ¬ (∀ (M P S : Empty → Prop), (∀ x, M x → P x) → (∀ x, M x → S x) → ∃ x, S x ∧ P x) :=
  fun h => match h (fun _ => True) (fun _ => True) (fun _ => True)
      (fun x _ => nomatch x) (fun x _ => nomatch x) with
    | ⟨x, _⟩ => nomatch x

-- L3: Baroco direkt, ohne Reductio
theorem baroco {α : Type} (M P S : α → Prop)
    (h1 : ∀ x, M x → P x) (h2 : ∃ x, S x ∧ ¬ P x) : ∃ x, S x ∧ ¬ M x :=
  match h2 with
  | ⟨x, hs, hp⟩ => ⟨x, hs, fun hm => hp (h1 x hm)⟩

-- L3: die "existentielle Hälfte" (nicht jedem -> einem nicht), klassisch
theorem not_all_to_some_not {α : Type} (S M : α → Prop)
    (h : ¬ ∀ x, S x → M x) : ∃ x, S x ∧ ¬ M x :=
  Classical.byContradiction fun hne =>
    h fun x hs => Classical.byContradiction fun hm => hne ⟨x, hs, hm⟩

-- L4: doppelte Negation des ausgeschlossenen Dritten, ohne Axiom
theorem em_negneg (p : Prop) : ¬¬(p ∨ ¬ p) :=
  fun h => h (Or.inr fun hp => h (Or.inl hp))

-- L3/L12: die existentielle Hälfte als Schema (alle Typen, alle Prädikate)
-- ergibt die doppelte Negationsbeseitigung, ohne Axiom
theorem half_implies_dne
    (H : ∀ (α : Type) (S M : α → Prop), (¬ ∀ x, S x → M x) → ∃ x, S x ∧ ¬ M x)
    (p : Prop) (hnn : ¬¬ p) : p :=
  match H {_u : Unit // p} (fun _ => True) (fun _ => False)
      (fun hall => hnn fun hp => hall ⟨(), hp⟩ trivial) with
  | ⟨x, _, _⟩ => x.2

theorem half_implies_em
    (H : ∀ (α : Type) (S M : α → Prop), (¬ ∀ x, S x → M x) → ∃ x, S x ∧ ¬ M x)
    (p : Prop) : p ∨ ¬ p :=
  half_implies_dne H (p ∨ ¬ p) (em_negneg p)

-- L4: bool_em, zwei Beweise
theorem bool_em_simp (b : Bool) : b = true ∨ b = false := by cases b <;> simp
theorem bool_em_plain (b : Bool) : b = true ∨ b = false := by
  cases b
  · exact Or.inr rfl
  · exact Or.inl rfl

-- L8: Universen und impredikatives Prop
#check ((α : Type) → α → α)
def Ind (n : Nat) : Prop := ∀ P : Nat → Prop, P 0 → (∀ k, P k → P (k+1)) → P n
theorem all_ind : ∀ n, Ind n := by
  intro n
  induction n with
  | zero => exact fun _ h0 _ => h0
  | succ k ih => exact fun P h0 hs => hs k (ih P h0 hs)

-- L9: Feynmans zwei Zeugen, nachgebaut
def dbl : Nat → Nat
  | 0 => 0
  | n+1 => dbl n + 2
def pupil (n : Nat) : Nat := if n ≤ 1000 then 2 * n else 2 * n + 2 * (n - 1000)
theorem agree_to_1000 : ∀ n, n < 1001 → dbl n = pupil n := by decide +kernel
theorem part_at_1001 : dbl 1001 ≠ pupil 1001 := by decide +kernel
#eval [(1000, dbl 1000, pupil 1000), (1001, dbl 1001, pupil 1001), (1002, dbl 1002, pupil 1002)]

-- L10: von Neumanns Spiel, A = [[3,-1],[-2,1]], skaliert auf ganze Zahlen
-- 7 * payoff(3/7, q) = 1 und 7 * payoff(p, 2/7) = 1, mit payoff = 7pq - 2p - 3q + 1
example (q : Int) : 3 * 7 * q - 2 * 3 - 3 * 7 * q + 7 = 1 := by omega
example (p : Int) : 7 * p * 2 - 2 * 7 * p - 3 * 2 + 7 = 1 := by omega
-- payoff aus der Matrix, an den Ecken (p,q in {0,1}) ausgewertet; bilinear, also genügt das
#eval [(0,0),(0,1),(1,0),(1,1)].map fun (pq : Int × Int) =>
  let (p, q) := pq
  (3*p*q - p*(1-q) - 2*(1-p)*q + (1-p)*(1-q), 7*p*q - 2*p - 3*q + 1)


-- L11: Cantors Satz in Kernfassung (Prädikate statt Mathlibs Set)
theorem cantor_pred {α : Type} (f : α → α → Prop) : ¬ ∀ g : α → Prop, ∃ a, f a = g :=
  fun h => match h (fun x => ¬ f x x) with
    | ⟨a, ha⟩ =>
      have e : f a a = ¬ f a a := congrFun ha a
      have hn : ¬ f a a := fun hfa => (e ▸ hfa) hfa
      hn (e ▸ hn)

#print axioms darapti
#print axioms darapti_fails_on_empty
#print axioms baroco
#print axioms not_all_to_some_not
#print axioms em_negneg
#print axioms half_implies_dne
#print axioms half_implies_em
#print axioms bool_em_simp
#print axioms bool_em_plain
#print axioms Classical.em
#print axioms all_ind
#print axioms agree_to_1000
#print axioms part_at_1001
#print axioms cantor_pred
