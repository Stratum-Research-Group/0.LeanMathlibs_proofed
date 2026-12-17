import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductions

open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LocalMonomialization

section
variable (k : Type u) [Field k] (Ω : Type u) [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)

variable {k Ω w}

theorem lt_of_add_one_le {a : Cardinal.{u}} {n : ℕ} (h : a + 1 ≤ n) : a < n := by
  have ha : a < Cardinal.aleph0 :=
    lt_of_le_of_lt (le_trans (self_le_add_right a 1) h) (Cardinal.natCast_lt_aleph0)
  obtain ⟨m, rfl⟩ := Cardinal.lt_aleph0.1 ha
  exact_mod_cast (by exact_mod_cast h : m + 1 ≤ n)

theorem localMonomializationOfTerminalPoints_of_abhyankar (hMS : MonomializationOfTerminal k Ω w) (hA : AbhyankarLocalMonomialization k Ω w) : LocalMonomializationOfTerminalPoints k Ω w := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hTP K hK hn
    by_cases hc : HasPosCorank w K
    · obtain ⟨l, T, hT⟩ := hTP K hK hn hc
      refine hMS K l T hK hT fun l' hl' ht => ?_
      have hlt : Algebra.trdeg k l' < n := ht ▸ lt_of_add_one_le (hT.2.1 ▸ hn)
      obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.1 (hlt.trans Cardinal.natCast_lt_aleph0)
      have hmn : m < n := by exact_mod_cast hm ▸ hlt
      exact ih m hmn (fun K' h1 h2 h3 => hTP K' h1 (h2.trans (by exact_mod_cast hmn.le)) h3) l' hl' hm.le
    · exact hA K hK hc

end

end Desingularization.SemistableReduction.LocalMonomialization
