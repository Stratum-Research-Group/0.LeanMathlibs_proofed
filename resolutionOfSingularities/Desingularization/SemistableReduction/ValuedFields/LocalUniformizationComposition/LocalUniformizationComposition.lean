import Desingularization.SemistableReduction.ValuedFields.LocalUniformizationComposition.LocalUniformizationProperties
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.LocalUniformization

section
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem lt_of_add_one_le {a : Cardinal.{u}} {n : ℕ} (h : a + 1 ≤ n) : a < n := by
  have ha : a < Cardinal.aleph0 :=
    lt_of_le_of_lt (le_trans (self_le_add_right a 1) h) (Cardinal.natCast_lt_aleph0)
  obtain ⟨m, rfl⟩ := Cardinal.lt_aleph0.1 ha
  exact_mod_cast (by exact_mod_cast h : m + 1 ≤ n)

theorem localUniformization_of_compose (hMS : SemistableModelExists k Ω w) (hA : AbhyankarInequality k Ω w) : LocalUniformizationOfTowers k Ω w := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hTP K hK hn
    by_cases hc : HasPositiveCorank w K
    · obtain ⟨l, T, hT⟩ := hTP K hK hn hc
      refine hMS K l T hK hT fun l' hl' ht => ?_
      have hlt : Algebra.trdeg k l' < n := ht ▸ lt_of_add_one_le (hT.2.1 ▸ hn)
      obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.1 (hlt.trans Cardinal.natCast_lt_aleph0)
      have hmn : m < n := by exact_mod_cast hm ▸ hlt
      exact ih m hmn (fun K' h1 h2 h3 => hTP K' h1 (h2.trans (by exact_mod_cast hmn.le)) h3) l' hl' hm.le
    · exact hA K hK hc

end

theorem forall_localUniformization_of_compose {k : Type u} [Field k] (hAmb : ambient k)
    (H : ∀ (Ω : Type u) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0),
      Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued (w.comap (algebraMap k Ω)) → LocalUniformizationTransfer k Ω w ∧ SemistableModelExists k Ω w ∧ AbhyankarInequality k Ω w ∧ ∀ n, TowerLocalUniformization k Ω w n)
    (n : ℕ) : LocalUniformizationForAll k n := by
  intro K _ _ v hv hn
  obtain ⟨Ω, _, _, _, w, F, hF, ht, hback⟩ := hAmb K v hv
  obtain ⟨hB, hMS, hA, hT⟩ := H Ω w hF.2.1
  exact hback (hB F hF (localUniformization_of_compose hMS hA n (hT n) F hF (ht.trans_le hn)))

def HasFiniteTranscendenceDegree : Prop :=
  ∀ (k K : Type u) [Field k] [Field K] [Algebra k K], Algebra.EssFiniteType k K →
    ∃ n : ℕ, Algebra.trdeg k K ≤ n

theorem localUniformization_compose_finite : HasFiniteTranscendenceDegree.{u} := fun k K _ _ _ h => by
  obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.1 (trdeg_lt_aleph0 k K)
  exact ⟨n, hn.le⟩

theorem posCharLocalUniformizationMonomialDenominators_of_compose
    (hAll : ∀ (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [CharP k p] (n : ℕ), LocalUniformizationForAll k n)
    (hFin : HasFiniteTranscendenceDegree.{u}) : Desingularization.SemistableReduction.PositiveCharUniformization.PosCharLocalUniformizationMonomialDenominators.{u} := by
  intro p _ C _ _ vC hC L _ _ v hv
  have e : v.comap (algebraMap C L) = vC := Valuation.ext hv.2
  obtain ⟨n, hn⟩ := hFin C L hv.1
  obtain ⟨t, h0, h1⟩ := hC.2.1
  have hV : IsValuedFunctionFieldOverGround C v :=
    ⟨hv.1, e ▸ hC, algebraMap C L t, by rw [hv.2]; exact h0, by rw [hv.2]; exact h1⟩
  exact e ▸ hAll p C n L v hV hn

end Desingularization.SemistableReduction.RegularModels.LocalUniformization
