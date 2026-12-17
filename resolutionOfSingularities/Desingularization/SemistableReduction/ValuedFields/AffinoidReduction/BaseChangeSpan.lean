import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.BaseChangeMap
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.BaseChange
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves

section
variable {P Q : Type u} [NormedField P] [NormedField Q] {σ τ : Type}

theorem map_smul_eq (i : P →+* Q) (a : P) (x : MvPowerSeries τ P) :
    MvPowerSeries.map i (a • x) = i a • MvPowerSeries.map i x := by
  ext I; simp [MvPowerSeries.coeff_map]

theorem span_map {ι' : Type*} (i : P →+* Q) (f : ι' → MvPowerSeries τ P) (x : MvPowerSeries τ P)
    (hx : x ∈ Submodule.span P (Set.range f)) :
    MvPowerSeries.map i x ∈ Submodule.span Q (Set.range fun a => MvPowerSeries.map i (f a)) := by
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨a, rfl⟩ := hx; exact Submodule.subset_span ⟨a, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx => rw [map_smul_eq]; exact Submodule.smul_mem _ _ hx

theorem range_subset_sphere (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖) (h : Desingularization.SemistableReduction.RegularModels.GeometricFields.IsSphericallyComplete P) :
    Desingularization.SemistableReduction.RegularModels.GeometricFields.IsSphericallyComplete i.fieldRange := by
  let e := i.rangeRestrictField
  have hd : ∀ a b, dist (e a) (e b) = dist a b := by
    intro a b
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact hi (a - b)
  have hsurj : ∀ x : i.fieldRange, ∃ b, e b = x := by
    intro x
    obtain ⟨b, hb⟩ := RingHom.mem_fieldRange.1 x.2
    exact ⟨b, Subtype.ext hb⟩
  intro S hne hpair
  let S₀ : Set (P × ℝ) := {b | (e b.1, b.2) ∈ S}
  obtain ⟨⟨x, r⟩, hx⟩ := hne
  obtain ⟨b, rfl⟩ := hsurj x
  obtain ⟨z, hz⟩ := h S₀ ⟨(b, r), hx⟩ (fun a ha c hc => by
    obtain ⟨z, hz1, hz2⟩ := hpair _ ha _ hc
    obtain ⟨z0, rfl⟩ := hsurj z
    refine ⟨z0, ?_, ?_⟩
    · rw [Metric.mem_closedBall] at hz1 ⊢; rwa [hd] at hz1
    · rw [Metric.mem_closedBall] at hz2 ⊢; rwa [hd] at hz2)
  refine ⟨e z, ?_⟩
  simp only [Set.mem_iInter]
  intro a ha
  obtain ⟨b, hb⟩ := hsurj a.1
  have hS : (b, a.2) ∈ S₀ := by
    show (e b, a.2) ∈ S
    rw [hb]; exact ha
  have := Set.mem_iInter₂.1 hz _ hS
  rw [Metric.mem_closedBall] at this ⊢
  rw [← hb, hd]; exact this

end
end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.BaseChange
