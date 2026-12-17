import Desingularization.SemistableReduction.InitialFrames.CoefficientMapAlgHom
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.CoefficientBaseChange
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable {P Q : Type u} [NormedField P] [NormedField Q] {σ τ : Type}

theorem map_smul_eq_smul_map (i : P →+* Q) (a : P) (x : MvPowerSeries τ P) :
    MvPowerSeries.map i (a • x) = i a • MvPowerSeries.map i x := by
  ext I
  simp [MvPowerSeries.coeff_map]

theorem map_mem_span_map {ι' : Type*} (i : P →+* Q) (f : ι' → MvPowerSeries τ P) (x : MvPowerSeries τ P)
    (hx : x ∈ Submodule.span P (Set.range f)) :
    MvPowerSeries.map i x ∈ Submodule.span Q (Set.range fun a => MvPowerSeries.map i (f a)) := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, rfl⟩ := hy
    exact Submodule.subset_span ⟨a, rfl⟩
  | zero => simp
  | add y z _ _ hy hz =>
    rw [map_add]
    exact add_mem hy hz
  | smul a y _ hy =>
    rw [map_smul_eq_smul_map]
    exact Submodule.smul_mem _ _ hy

theorem sphericallyComplete_fieldRange_of_isometry (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖) (h : Desingularization.AbsorbingWords.SphericallyComplete P) :
    Desingularization.AbsorbingWords.SphericallyComplete i.fieldRange := by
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
    · rw [Metric.mem_closedBall] at hz1 ⊢
      rwa [hd] at hz1
    · rw [Metric.mem_closedBall] at hz2 ⊢
      rwa [hd] at hz2)
  refine ⟨e z, ?_⟩
  simp only [Set.mem_iInter]
  intro a ha
  obtain ⟨b, hb⟩ := hsurj a.1
  have hS : (b, a.2) ∈ S₀ := by
    show (e b, a.2) ∈ S
    rw [hb]
    exact ha
  have hm := Set.mem_iInter₂.1 hz _ hS
  rw [Metric.mem_closedBall] at hm ⊢
  rw [← hb, hd]
  exact hm

end
end Desingularization.SemistableReduction.AffinoidFrames.CoefficientBaseChange
