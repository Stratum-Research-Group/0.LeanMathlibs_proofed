import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.SuccessiveApproximation
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.AdmissibleRetraction

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  {Δ : Set (Fin j → series j P)} {ρ : ℝ}

noncomputable def sectionOf (hΔ : FreeFiniteAction Δ ρ) (H : @Subgroup Δ (group hΔ)) : Set (Fin j → series j P) :=
  Subtype.val '' (H : Set Δ)

lemma subgroupOf_le (hΔ : FreeFiniteAction Δ ρ) (H : @Subgroup Δ (group hΔ)) : sectionOf hΔ H ⊆ Δ := by
  rintro _ ⟨x, -, rfl⟩
  exact x.2

lemma valuation_mem_subgroupOf (hΔ : FreeFiniteAction Δ ρ) (H : @Subgroup Δ (group hΔ)) (x : Δ) :
    x.1 ∈ sectionOf hΔ H ↔ x ∈ H := by
  constructor
  · rintro ⟨y, hy, hyx⟩
    rwa [← Subtype.ext hyx]
  · intro h
    exact ⟨x, h, rfl⟩

lemma isFree_subgroupOf (hΔ : FreeFiniteAction Δ ρ) (H : @Subgroup Δ (group hΔ)) : FreeFiniteAction (sectionOf hΔ H) ρ := by
  letI := group hΔ
  refine ⟨hΔ.fin.subset (subgroupOf_le hΔ H), ⟨1, H.one_mem, rfl⟩,
    fun δ hδ => hΔ.aut δ (subgroupOf_le hΔ H hδ), ?_,
    fun δ hδ h0 => hΔ.free δ (subgroupOf_le hΔ H hδ) h0⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  exact ⟨x * y, H.mul_mem hx hy, rfl⟩

lemma invariant_subgroupOf_iff (hΔ : FreeFiniteAction Δ ρ) (H : @Subgroup Δ (group hΔ)) {f : series j P} (hf : IsBounded f) :
    (∀ δ ∈ sectionOf hΔ H, comparison δ f = f) ↔ H ≤ stabilizer hΔ f hf := by
  constructor
  · intro h x hx
    exact h x.1 ⟨x, hx, rfl⟩
  · rintro h _ ⟨x, hx, rfl⟩
    exact h hx

lemma invariant_bot (hΔ : FreeFiniteAction Δ ρ) :
    IsInvariantUnder (sectionOf hΔ (@Bot.bot _ (@Subgroup.instBot Δ (group hΔ)))) (fun m => (X m : series j P)) := by
  letI := group hΔ
  intro f hf
  refine iff_of_true ?_ ⟨f, hf, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [Subgroup.mem_bot.1 hx, valuation_one]
    exact comp_X_eq_self f
  · rw [subst_self]
    rfl

end

end Desingularization.SemistableReduction.RegularModels.HullDynamics.AdmissibleRetraction
