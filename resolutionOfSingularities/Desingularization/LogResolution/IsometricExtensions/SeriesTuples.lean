import Desingularization.LogResolution.IsometricExtensions.ArtinSchreierTowerExtension
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

universe u
namespace Desingularization.LogResolution.FiberSystems.AdmissibleSeriesGroup

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  {Δ : Set (Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)} {ρ : ℝ}

noncomputable def seriesTuples (hΔ : IsFreeAutGroup Δ ρ) (H : @Subgroup Δ (group hΔ)) : Set (Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :=
  Subtype.val '' (H : Set Δ)

lemma seriesTuples_subset (hΔ : IsFreeAutGroup Δ ρ) (H : @Subgroup Δ (group hΔ)) : seriesTuples hΔ H ⊆ Δ := by
  rintro _ ⟨x, -, rfl⟩
  exact x.2

lemma val_mem_seriesTuples_iff (hΔ : IsFreeAutGroup Δ ρ) (H : @Subgroup Δ (group hΔ)) (x : Δ) :
    x.1 ∈ seriesTuples hΔ H ↔ x ∈ H := by
  constructor
  · rintro ⟨y, hy, hyx⟩
    rwa [← Subtype.ext hyx]
  · intro h
    exact ⟨x, h, rfl⟩

lemma isFreeAutGroup_seriesTuples (hΔ : IsFreeAutGroup Δ ρ) (H : @Subgroup Δ (group hΔ)) : IsFreeAutGroup (seriesTuples hΔ H) ρ := by
  letI := group hΔ
  refine ⟨hΔ.fin.subset (seriesTuples_subset hΔ H), ⟨1, H.one_mem, rfl⟩,
    fun δ hδ => hΔ.aut δ (seriesTuples_subset hΔ H hδ), ?_,
    fun δ hδ h0 => hΔ.free δ (seriesTuples_subset hΔ H hδ) h0⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  exact ⟨x * y, H.mul_mem hx hy, rfl⟩

lemma forall_mem_seriesTuples_comp_eq_iff_le_stabilizer (hΔ : IsFreeAutGroup Δ ρ) (H : @Subgroup Δ (group hΔ)) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    (∀ δ ∈ seriesTuples hΔ H, Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ f = f) ↔ H ≤ stabilizer hΔ f hf := by
  constructor
  · intro h x hx
    exact h x.1 ⟨x, hx, rfl⟩
  · rintro h _ ⟨x, hx, rfl⟩
    exact h hx

lemma invariantsAreSeriesIn_seriesTuples_bot (hΔ : IsFreeAutGroup Δ ρ) :
    InvariantsAreSeriesIn (seriesTuples hΔ (@Bot.bot _ (@Subgroup.instBot Δ (group hΔ)))) (fun m => (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) := by
  letI := group hΔ
  intro f hf
  refine iff_of_true ?_ ⟨f, hf, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [Subgroup.mem_bot.1 hx, coe_one]
    exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self f
  · rw [subst_self]
    rfl

end

end Desingularization.LogResolution.FiberSystems.AdmissibleSeriesGroup
