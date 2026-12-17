import Desingularization.SemistableReduction.TaylorPolydiscs.ArtinSchreierTowerExtension
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.SubstitutionGroup

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  {Δ : Set (Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)} {ρ : ℝ}

noncomputable def subgroupTuples (hΔ : IsFreeAutGroup Δ ρ) (H : @Subgroup Δ (compGroup hΔ)) : Set (Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :=
  Subtype.val '' (H : Set Δ)

lemma subgroupTuples_subset (hΔ : IsFreeAutGroup Δ ρ) (H : @Subgroup Δ (compGroup hΔ)) : subgroupTuples hΔ H ⊆ Δ := by
  rintro _ ⟨x, -, rfl⟩
  exact x.2

lemma val_mem_subgroupTuples_iff (hΔ : IsFreeAutGroup Δ ρ) (H : @Subgroup Δ (compGroup hΔ)) (x : Δ) :
    x.1 ∈ subgroupTuples hΔ H ↔ x ∈ H := by
  constructor
  · rintro ⟨y, hy, hyx⟩
    rwa [← Subtype.ext hyx]
  · intro h
    exact ⟨x, h, rfl⟩

lemma isFreeAutGroup_subgroupTuples (hΔ : IsFreeAutGroup Δ ρ) (H : @Subgroup Δ (compGroup hΔ)) : IsFreeAutGroup (subgroupTuples hΔ H) ρ := by
  letI := compGroup hΔ
  refine ⟨hΔ.fin.subset (subgroupTuples_subset hΔ H), ⟨1, H.one_mem, rfl⟩,
    fun δ hδ => hΔ.aut δ (subgroupTuples_subset hΔ H hδ), ?_,
    fun δ hδ h0 => hΔ.free δ (subgroupTuples_subset hΔ H hδ) h0⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  exact ⟨x * y, H.mul_mem hx hy, rfl⟩

lemma invariant_subgroupTuples_iff_le_stabilizer (hΔ : IsFreeAutGroup Δ ρ) (H : @Subgroup Δ (compGroup hΔ)) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    (∀ δ ∈ subgroupTuples hΔ H, Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ f = f) ↔ H ≤ stabilizer hΔ f hf := by
  constructor
  · intro h x hx
    exact h x.1 ⟨x, hx, rfl⟩
  · rintro h _ ⟨x, hx, rfl⟩
    exact h hx

lemma invariantsGeneratedBy_subgroupTuples_bot (hΔ : IsFreeAutGroup Δ ρ) :
    InvariantsGeneratedBy (subgroupTuples hΔ (@Bot.bot _ (@Subgroup.instBot Δ (compGroup hΔ)))) (fun m => (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) := by
  letI := compGroup hΔ
  intro f hf
  refine iff_of_true ?_ ⟨f, hf, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [Subgroup.mem_bot.1 hx, val_one]
    exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self f
  · rw [subst_self]
    rfl

end

end Desingularization.SemistableReduction.UniversalPolydiscs.SubstitutionGroup
