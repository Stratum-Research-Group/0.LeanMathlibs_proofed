import Desingularization.SemistableReduction.LevelModels.SpreadingOut.LevelPresentations
universe u
namespace Desingularization.SemistableReduction.LevelSubrings

def RangeEmbeddingIsFiniteSubfieldCorrespondence : Prop :=
  ∀ (kk : Type u) [Field kk] (g : ValuedGround kk) (K : Type u) [Field K] [Algebra g.Eb K],
    (∀ L : FunctionFieldForm g K, Desingularization.SemistableReduction.TerminalPresentations.IsFieldOfDefinition g.vE L.incl.fieldRange) ∧
    (∀ K₀ : Subfield K, Desingularization.SemistableReduction.TerminalPresentations.IsFieldOfDefinition g.vE K₀ → ∃ L : FunctionFieldForm g K, L.incl.fieldRange = K₀)

theorem hasCoeffsInFieldOfDefinition_iff_exists_seriesIsOfLevel (h : RangeEmbeddingIsFiniteSubfieldCorrespondence.{u}) {kk : Type u} [Field kk] (g : ValuedGround kk) {K : Type u} [Field K] [Algebra g.Eb K]
    {σ : Type} (F : MvPowerSeries σ K) : Desingularization.SemistableReduction.TerminalPresentations.HasCoeffsInFieldOfDefinition g.vE F ↔ ∃ L : FunctionFieldForm g K, SeriesIsOfLevel L F := by
  constructor
  · rintro ⟨K₀, h₀, hF⟩
    obtain ⟨L, rfl⟩ := (h kk g K).2 K₀ h₀
    exact ⟨L, fun d => RingHom.mem_fieldRange.1 (hF d)⟩
  · rintro ⟨L, hF⟩
    exact ⟨_, (h kk g K).1 L, fun d => RingHom.mem_fieldRange.2 (hF d)⟩

theorem mapsFieldOfDefinitionToPowerSeries_iff_exists_moveIsOfLevel (h : RangeEmbeddingIsFiniteSubfieldCorrespondence.{u}) {kk : Type u} [Field kk] (g : ValuedGround kk) {K : Type u} [Field K] [Algebra g.Eb K]
    {σ : Type} (τ : K → MvPowerSeries σ K) : Desingularization.SemistableReduction.TerminalPresentations.MapsFieldOfDefinitionToPowerSeries g.vE τ ↔ ∃ L : FunctionFieldForm g K, MoveIsOfLevel L τ := by
  constructor
  · rintro ⟨K₀, h₀, hF⟩
    obtain ⟨L, rfl⟩ := (h kk g K).2 K₀ h₀
    exact ⟨L, fun y d => RingHom.mem_fieldRange.1 (hF _ (RingHom.mem_fieldRange.2 ⟨y, rfl⟩) d)⟩
  · rintro ⟨L, hF⟩
    refine ⟨_, (h kk g K).1 L, fun f hf d => ?_⟩
    obtain ⟨y, rfl⟩ := RingHom.mem_fieldRange.1 hf
    exact RingHom.mem_fieldRange.2 (hF y d)

end Desingularization.SemistableReduction.LevelSubrings
