import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.LevelGoodLocusExistence
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.LogChartCover
open scoped NNReal
namespace Desingularization.SemistableReduction.LevelIdeals
universe u
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups Desingularization.SemistableReduction.TerminalPresentations.CubeTowers

variable {kk : Type u} [Field kk]

theorem isSeparatedVariety_frameGoodLocus (g : RankOneBase kk) [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField g.Eb] (oV : VarietyProperties g.vE) (oI : IdealSheafProperties g.vE) (hLI : GoodAndSemistableLociOpen g.vE) (A : LocalizedFrame g.vE) : IsSeparatedVariety (frameGoodLocus A) := by
  obtain ⟨φ, hφ, hg⟩ := (hLI A).1
  have hset : frameGoodLocus A = {R ∈ A.variety | (1 : A.K) ∈ φ R} := by
    ext R
    exact ⟨fun h => ⟨h.1, (hg R h.1).2 h.2⟩, fun h => ⟨h.1, (hg R h.1).1 h.2⟩⟩
  have hXX : IsOpenSubspace A.variety A.variety := ⟨subset_rfl, fun R hR => oV.pt A.F.var hR⟩
  have hop := (oI.unit_open hXX hφ.1.1).1
  rw [← hset] at hop
  refine oV.openVar A.K _ A.variety A.F.var hop ⟨⊤, oV.top A.F.var, A.F.reg ⊤ (oV.top A.F.var) ?_⟩
  rw [A.F.const ⊤ (oV.top A.F.var)]
  have hne : algebraMap g.Eb A.K A.F.ϖ ≠ 0 := fun h0 => frame_boundaryConstant_ne_zero A ((map_eq_zero _).1 h0)
  have hs := Submodule.smul_mem (Submodule.span (⊤ : Subalgebra g.vE.integer A.K) {algebraMap g.Eb A.K A.F.ϖ})
    (⟨(algebraMap g.Eb A.K A.F.ϖ)⁻¹, Algebra.mem_top⟩ : (⊤ : Subalgebra g.vE.integer A.K)) (Submodule.subset_span rfl)
  rw [Subalgebra.smul_def, smul_eq_mul, inv_mul_cancel₀ hne] at hs
  exact hs

theorem levelFormLogChartedOfGoodLocus_of_goodCharts (g : RankOneBase kk) [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField g.Eb] (oV : VarietyProperties g.vE) (oI : IdealSheafProperties g.vE) (hLI : GoodAndSemistableLociOpen g.vE)
    (hne : ∀ A : LocalizedFrame g.vE, Nonempty (FunctionFieldForm g A.K)) (h : LevelFormLogChartedOfGoodCharts g) : LevelFormLogChartedOfGoodLocus g := by
  intro A
  obtain ⟨⟨s, hsf, -, hch, hcov⟩, -⟩ := isSeparatedVariety_frameGoodLocus g oV oI hLI A
  refine h A.K A.F.π (frameGoodLocus A) ⟨s, hsf, fun A₀ hA₀ => ⟨hch A₀ hA₀, ?_⟩, hcov⟩ (fun R hR => hR.2) (hne A)
  have hsub : spec A₀ ⊆ A.variety := by
    intro R hR
    have : R ∈ frameGoodLocus A := by
      rw [hcov]; exact Set.mem_biUnion hA₀ hR
    exact this.1
  obtain ⟨S, hSf, hSA, -, hS⟩ := A.F.idl A₀ (hch A₀ hA₀) hsub
  exact ⟨S, hSf, hSA, hS⟩

end Desingularization.SemistableReduction.LevelIdeals
