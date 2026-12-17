import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.RationalCones.LevelBlowupSemistable
import Desingularization.SemistableReduction.LogChartAlgebra.DvrPointsAndTubeTopology
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.LogChartProperties
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

def SemistableUnitOrPrimeAtDvr : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (Ks : Type u) [Field Ks] [Algebra kk Ks]
    (ϖ : Ks) (S : Subalgebra kk Ks), Desingularization.SemistableReduction.BirationalAlgebra.IsPoint S → Desingularization.SemistableReduction.LevelSubrings.IsSemistableAt ϖ S → ∀ ξ ∈ Desingularization.LogRegularModels.spec S, IsDiscreteValuationRing ξ →
      Desingularization.LogRegularModels.IsUnitIn ξ ϖ ∨ ∃ h : ϖ ∈ ξ, Prime (⟨ϖ, h⟩ : ξ)

theorem semistableUniformizerRadical_of_krullProperty (hK : ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p], Desingularization.SemistableReduction.BirationalAlgebra.KrullProperty kk)
    (hD : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.SemistableUnitOrPrimeAtDvr.{u}) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.SemistableUniformizerRadical.{u} := by
  intro p _ kk _ _ _ Ks _ _ ϖ S hS hSS y m hy hym hm
  have hϖ : ϖ ≠ 0 := by
    obtain ⟨C, -, hu⟩ := hSS
    intro h0; apply hu.2.1; simp [h0]
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hym
  have ha' : (a : Ks) * ϖ = y ^ m := ha
  have hq : y * ϖ⁻¹ ∈ S := by
    refine ((hK p kk).mem hS).2 ?_
    intro ξ hξ hdvr
    have hyξ : y ∈ ξ := ((hK p kk).mem hS).1 hy ξ hξ hdvr
    have haξ : (a : Ks) ∈ ξ := ((hK p kk).mem hS).1 a.2 ξ hξ hdvr
    rcases hD p kk Ks ϖ S hS hSS ξ hξ hdvr with hu | ⟨h, hP⟩
    · exact ξ.mul_mem hyξ hu.2.2
    · have hdiv : (⟨ϖ, h⟩ : ξ) ∣ (⟨y, hyξ⟩ : ξ) ^ m := by
        refine ⟨⟨a, haξ⟩, ?_⟩
        apply Subtype.ext
        show y ^ m = ϖ * a
        rw [← ha', mul_comm]
      obtain ⟨c, hc⟩ := hP.dvd_of_dvd_pow hdiv
      have hc' : y = ϖ * c := congrArg Subtype.val hc
      have : y * ϖ⁻¹ = c := by rw [hc', mul_comm ϖ, mul_assoc, mul_inv_cancel₀ hϖ, mul_one]
      rw [this]; exact c.2
  have : y = (⟨y * ϖ⁻¹, hq⟩ : S) • ϖ := by
    show y = y * ϖ⁻¹ * ϖ
    rw [mul_assoc, inv_mul_cancel₀ hϖ, mul_one]
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)

theorem semistableUniformizerRadical_of_semistableUnitOrPrimeAtDvr (hD : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.SemistableUnitOrPrimeAtDvr.{u}) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.SemistableUniformizerRadical.{u} :=
  Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.semistableUniformizerRadical_of_krullProperty (fun p _ kk _ _ _ => Desingularization.SemistableReduction.LevelSubrings.LogChartHypotheses.krullProperty kk p) hD

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
