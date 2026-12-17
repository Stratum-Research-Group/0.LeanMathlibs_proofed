import Desingularization.SemistableReduction.StableCharts.ChartPushDownHypotheses
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace TowerExtensions
namespace Specialization
namespace RationalRankCharts
attribute [local instance] Classical.propDecidable
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

theorem normValuation_eq_nnnorm (f : Ω) : normValuation Ω f = ‖f‖₊ := rfl

theorem normValuation_le_one_of_mem_localRing {L : IntermediateField k Ω} (C : MonomialChart (normValuation Ω) L) {f : Ω} (hf : f ∈ C.R) : normValuation Ω f ≤ 1 := by
  obtain ⟨B, ⟨-, hle, -⟩, hR⟩ := C.aff
  have hf' : f ∈ localizationSetAtCenter (normValuation Ω) B := by rw [← hR]; exact hf
  obtain ⟨g, hg, h, -, h1, rfl⟩ := hf'
  rw [map_div₀, h1, div_one]
  exact hle g hg

theorem mem_localizationAtCenter_of_mem {B : Subalgebra k Ω} {f : Ω} (hf : f ∈ B) : f ∈ localizationSetAtCenter (normValuation Ω) B :=
  ⟨f, hf, 1, one_mem _, by simp, by simp⟩

theorem existsGenerators : ExistsGenerators (X := X) (Y := Y) := by
  intro Z
  obtain ⟨B, ⟨⟨s, hs⟩, -, hfrac⟩, hR⟩ := Z.R₁.aff
  have hmem : ∀ y ∈ s, ∃ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, Z.Qb f = y := by
    intro y hy
    have hyB : y ∈ B := hs ▸ Algebra.subset_adjoin hy
    have : y ∈ Z.Qb.fieldRange := (hfrac y).2 ⟨y, hyB, 1, one_mem _, by simp⟩
    exact AlgHom.mem_fieldRange.1 this
  choose! g hg using hmem
  refine ⟨s.image g, ?_⟩
  have himg : (fun f => Z.Qb f) '' ((s.image g : Finset _) : Set (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)) = (s : Set Ω) := by
    ext y
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      rw [hg z hz]
      exact hz
    · intro hy
      exact ⟨g y, ⟨y, hy, rfl⟩, hg y hy⟩
  unfold GeneratesAffineModel
  rw [himg, hs]
  exact hR

end RationalRankCharts
end Specialization
end TowerExtensions
end Desingularization.SemistableReduction.FormalFlows
