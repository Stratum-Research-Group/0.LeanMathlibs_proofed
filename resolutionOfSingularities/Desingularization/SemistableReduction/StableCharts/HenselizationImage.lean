import Desingularization.SemistableReduction.StableCharts.SeparablePointValues
import Desingularization.SemistableReduction.StableCharts.HenselizationMap
import Desingularization.SemistableReduction.AbhyankarInequality.ValuationExtensionProperties
open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.ProductChartPushforward
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.EquivariantActions.ShiftAction Desingularization.SemistableReduction.EquivariantActions.GaussTupleAppend

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]

theorem henselization_mono {F F' : IntermediateField k Ω} (h : F ≤ F') : Desingularization.henselization (normValuation Ω) F ⊆ Desingularization.henselization (normValuation Ω) F' := by
  rintro x ⟨hs, hl⟩
  refine ⟨?_, fun ε hε => ?_⟩
  · letI : Algebra F F' := (IntermediateField.inclusion h).toRingHom.toAlgebra
    haveI : IsScalarTower F F' Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
    exact hs.tower_top F'
  · obtain ⟨c, hc, h'⟩ := hl ε hε
    exact ⟨c, h hc, h'⟩

theorem image_henselization_eq_of_isometry (hHenselImmediateIdempotent : ImmediateExtensions.HenselizationIsImmediateIdempotent k Ω (normValuation Ω)) (L' : IntermediateField k Ω) (g : Ω ≃ₐ[k] Ω)
    (hg : ∀ z, ‖g z‖ = ‖z‖) (h1 : ∀ y ∈ L', g y ∈ Desingularization.henselization (normValuation Ω) L') (h2 : ∀ y ∈ L', g.symm y ∈ Desingularization.henselization (normValuation Ω) L') :
    g '' Desingularization.henselization (normValuation Ω) L' = Desingularization.henselization (normValuation Ω) L' := by
  have hgs : ∀ z, ‖g.symm z‖ = ‖z‖ := fun z => by rw [← hg (g.symm z), AlgEquiv.apply_symm_apply]
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact DominatingCharts.map_mem_henselization_of_map_mem hHenselImmediateIdempotent g hg L' L' h1 hx
  · intro x hx
    exact ⟨g.symm x, DominatingCharts.map_mem_henselization_of_map_mem hHenselImmediateIdempotent g.symm hgs L' L' h2 hx, by simp⟩

end

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA}

theorem point_mem_henselization_fieldRange (hLH : PointsExtendToHenselization k Ω) (hP1 : ExistsProductChart k Ω) (Y : PushedEmbedding X) (hY : PushedEmbeddingSpec Y)
    (hg1 : IsGaussTuple (normValuation Ω) Y.Q.fieldRange.val (Fin.append a Y.c) 1) (hga : IsGaussTuple (normValuation Ω) K.val a 1)
    (S : Subalgebra k Ω) (hS : (S : Set Ω) = localHenselization (normValuation Ω) (productChartRing X.C₂ a)) (hSinv : ∀ f ∈ S, normValuation Ω f = 1 → f⁻¹ ∈ S)
    (π : S →ₐ[k] Ω) (hπ : IsPointOfHenselization Y S π) (Qa : adjoinTuple K a →ₐ[k] Ω)
    (hQK : ∀ f : K, Qa (IntermediateField.inclusion le_sup_left f) = restrictQ Y f) (hQa_a : ∀ i, Qa ⟨a i, mem_adjoinTuple i⟩ = a i)
    (hQa : ∀ q : MvPolynomial (Fin N) K, Qa (evalTupleInto le_sup_left mem_adjoinTuple q) = eval₂ (restrictQ Y : K →+* Ω) a q)
    (z : S) : π z ∈ Desingularization.henselization (normValuation Ω) Qa.fieldRange := by
  have hRS : ∀ w ∈ productChartRing X.C₂ a, w ∈ S := fun w hw => by
    rw [← SetLike.mem_coe, hS]; exact LocalHenselizationToricRefinement.mem_localHenselization_of_mem hw
  have hB : ∀ (f : S), (f : Ω) ∈ productChartRing X.C₂ a → π f ∈ Qa.fieldRange := fun f hf => by
    have := eq_on_productChartRing_of_isPointOfHenselization Y hY hg1 hga Qa hQK hQa_a hQa S hRS π hπ f hf
    exact ⟨_, this.symm⟩
  refine ⟨isSeparable_point_apply S _ hS hSinv π Qa.fieldRange hB z, fun ε hε => ?_⟩
  obtain ⟨C', hC'R, -⟩ := hP1 K X.C₂ N a hga
  have hS' : (S : Set Ω) = localHenselization (normValuation Ω) C'.R := by rw [hS, hC'R]
  have hle : C'.R ≤ S := fun w hw => hRS w (by rw [← hC'R]; exact hw)
  let E := Qa.fieldRange.toSubfield.topologicalClosure
  have hE := isCentredPoint_apply_mem_of_isClosed hLH C' S hle hS' π ⟨hπ.1.1, fun i => Fin.elim0 i⟩ E
    (Subfield.isClosed_topologicalClosure _) (fun f => Subfield.le_topologicalClosure _
      (hB _ (by rw [← hC'R]; exact f.2))) z
  obtain ⟨c, hc, hd⟩ := Metric.mem_closure_iff.1 hE ε (by exact_mod_cast hε)
  refine ⟨c, hc, ?_⟩
  rw [dist_eq_norm] at hd
  show ‖π z - c‖₊ < ε
  exact_mod_cast hd

end
end Desingularization.SemistableReduction.FormalFlows.ProductChartPushforward
