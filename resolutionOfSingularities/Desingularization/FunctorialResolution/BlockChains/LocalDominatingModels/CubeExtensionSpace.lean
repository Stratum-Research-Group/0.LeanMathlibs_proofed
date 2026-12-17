import Desingularization.SemistableReduction.LocalDominatingModels.CubeExtensionSpace
import Desingularization.FunctorialResolution.BlockChains.LocalDominatingModels.CubeChartComposition
open scoped BigOperators
namespace Desingularization.SemistableReduction.Cubes.IsCubeOfComp
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes
universe u
variable {k : Type u} [Field k] {A B C : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {i : A.K →ₐ[k] B.K} {h : B.K →ₐ[k] C.K}
  {ι κ ι' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] {e : ι ⊕ κ ≃ ι'} {v : ι → B.K} {v' : ι' → C.K}
  {N' : ι' → ℕ}

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCubeOfComp.exists_dominates_mem_spec_cubeChart (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (hb : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A B i v (fun a => N' (e (Sum.inl a))))
    (hc : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A C (h.comp i) v' N') (hv : ∀ a, h (v a) = v' (e (Sum.inl a)))
    {R'' : Subalgebra k C.K} (hR'' : R'' ∈ C.F.X) :
    ∃ R ∈ A.F.X, ∃ R' ∈ B.F.X, Desingularization.LogRegularModels.Dominates R' (R.map i) ∧ Desingularization.LogRegularModels.Dominates R'' (R'.map h) ∧
      R'' ∈ Desingularization.LogRegularModels.spec (cubeChart h R' B.F.π (fun b => v' (e (Sum.inr b))) (fun b => N' (e (Sum.inr b)))) := by
  have hB := L.base
  rw [hc.X_eq] at hR''
  obtain ⟨R, hR, hd, hs⟩ := mem_cubeExtensionSpace_iff.1 hR''
  obtain ⟨g, hg⟩ := A.pp R hR
  have hloc : BirationalAlgebra.IsLocalSubalgebra R'' := (hB.spec_iff.1 hs).1
  have hN : IsNormal R'' := NormalizedBlowupChartDescription.isNormal_of_mem_spec (NormalizedBlowupChartDescription.isNormal_normalize hB _) hs
  have hDC : cubeChart (h.comp i) R A.F.π v' N' ≤ R'' := NormalizedBlowupChartDescription.le_of_mem_spec hs
  have hDB : cubeChart i R A.F.π v (fun a => N' (e (Sum.inl a))) ≤ R''.comap h :=
    fun x hx => hDC (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCubeOfComp.map_mem_cubeChart_comp L hv R x hx)
  obtain ⟨R', ⟨hR's, hSR'⟩, -⟩ := hB.centre (isLocalSubalgebra_comap h hloc) hDB
  have hDB' := NormalizedBlowupChartDescription.le_of_mem_spec hR's
  have hRm : R.map i ≤ R' := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := Subalgebra.mem_map.1 hy; exact hDB' (adjoin_generators_le_cubeChart (apply_mem_adjoin_generators hx))
  have hd' : Desingularization.LogRegularModels.Dominates R' (R.map i) := by
    refine ⟨hRm, ?_⟩
    rintro y ⟨hy, hnu⟩
    refine ⟨hRm hy, fun hu => ?_⟩
    obtain ⟨x, hx, rfl⟩ := Subalgebra.mem_map.1 hy
    have h1 : (h.comp i) x ∈ Desingularization.LogRegularModels.nonUnits R'' := hd.2 ⟨Subalgebra.mem_map.2 ⟨x, hx, rfl⟩,
      fun hu' => hnu ((isUnitIn_map_iff i).2 ((isUnitIn_map_iff (h.comp i)).1 hu'))⟩
    exact h1.2 ((isUnitIn_comap_iff h).1 ⟨hSR'.1 hu.1, hu.2.1, hSR'.1 hu.2.2⟩)
  have hR'B : R' ∈ B.F.X := by rw [hb.X_eq]; exact ⟨R, hR, hd', hR's⟩
  have hπ := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCubeOfComp.boundaryIdeal_eq_spanIn_map_of_dominates L hb hR hg hR'B hd'
  have hd'' : Desingularization.LogRegularModels.Dominates R'' (R'.map h) := dominates_map_of_dominates_comap h hSR'
  refine ⟨R, hR, R', hR'B, hd', hd'', ?_⟩
  exact hB.mid hs (NormalizedBlowupChartDescription.normalize_mono hB (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCubeOfComp.adjoin_cubeChartGenerators_comp_le hv hg hd' hDB' hπ)) (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCubeOfComp.cubeChart_le_of_comp_le L hg hπ hN hDC (apply_mem_of_dominates_map hd''))

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCubeOfComp.mem_variety_of_mem_cubeExtensionSpace (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (hb : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A B i v (fun a => N' (e (Sum.inl a))))
    (hc : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A C (h.comp i) v' N') (hv : ∀ a, h (v a) = v' (e (Sum.inl a)))
    {R'' : Subalgebra k C.K}
    (h2 : R'' ∈ cubeExtensionSpace h B.F.X B.F.π (fun b => v' (e (Sum.inr b))) (fun b => N' (e (Sum.inr b)))) :
    R'' ∈ C.F.X := by
  have hB := L.base
  obtain ⟨R', hR'B, hd'', hE⟩ := mem_cubeExtensionSpace_iff.1 h2
  have hR'B' := hR'B
  rw [hb.X_eq] at hR'B'
  obtain ⟨R, hR, hd', hR's⟩ := mem_cubeExtensionSpace_iff.1 hR'B'
  obtain ⟨g, hg⟩ := A.pp R hR
  have hπ := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCubeOfComp.boundaryIdeal_eq_spanIn_map_of_dominates L hb hR hg hR'B hd'
  have hDB' := NormalizedBlowupChartDescription.le_of_mem_spec hR's
  have hloc : BirationalAlgebra.IsLocalSubalgebra R'' := (hB.spec_iff.1 hE).1
  have hEle := NormalizedBlowupChartDescription.le_of_mem_spec hE
  have hDCE := NormalizedBlowupChartDescription.normalize_mono hB (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCubeOfComp.adjoin_cubeChartGenerators_comp_le (ι := ι) (κ := κ) (ι' := ι') (e := e) hv hg hd' hDB' hπ)
  have hDC : cubeChart (h.comp i) R A.F.π v' N' ≤ R'' := hDCE.trans hEle
  obtain ⟨R₀, ⟨hR₀s, hdR₀⟩, -⟩ := hB.centre hloc hDC
  have hN₀ : IsNormal R₀ := NormalizedBlowupChartDescription.isNormal_of_mem_spec (NormalizedBlowupChartDescription.isNormal_normalize hB _) hR₀s
  have hDC₀ := NormalizedBlowupChartDescription.le_of_mem_spec hR₀s
  have hMapsIntoBase : ∀ y ∈ R', h y ∈ R₀ := by
    intro y hy
    obtain ⟨a, ha, b, hb', hu, rfl⟩ := ((hB.spec_iff.1 hR's).2).2 y hy
    have hu'' : Desingularization.LogRegularModels.IsUnitIn R'' (h b) := by
      have := (isUnitIn_map_iff h).2 hu
      exact ⟨hd''.1 this.1, this.2.1, hd''.1 this.2.2⟩
    have hu₀ : Desingularization.LogRegularModels.IsUnitIn R₀ (h b) := NormalizedBlowupChartDescription.isUnit_of_dominates hdR₀ (hDC₀ (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCubeOfComp.map_mem_cubeChart_comp L hv R b hb')) hu''
    rw [map_div₀, div_eq_mul_inv]
    exact mul_mem (hDC₀ (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCubeOfComp.map_mem_cubeChart_comp L hv R a ha)) hu₀.2.2
  have hER₀ := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCubeOfComp.cubeChart_le_of_comp_le (ι := ι) (κ := κ) (ι' := ι') (e := e) L hg hπ hN₀ hDC₀ hMapsIntoBase
  have heq : R'' = R₀ := NormalizedBlowupChartDescription.eq_of_mem_spec_of_dominates hB hE hER₀ hdR₀
  rw [hc.X_eq]
  refine ⟨R, hR, ?_, by rw [heq]; exact hR₀s⟩
  rw [← Subalgebra.map_map]
  exact dominates_trans hd'' (dominates_map h hd')

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCubeOfComp.variety_eq_cubeExtensionSpace_of_isCube_comp (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (hb : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A B i v (fun a => N' (e (Sum.inl a))))
    (hc : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A C (h.comp i) v' N') (hv : ∀ a, h (v a) = v' (e (Sum.inl a))) :
    C.F.X = cubeExtensionSpace h B.F.X B.F.π (fun b => v' (e (Sum.inr b))) (fun b => N' (e (Sum.inr b))) := by
  ext R''
  refine ⟨fun hR => ?_, _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCubeOfComp.mem_variety_of_mem_cubeExtensionSpace L hb hc hv⟩
  obtain ⟨_, _, R', hR', -, hd, hs⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCubeOfComp.exists_dominates_mem_spec_cubeChart L hb hc hv hR
  exact ⟨R', hR', hd, hs⟩

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCubeOfComp.boundaryIdeal_eq_pullAlong_of_isCube_comp (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (hb : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A B i v (fun a => N' (e (Sum.inl a))))
    (hc : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A C (h.comp i) v' N') (hv : ∀ a, h (v a) = v' (e (Sum.inl a))) :
    ∀ R'' ∈ C.F.X, C.F.π R'' = pullAlong h B.F.X B.F.π R'' := by
  intro R'' hR''
  obtain ⟨R, hR, R', hR'B, hd', hd'', -⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCubeOfComp.exists_dominates_mem_spec_cubeChart L hb hc hv hR''
  obtain ⟨g, hg⟩ := A.pp R hR
  have hπ := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCubeOfComp.boundaryIdeal_eq_spanIn_map_of_dominates L hb hR hg hR'B hd'
  have hloc := NormalizedBlowupProperties.isLocalSubalgebra_of_mem_variety L.base L.var C.F.var hR''
  have hdd : Desingularization.LogRegularModels.Dominates R'' (R.map (h.comp i)) := by
    rw [← Subalgebra.map_map]; exact dominates_trans hd'' (dominates_map h hd')
  rw [hc.π_eq R'' hR'', pullAlong_eq_spanIn_image L.var A.F.var (h.comp i) hR hloc hdd,
    pullAlong_eq_spanIn_image L.var B.F.var h hR'B hloc hd'', hg, hπ, spanIn_image_spanIn_singleton (apply_mem_of_dominates_map hdd),
    spanIn_image_spanIn_singleton (apply_mem_of_dominates_map hd'')]
  rfl
end Desingularization.SemistableReduction.Cubes.IsCubeOfComp
