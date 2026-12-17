import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.CubeChartComposition
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.IsCubeOfComp
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {A B C : LocalizedFrame vk} {i : A.K →ₐ[k] B.K} {h : B.K →ₐ[k] C.K}
  {ι κ ι' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] {e : ι ⊕ κ ≃ ι'} {v : ι → B.K} {v' : ι' → C.K}
  {N' : ι' → ℕ}

theorem exists_mem_spec_cubeChart_of_mem_variety (L : AlgebraicLemmas vk) (hb : IsCube A B i v (fun a => N' (e (Sum.inl a))))
    (hc : IsCube A C (h.comp i) v' N') (hv : ∀ a, h (v a) = v' (e (Sum.inl a)))
    {R'' : Subalgebra vk.integer C.K} (hR'' : R'' ∈ C.F.X) :
    ∃ R ∈ A.F.X, ∃ R' ∈ B.F.X, Dominates R' (R.map (i.restrictScalars vk.integer)) ∧ Dominates R'' (R'.map h) ∧
      R'' ∈ spec (cubeChart h R' B.F.π (fun b => v' (e (Sum.inr b))) (fun b => N' (e (Sum.inr b)))) := by
  have hB := L.base
  rw [hc.X_eq] at hR''
  obtain ⟨R, hR, hd, hs⟩ := mem_cubeModelSpace_iff.1 hR''
  obtain ⟨g, hg⟩ := A.pp R hR
  have hloc : CommutativeAlgebra.IsLocalSubalgebra R'' := (hB.spec_iff.1 hs).1
  have hN : IsNormal R'' := NormalizedBlowupProperties.isNormal_of_mem_spec (NormalizedBlowupProperties.isNormal_normalization hB _) hs
  have hDC : cubeChart (h.comp i) R A.F.π v' N' ≤ R'' := NormalizedBlowupProperties.le_of_mem_spec hs
  have hDB : cubeChart i R A.F.π v (fun a => N' (e (Sum.inl a))) ≤ R''.comap (h.restrictScalars vk.integer) :=
    fun x hx => hDC (map_mem_cubeChart_comp L hv R x hx)
  obtain ⟨R', ⟨hR's, hSR'⟩, -⟩ := hB.centre (isLocalSubalgebra_comap h hloc) hDB
  have hDB' := NormalizedBlowupProperties.le_of_mem_spec hR's
  have hRm : R.map (i.restrictScalars vk.integer) ≤ R' := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := Subalgebra.mem_map.1 hy; exact hDB' (adjoin_cubeGenerators_le_cubeCoordinateRing (apply_mem_adjoin_cubeGenerators hx))
  have hd' : Dominates R' (R.map (i.restrictScalars vk.integer)) := by
    refine ⟨hRm, ?_⟩
    rintro y ⟨hy, hnu⟩
    refine ⟨hRm hy, fun hu => ?_⟩
    obtain ⟨x, hx, rfl⟩ := Subalgebra.mem_map.1 hy
    have h1 : (h.comp i) x ∈ nonunitsIn R'' := hd.2 ⟨Subalgebra.mem_map.2 ⟨x, hx, rfl⟩,
      fun hu' => hnu ((isUnitIn_map_iff i).2 ((isUnitIn_map_iff (h.comp i)).1 hu'))⟩
    exact h1.2 ((isUnitIn_comap_iff h).1 ⟨hSR'.1 hu.1, hu.2.1, hSR'.1 hu.2.2⟩)
  have hR'B : R' ∈ B.F.X := by rw [hb.X_eq]; exact ⟨R, hR, hd', hR's⟩
  have hπ := boundaryIdeal_eq_span_of_dominates L hb hR hg hR'B hd'
  have hd'' : Dominates R'' (R'.map h) := dominates_map_of_dominates_comap h hSR'
  refine ⟨R, hR, R', hR'B, hd', hd'', ?_⟩
  exact hB.mid hs (NormalizedBlowupProperties.normalization_mono hB (adjoin_cubeChartGenerators_comp_le hv hg hd' hDB' hπ)) (cubeChart_le_of_cubeChart_comp_le L hg hπ hN hDC (apply_mem_of_dominates_map hd''))

theorem mem_variety_of_mem_cubeModelSpace (L : AlgebraicLemmas vk) (hb : IsCube A B i v (fun a => N' (e (Sum.inl a))))
    (hc : IsCube A C (h.comp i) v' N') (hv : ∀ a, h (v a) = v' (e (Sum.inl a)))
    {R'' : Subalgebra vk.integer C.K}
    (h2 : R'' ∈ cubeModelSpace h B.F.X B.F.π (fun b => v' (e (Sum.inr b))) (fun b => N' (e (Sum.inr b)))) :
    R'' ∈ C.F.X := by
  have hB := L.base
  obtain ⟨R', hR'B, hd'', hE⟩ := mem_cubeModelSpace_iff.1 h2
  have hR'B' := hR'B
  rw [hb.X_eq] at hR'B'
  obtain ⟨R, hR, hd', hR's⟩ := mem_cubeModelSpace_iff.1 hR'B'
  obtain ⟨g, hg⟩ := A.pp R hR
  have hπ := boundaryIdeal_eq_span_of_dominates L hb hR hg hR'B hd'
  have hDB' := NormalizedBlowupProperties.le_of_mem_spec hR's
  have hloc : CommutativeAlgebra.IsLocalSubalgebra R'' := (hB.spec_iff.1 hE).1
  have hEle := NormalizedBlowupProperties.le_of_mem_spec hE
  have hDCE := NormalizedBlowupProperties.normalization_mono hB (adjoin_cubeChartGenerators_comp_le (ι := ι) (κ := κ) (ι' := ι') (e := e) hv hg hd' hDB' hπ)
  have hDC : cubeChart (h.comp i) R A.F.π v' N' ≤ R'' := hDCE.trans hEle
  obtain ⟨R₀, ⟨hR₀s, hdR₀⟩, -⟩ := hB.centre hloc hDC
  have hN₀ : IsNormal R₀ := NormalizedBlowupProperties.isNormal_of_mem_spec (NormalizedBlowupProperties.isNormal_normalization hB _) hR₀s
  have hDC₀ := NormalizedBlowupProperties.le_of_mem_spec hR₀s
  have hMapsIntoBase : ∀ y ∈ R', h y ∈ R₀ := by
    intro y hy
    obtain ⟨a, ha, b, hb', hu, rfl⟩ := ((hB.spec_iff.1 hR's).2).2 y hy
    have hu'' : IsUnitIn R'' (h b) := by
      have := (isUnitIn_map_iff h).2 hu
      exact ⟨hd''.1 this.1, this.2.1, hd''.1 this.2.2⟩
    have hu₀ : IsUnitIn R₀ (h b) := NormalizedBlowupProperties.isUnitIn_of_dominates hdR₀ (hDC₀ (map_mem_cubeChart_comp L hv R b hb')) hu''
    rw [map_div₀, div_eq_mul_inv]
    exact mul_mem (hDC₀ (map_mem_cubeChart_comp L hv R a ha)) hu₀.2.2
  have hER₀ := cubeChart_le_of_cubeChart_comp_le (ι := ι) (κ := κ) (ι' := ι') (e := e) L hg hπ hN₀ hDC₀ hMapsIntoBase
  have heq : R'' = R₀ := NormalizedBlowupProperties.eq_of_mem_spec_of_dominates hB hE hER₀ hdR₀
  rw [hc.X_eq]
  refine ⟨R, hR, ?_, by rw [heq]; exact hR₀s⟩
  rw [show (h.comp i).restrictScalars vk.integer = (h.restrictScalars vk.integer).comp (i.restrictScalars vk.integer) from
    AlgHom.ext fun _ => rfl, ← Subalgebra.map_map]
  exact dominates_trans hd'' (dominates_map h hd')

theorem variety_eq_cubeModelSpace (L : AlgebraicLemmas vk) (hb : IsCube A B i v (fun a => N' (e (Sum.inl a))))
    (hc : IsCube A C (h.comp i) v' N') (hv : ∀ a, h (v a) = v' (e (Sum.inl a))) :
    C.F.X = cubeModelSpace h B.F.X B.F.π (fun b => v' (e (Sum.inr b))) (fun b => N' (e (Sum.inr b))) := by
  ext R''
  refine ⟨fun hR => ?_, mem_variety_of_mem_cubeModelSpace L hb hc hv⟩
  obtain ⟨_, _, R', hR', -, hd, hs⟩ := exists_mem_spec_cubeChart_of_mem_variety L hb hc hv hR
  exact ⟨R', hR', hd, hs⟩

theorem boundaryIdeal_eq_pullbackIdeal (L : AlgebraicLemmas vk) (hb : IsCube A B i v (fun a => N' (e (Sum.inl a))))
    (hc : IsCube A C (h.comp i) v' N') (hv : ∀ a, h (v a) = v' (e (Sum.inl a))) :
    ∀ R'' ∈ C.F.X, C.F.π R'' = pullbackIdeal h B.F.X B.F.π R'' := by
  intro R'' hR''
  obtain ⟨R, hR, R', hR'B, hd', hd'', -⟩ := exists_mem_spec_cubeChart_of_mem_variety L hb hc hv hR''
  obtain ⟨g, hg⟩ := A.pp R hR
  have hπ := boundaryIdeal_eq_span_of_dominates L hb hR hg hR'B hd'
  have hloc := NormalizedBlowupUniversalProperty.isLocalSubalgebra_of_isSeparatedVariety L.base L.var C.F.var hR''
  have hdd : Dominates R'' (R.map (h.comp i)) := by
    rw [show (h.comp i).restrictScalars vk.integer = (h.restrictScalars vk.integer).comp (i.restrictScalars vk.integer) from
      AlgHom.ext fun _ => rfl, ← Subalgebra.map_map]
    exact dominates_trans hd'' (dominates_map h hd')
  rw [hc.π_eq R'' hR'', pullbackIdeal_eq_span_image_of_dominates L.var A.F.var (h.comp i) hR hloc hdd,
    pullbackIdeal_eq_span_image_of_dominates L.var B.F.var h hR'B hloc hd'', hg, hπ, span_image_span_singleton (apply_mem_of_dominates_map hdd),
    span_image_span_singleton (apply_mem_of_dominates_map hd'')]
  rfl
end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.IsCubeOfComp
