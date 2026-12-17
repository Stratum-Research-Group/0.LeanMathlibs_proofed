import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.CubeChartComp
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.CubeCancellation
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k : Type u} [Field k] {A B C : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {h : B.K →ₐ[k] C.K}
  {ι κ ι' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] {e : ι ⊕ κ ≃ ι'} {v : ι → B.K} {v' : ι' → C.K}
  {N' : ι' → ℕ}

theorem exists_dominates_mem_spec_cubeChart_of_isCube (L : CommutativeAlgebraHypotheses k) (hb : IsCube A B i v (fun a => N' (e (Sum.inl a))))
    (hc : IsCube A C (h.comp i) v' N') (hv : ∀ a, h (v a) = v' (e (Sum.inl a)))
    {R'' : Subalgebra k C.K} (hR'' : R'' ∈ C.F.X) :
    ∃ R ∈ A.F.X, ∃ R' ∈ B.F.X, Dominates R' (R.map i) ∧ Dominates R'' (R'.map h) ∧
      R'' ∈ spec (cubeChart h R' B.F.π (fun b => v' (e (Sum.inr b))) (fun b => N' (e (Sum.inr b)))) := by
  have hB := L.base
  rw [hc.X_eq] at hR''
  obtain ⟨R, hR, hd, hs⟩ := mem_monomialCube.1 hR''
  obtain ⟨g, hg⟩ := A.pp R hR
  have hloc : BirationalSubalgebras.IsLocalSubalgebra R'' := (hB.spec_iff.1 hs).1
  have hN : IsNormal R'' := NormalizedBlowupProperties.isNormal_of_mem_spec (NormalizedBlowupProperties.isNormal_normalization hB _) hs
  have hDC : cubeChart (h.comp i) R A.F.π v' N' ≤ R'' := NormalizedBlowupProperties.le_of_mem_spec hs
  have hDB : cubeChart i R A.F.π v (fun a => N' (e (Sum.inl a))) ≤ R''.comap h :=
    fun x hx => hDC (map_mem_cubeChart_comp L hv R x hx)
  obtain ⟨R', ⟨hR's, hSR'⟩, -⟩ := hB.centre (isLocalSubalgebra_comap h hloc) hDB
  have hDB' := NormalizedBlowupProperties.le_of_mem_spec hR's
  have hRm : R.map i ≤ R' := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := Subalgebra.mem_map.1 hy; exact hDB' (adjoin_chartGenerators_le_cubeChart (map_mem_adjoin_chartGenerators hx))
  have hd' : Dominates R' (R.map i) := by
    refine ⟨hRm, ?_⟩
    rintro y ⟨hy, hnu⟩
    refine ⟨hRm hy, fun hu => ?_⟩
    obtain ⟨x, hx, rfl⟩ := Subalgebra.mem_map.1 hy
    have h1 : (h.comp i) x ∈ nonUnitsIn R'' := hd.2 ⟨Subalgebra.mem_map.2 ⟨x, hx, rfl⟩,
      fun hu' => hnu ((isUnitIn_map_iff i).2 ((isUnitIn_map_iff (h.comp i)).1 hu'))⟩
    exact h1.2 ((isUnitIn_comap_iff h).1 ⟨hSR'.1 hu.1, hu.2.1, hSR'.1 hu.2.2⟩)
  have hR'B : R' ∈ B.F.X := by rw [hb.X_eq]; exact ⟨R, hR, hd', hR's⟩
  have hπ := idealSheaf_eq_spanIn_map_of_isCube L hb hR hg hR'B hd'
  have hd'' : Dominates R'' (R'.map h) := dominates_map_of_dominates_comap h hSR'
  refine ⟨R, hR, R', hR'B, hd', hd'', ?_⟩
  exact hB.mid hs (NormalizedBlowupProperties.normalization_mono hB (adjoin_chartGenerators_comp_le hv hg hd' hDB' hπ)) (cubeChart_le_of_cubeChart_comp_le L hg hπ hN hDC (map_mem_of_dominates hd''))

theorem mem_space_of_mem_monomialCube (L : CommutativeAlgebraHypotheses k) (hb : IsCube A B i v (fun a => N' (e (Sum.inl a))))
    (hc : IsCube A C (h.comp i) v' N') (hv : ∀ a, h (v a) = v' (e (Sum.inl a)))
    {R'' : Subalgebra k C.K}
    (h2 : R'' ∈ monomialCube h B.F.X B.F.π (fun b => v' (e (Sum.inr b))) (fun b => N' (e (Sum.inr b)))) :
    R'' ∈ C.F.X := by
  have hB := L.base
  obtain ⟨R', hR'B, hd'', hE⟩ := mem_monomialCube.1 h2
  have hR'B' := hR'B
  rw [hb.X_eq] at hR'B'
  obtain ⟨R, hR, hd', hR's⟩ := mem_monomialCube.1 hR'B'
  obtain ⟨g, hg⟩ := A.pp R hR
  have hπ := idealSheaf_eq_spanIn_map_of_isCube L hb hR hg hR'B hd'
  have hDB' := NormalizedBlowupProperties.le_of_mem_spec hR's
  have hloc : BirationalSubalgebras.IsLocalSubalgebra R'' := (hB.spec_iff.1 hE).1
  have hEle := NormalizedBlowupProperties.le_of_mem_spec hE
  have hDCE := NormalizedBlowupProperties.normalization_mono hB (adjoin_chartGenerators_comp_le (ι := ι) (κ := κ) (ι' := ι') (e := e) hv hg hd' hDB' hπ)
  have hDC : cubeChart (h.comp i) R A.F.π v' N' ≤ R'' := hDCE.trans hEle
  obtain ⟨R₀, ⟨hR₀s, hdR₀⟩, -⟩ := hB.centre hloc hDC
  have hN₀ : IsNormal R₀ := NormalizedBlowupProperties.isNormal_of_mem_spec (NormalizedBlowupProperties.isNormal_normalization hB _) hR₀s
  have hDC₀ := NormalizedBlowupProperties.le_of_mem_spec hR₀s
  have hChartMapMem : ∀ y ∈ R', h y ∈ R₀ := by
    intro y hy
    obtain ⟨a, ha, b, hb', hu, rfl⟩ := ((hB.spec_iff.1 hR's).2).2 y hy
    have hu'' : IsUnitIn R'' (h b) := by
      have := (isUnitIn_map_iff h).2 hu
      exact ⟨hd''.1 this.1, this.2.1, hd''.1 this.2.2⟩
    have hu₀ : IsUnitIn R₀ (h b) := NormalizedBlowupProperties.isUnitIn_of_dominates hdR₀ (hDC₀ (map_mem_cubeChart_comp L hv R b hb')) hu''
    rw [map_div₀, div_eq_mul_inv]
    exact mul_mem (hDC₀ (map_mem_cubeChart_comp L hv R a ha)) hu₀.2.2
  have hER₀ := cubeChart_le_of_cubeChart_comp_le (ι := ι) (κ := κ) (ι' := ι') (e := e) L hg hπ hN₀ hDC₀ hChartMapMem
  have heq : R'' = R₀ := NormalizedBlowupProperties.eq_of_mem_spec_of_dominates hB hE hER₀ hdR₀
  rw [hc.X_eq]
  refine ⟨R, hR, ?_, by rw [heq]; exact hR₀s⟩
  rw [← Subalgebra.map_map]
  exact dominates_trans hd'' (dominates_map h hd')

theorem space_eq_monomialCube (L : CommutativeAlgebraHypotheses k) (hb : IsCube A B i v (fun a => N' (e (Sum.inl a))))
    (hc : IsCube A C (h.comp i) v' N') (hv : ∀ a, h (v a) = v' (e (Sum.inl a))) :
    C.F.X = monomialCube h B.F.X B.F.π (fun b => v' (e (Sum.inr b))) (fun b => N' (e (Sum.inr b))) := by
  ext R''
  refine ⟨fun hR => ?_, mem_space_of_mem_monomialCube L hb hc hv⟩
  obtain ⟨_, _, R', hR', -, hd, hs⟩ := exists_dominates_mem_spec_cubeChart_of_isCube L hb hc hv hR
  exact ⟨R', hR', hd, hs⟩

theorem boundaryIdeal_eq_pullbackIdeal (L : CommutativeAlgebraHypotheses k) (hb : IsCube A B i v (fun a => N' (e (Sum.inl a))))
    (hc : IsCube A C (h.comp i) v' N') (hv : ∀ a, h (v a) = v' (e (Sum.inl a))) :
    ∀ R'' ∈ C.F.X, C.F.π R'' = pullbackIdeal h B.F.X B.F.π R'' := by
  intro R'' hR''
  obtain ⟨R, hR, R', hR'B, hd', hd'', -⟩ := exists_dominates_mem_spec_cubeChart_of_isCube L hb hc hv hR''
  obtain ⟨g, hg⟩ := A.pp R hR
  have hπ := idealSheaf_eq_spanIn_map_of_isCube L hb hR hg hR'B hd'
  have hloc := NormalizedBlowupUniversalProperties.isLocalSubalgebra_of_mem L.base L.var C.F.var hR''
  have hdd : Dominates R'' (R.map (h.comp i)) := by
    rw [← Subalgebra.map_map]; exact dominates_trans hd'' (dominates_map h hd')
  rw [hc.π_eq R'' hR'', pullbackIdeal_eq_spanIn_image L.var A.F.var (h.comp i) hR hloc hdd,
    pullbackIdeal_eq_spanIn_image L.var B.F.var h hR'B hloc hd'', hg, hπ, spanIn_image_spanIn_singleton (map_mem_of_dominates hdd),
    spanIn_image_spanIn_singleton (map_mem_of_dominates hd'')]
  rfl
end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.CubeCancellation
