import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CoeffsInAdjoin
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.ChartChains.PrincipalGeneratorUnitMultiple
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ScalingMoves
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem logBlowupPreservedByScalingMove (hBa : BirationalSubalgebras.SubalgebraSpecProperties k) (hN : BirationalSubalgebras.NormalizedBlowupProperties k) (hI : BirationalSubalgebras.IdealSheafProperties k) (hK : BallFamilies.PreservationProperties k) (hA : BallFamilies.PowerSeriesMapProperties k)
    (hCF : BallAppending.CubeProperties k) (hKN : KeepsNormalizationOfKeeps k) (hCC : CentersOnCubesAndBlowups k) : GoodIdealOnSquareExists.LogBlowupPreservedByScalingMove k := by
  intro A B i ι _ v N hc I W w ζ z y₀ x σ _ τ hIst hWst hw hζ hres hz hy hx hLogBlowupPoint hτ hKz hMz hVz
  classical
  have hQI := hIst.1
  have hvarA := hN.var A.F.var hQI.1
  obtain ⟨C0, hC0, hzC0⟩ := isPoint_of_mem hvarA.1 hz.1
  have hzloc := hBa.spec_iff.1 hzC0
  obtain ⟨R0, hR0, _, _, _, _, _, _, hdomz⟩ := hz.1
  obtain ⟨p, hp⟩ := A.pp R0 hR0
  have hπz : A.boundaryIdeal z = spanIn z {p} := by
    show pullback A.F.X A.F.π z = _
    rw [hI.pull_at A.F.var hR0 hzloc.1 hdomz, hp, spanIn_spanIn_of_le hdomz.1]
  have hp0 : p ≠ 0 := by
    rintro rfl
    obtain ⟨_, _, T, _, ⟨f, hfT, hf0⟩, hπ⟩ := hI.at_pt (isOpenIn_self A.F.var) A.F.idl hR0
    have hf : f ∈ spanIn R0 {(0 : A.K)} := by rw [← hp, hπ]; exact subset_spanIn _ _ hfT
    have : f ∈ (⊥ : Submodule R0 A.K) := by rw [← Submodule.span_singleton_eq_bot.2 rfl]; exact hf
    exact hf0 ((Submodule.mem_bot R0).1 this)
  have hpR0 : p ∈ R0 := by
    have : p ∈ A.F.π R0 := by rw [hp]; exact subset_spanIn _ _ rfl
    exact (hI.at_pt (isOpenIn_self A.F.var) A.F.idl hR0).1 this
  have hpz : p ∈ z := hdomz.1 hpR0
  have hpM : p ∈ monomials A.boundaryIdeal z := by
    refine ⟨hpz, hp0, fun g hg => ?_⟩
    rw [hπz] at hg
    exact ⟨spanIn_subset_of_subset (Set.singleton_subset_iff.2 hpz) hg, 1, by rw [pow_one]; exact hg⟩
  obtain ⟨hπy, hyspec⟩ := hCC.1 A B i ι v N hc I hQI ζ hζ w z y₀ p hres hz hy hπz
  set T1 : Set B.K := Set.range v ∪ Set.range fun a => i p ^ N a / v a with hT1
  set B1 := Algebra.adjoin k (i '' (z : Set A.K) ∪ T1) with hB1
  set A1 := Algebra.adjoin k ((C0.map i : Set B.K) ∪ T1) with hA1
  have hzB1 : z.map i ≤ B1 := fun f hf => Algebra.subset_adjoin (Or.inl (Subalgebra.mem_map.1 hf))
  have hv0 : ∀ b, v b ≠ 0 := fun b => hc.indep.ne_zero b
  have hKB1 : Preserves τ (B1 : Set B.K) := by
    intro f hf
    refine hK.hasCoeffsIn_of_mem_adjoin (by (intro c; first | exact Subalgebra.algebraMap_mem _ c | exact Or.inl (Subalgebra.algebraMap_mem _ c) | exact Or.inl (Or.inl (Subalgebra.algebraMap_mem _ c)) | exact ⟨_, Subalgebra.algebraMap_mem _ c, AlgHom.commutes _ c⟩ | exact Or.inl ⟨_, Subalgebra.algebraMap_mem _ c, AlgHom.commutes _ c⟩ | exact Or.inl (Or.inl ⟨_, Subalgebra.algebraMap_mem _ c, AlgHom.commutes _ c⟩) | exact _root_.Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.isIntegral_algebraMap _ c)) τ (B := B1) (S := i '' (z : Set A.K) ∪ T1) ?_ f hf
    rintro g (hg | ⟨b, rfl⟩ | ⟨b, rfl⟩)
    · exact hasCoeffsIn_mono (fun x hx => hzB1 hx) (hKz g (Subalgebra.mem_map.2 hg))
    · exact hasCoeffsIn_of_isUnitMultiple (hVz b) (Algebra.subset_adjoin (Or.inr (Or.inl ⟨b, rfl⟩))) hzB1
    · exact hasCoeffsIn_of_isUnitMultiple (isUnitMultiple_div hA (hv0 b) (isUnitMultiple_pow (hMz p hpM) _) (hVz b))
        (Algebra.subset_adjoin (Or.inr (Or.inr ⟨b, rfl⟩))) hzB1
  have hlocA1 : IsLocalizationOf A1 B1 := by
    have := isLocalizationOf_adjoin_union (isLocalizationOf_map i hzloc.2) T1
    rwa [Subalgebra.coe_map] at this
  have hfgA1 : A1.FG := fg_adjoin_union (hC0.1.map i) ((Set.finite_range _).union (Set.finite_range _))
  have hfracA1 : IsFractionSubalgebra A1 := isFractionSubalgebra_of_closure_eq_top (closure_eq_top_of_adjoin_eq_top i v hc.gen hC0.2.1
    (fun c hc' => Algebra.subset_adjoin (Or.inl (Subalgebra.mem_map.2 ⟨c, hc', rfl⟩)))
    (fun b => Algebra.subset_adjoin (Or.inr (Or.inl ⟨b, rfl⟩))))
  have hKy : Preserves τ (y₀ : Set B.K) := hKN τ A1 B1 y₀ hτ hfgA1 hfracA1 hlocA1 hKB1 hyspec
  have hB1y : B1 ≤ y₀ := le_of_mem_spec_normalization hyspec
  have hzy : z.map i ≤ y₀ := hzB1.trans hB1y
  have hip0 : i p ≠ 0 := (map_ne_zero i).2 hp0
  have hipy : i p ∈ y₀ := hzy (Subalgebra.mem_map.2 ⟨p, hpz, rfl⟩)
  have hsp : IsUnitMultiple ((z.map i : Subalgebra k B.K) : Set B.K) τ (i p) := hMz p hpM
  have hIdlB : IsCoherentIdeal B.space (pullbackIdeal i A.space I) := ((hCF A B i ι v N hc).2.2.2.1 I hIst).1.1
  have hvarBy := hN.var B.F.var hIdlB
  have hMy : ∀ m ∈ monomials B.boundaryIdeal y₀, IsUnitMultiple (y₀ : Set B.K) τ m := fun m hm =>
    isUnitMultiple_of_principal_generator hK τ hτ (isPoint_of_mem hvarBy.1 hy.1) hKy hπy hipy hip0 hsp hzy hm.1 hm.2.1 hm.2.2
  obtain ⟨hdomxy, E, hEfin, hE, hxspec⟩ := hLogBlowupPoint
  obtain ⟨C1, hC1, hyC1⟩ := isPoint_of_mem hvarBy.1 hy.1
  have hyloc := hBa.spec_iff.1 hyC1
  set B3 := Algebra.adjoin k ((y₀ : Set B.K) ∪ E) with hB3
  set A3 := Algebra.adjoin k ((C1 : Set B.K) ∪ E) with hA3
  have hyB3 : y₀ ≤ B3 := fun f hf => Algebra.subset_adjoin (Or.inl hf)
  have hKB3 : Preserves τ (B3 : Set B.K) := by
    intro f hf
    refine hK.hasCoeffsIn_of_mem_adjoin (by (intro c; first | exact Subalgebra.algebraMap_mem _ c | exact Or.inl (Subalgebra.algebraMap_mem _ c) | exact Or.inl (Or.inl (Subalgebra.algebraMap_mem _ c)) | exact ⟨_, Subalgebra.algebraMap_mem _ c, AlgHom.commutes _ c⟩ | exact Or.inl ⟨_, Subalgebra.algebraMap_mem _ c, AlgHom.commutes _ c⟩ | exact Or.inl (Or.inl ⟨_, Subalgebra.algebraMap_mem _ c, AlgHom.commutes _ c⟩) | exact _root_.Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.isIntegral_algebraMap _ c)) τ (B := B3) (S := (y₀ : Set B.K) ∪ E) ?_ f hf
    rintro g (hg | hg)
    · exact hasCoeffsIn_mono (fun x hx => hyB3 hx) (hKy g hg)
    · obtain ⟨a, ha, b, hb, rfl⟩ := hE _ hg
      exact hasCoeffsIn_of_isUnitMultiple (isUnitMultiple_div hA hb.2.1 (hMy a ha) (hMy b hb))
        (Algebra.subset_adjoin (Or.inr hg)) hyB3
  have hKx : Preserves τ (x : Set B.K) := hKN τ A3 B3 x hτ (fg_adjoin_union hC1.1 hEfin)
    (isFractionSubalgebra_mono (fun f hf => Algebra.subset_adjoin (Or.inl hf)) hC1.2.1) (isLocalizationOf_adjoin_union hyloc.2 E) hKB3 hxspec
  refine ⟨hKx, fun m hm => ?_⟩
  have hxloc := (hBa.spec_iff.1 hxspec).1
  obtain ⟨R1, hR1, _, _, _, _, _, _, hdomy⟩ := hy.1
  have hπx : B.boundaryIdeal x = spanIn x {i p} := by
    have h1 : B.boundaryIdeal x = spanIn x (B.F.π R1) := hI.pull_at B.F.var hR1 hxloc (dominates_trans hdomxy hdomy)
    have h2 : B.boundaryIdeal y₀ = spanIn y₀ (B.F.π R1) := hI.pull_at B.F.var hR1 (hBa.spec_iff.1 hyspec).1 hdomy
    rw [h1, ← spanIn_spanIn_of_le hdomxy.1, ← h2, hπy, spanIn_spanIn_of_le hdomxy.1]
  have hWvar := hN.var B.F.var hWst.1.1
  exact isUnitMultiple_of_principal_generator hK τ hτ (isPoint_of_mem hWvar.1 hx.1) hKx hπx (hdomxy.1 hipy) hip0 hsp
    (hzy.trans hdomxy.1) hm.1 hm.2.1 hm.2.2
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ScalingMoves
