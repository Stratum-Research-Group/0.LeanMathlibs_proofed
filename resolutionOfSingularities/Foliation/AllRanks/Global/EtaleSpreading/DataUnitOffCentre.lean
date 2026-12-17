import Foliation.AllRanks.Global.EtaleSpreading.BadLocusIsFrame
import Foliation.AllRanks.Global.KummerCharts.KummerChartNormal
import Foliation.AllRanks.Local.Slicing.SliceDataForLowerRank

universe u

namespace Foliation.AllRanks.Global.EtaleSpreading

open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Statement.RationalCharts Curves.GlobalStep LocalGoodness Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable {K : IntermediateField k E} {F : Submodule K (Derivation k K K)} {X : Model k K} {π : IdealSheaf k K}

theorem mem_of_forall_maximal_mem_localisation (O : Subalgebra k E) {x : E}
    (h : ∀ M : Ideal O, M.IsMaximal → x ∈ Statement.RationalCharts.localizationAt O M) : x ∈ O := by
  let I : Ideal O :=
    { carrier := {b | (b : E) * x ∈ O}
      add_mem' := fun {a b} ha hb => by
        show ((a + b : O) : E) * x ∈ O
        rw [Subalgebra.coe_add, add_mul]; exact O.add_mem ha hb
      zero_mem' := by
        show ((0 : O) : E) * x ∈ O
        rw [Subalgebra.coe_zero, zero_mul]; exact O.zero_mem
      smul_mem' := fun c b hb => by
        show ((c • b : O) : E) * x ∈ O
        rw [smul_eq_mul, Subalgebra.coe_mul, mul_assoc]; exact O.mul_mem c.2 hb }
  by_cases hI : I = ⊤
  · have h1 : (1 : O) ∈ I := by rw [hI]; exact Submodule.mem_top
    have h2 : ((1 : O) : E) * x ∈ O := h1
    simpa using h2
  · obtain ⟨M, hM, hIM⟩ := Ideal.exists_le_maximal I hI
    obtain ⟨a, b, hb, hx⟩ := (Local.Slicing.mem_localizationAt_iff O M hM.isPrime x).1 (h M hM)
    exfalso
    apply hb
    apply hIM
    show (b : E) * x ∈ O
    have hb0 : (b : E) ≠ 0 := by
      intro h0; apply hb
      have : b = 0 := Subtype.ext h0
      rw [this]; exact M.zero_mem
    have e : (b : E) * x = a := by rw [hx]; field_simp
    rw [e]; exact a.2

theorem mem_of_isIntegral_toE [Desingularization.PerfectBaseField k] {R : Subalgebra k K} (hR : IsPoint R) {x : K}
    (hx : IsIntegral (Statement.mapToExtension K R) (x : E)) : x ∈ R := by
  obtain ⟨-, -, hfrac, -, -, hic, -⟩ := (ChartProperties.subalgebraSpectrumProperties k).pt hR
  haveI := hic
  have hnorm : IsIntegrallyClosed (Statement.mapToExtension K R) :=
    IsIntegrallyClosed.of_equiv (Subalgebra.equivMapOfInjective R K.val Subtype.val_injective).toRingEquiv
  have hf : ∀ z ∈ K, ∃ a ∈ Statement.mapToExtension K R, ∃ b ∈ Statement.mapToExtension K R, b ≠ 0 ∧ z = a / b := by
    intro z hz
    obtain ⟨a, ha, b, hb, hb0, hab⟩ := hfrac ⟨z, hz⟩
    refine ⟨(a : E), Subalgebra.mem_map.mpr ⟨a, ha, rfl⟩, (b : E), Subalgebra.mem_map.mpr ⟨b, hb, rfl⟩, ?_, ?_⟩
    · intro h0; apply hb0; exact_mod_cast h0
    · have := congrArg (fun t : K => (t : E)) hab
      simpa using this
  have hm := KummerCharts.mem_of_isIntegral_of_mem_fractionField K (Statement.mapToExtension K R) hnorm hf x.2 hx
  obtain ⟨y, hy, hyx⟩ := Subalgebra.mem_map.mp hm
  have : y = x := Subtype.ext hyx
  exact this ▸ hy

theorem root_ne_zero (ff : FrameData K F X π) (i : Fin ff.numEquations) : ff.roots i ≠ 0 := by
  intro h0
  obtain ⟨J, -, -, -, hprinc⟩ := ff.isNormalizedBlowupModel
  obtain ⟨g, hg0, hg⟩ := hprinc ff.ξ ff.hξ
  obtain ⟨-, a, ha, hv3⟩ := ff.isStronglyVeryGood_atCenter
  obtain ⟨M, hM⟩ := Ideal.exists_maximal (kummerNormalization K (Statement.mapToExtension K ff.ξ) ff.roots ff.rootDegree)
  obtain ⟨w, -, -, hfw⟩ := hv3 M hM
  have hp : ∏ j, ff.roots j ^ a j = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (by rw [h0]; exact zero_pow (ha i).ne')
  have hf0 : ff.fπ = 0 := by
    have : ((ff.fπ : K) : E) = 0 := by rw [hfw, hp, mul_zero]
    exact_mod_cast this
  have hgm : g ∈ spanIn ff.ξ {g} := Submodule.subset_span (Set.mem_singleton g)
  rw [← hg, ff.hfπ, hf0] at hgm
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hgm
  rw [smul_zero] at hc
  exact hg0 hc.symm

variable (K F X π)

theorem data_isUnit_offCentre : BoundaryEquationsUnitOffZ K F X π := by
  intro hS ff W' V hB hV i R hR hZ
  haveI : IsAlgClosed k := hS.1
  have hX : IsNormalVariety X := hS.2.2.2.2.1
  have hW : IsNormalVariety ff.model := ff.isNormalVariety
  have hWX : LiesOver ff.model X := over_of_isNormalizedBlowupModel hX ff.isNormalizedBlowupModel
  obtain ⟨-, -, -, -, hfr⟩ := badLocusClosedInCentre K F X π hS ff
  obtain ⟨-, -, hβI, hβc, -⟩ := hfr hB
  obtain ⟨hBM, hVo, hVξ⟩ := hV.1 hB
  obtain ⟨J, hJ, rfl⟩ := hBM
  obtain ⟨hW'v, hmod, -⟩ := (ChartProperties.normalizedBlowupChartDescription k).var hW hJ.1
  have hRW' : R ∈ normalizedBlowup ff.model J := hVo.1 hR
  have hpi := (ChartProperties.idealSheafAxioms k).pull_idl hW (Seeing.isOpenIn_self hW'v) hmod.1 hβI
  have hRl : IsLocalSubalgebra R := Seeing.isLocalSubalgebra_of_mem_isVariety hW'v hRW'
  have hpp : pullback ff.model (pullback X π) R = pullback X π R :=
    (ChartProperties.idealSheafAxioms k).pull_pull hX hW hWX hRl (hmod.1 R hRW')
  have hnB : ¬ ff.IsOverResidualLocus R := by
    intro hOB
    apply hOB
    have h1 : (1 : K) ∈ pullback ff.model (pullback X π) R := by rw [hpp]; exact hZ
    obtain ⟨-, n, hn⟩ := hpi.2.1 (pullback X π) hβc R hRW' h1
    rw [one_pow, Seeing.spanIn_isCoherentIdeal_eq hW'v hpi.1 hRW'] at hn
    exact hn
  have hRV : R ∈ ff.Vξ := hVξ R hR hnB
  have hnO : ff.roots i ∈ kummerNormalization K (Statement.mapToExtension K R) ff.roots ff.rootDegree := ff.adapted.1 R hRV i
  have hinv : (ff.roots i)⁻¹ ∈ kummerNormalization K (Statement.mapToExtension K R) ff.roots ff.rootDegree :=
    mem_of_forall_maximal_mem_localisation _ (fun M hM => by
      by_contra h
      exact (ff.adapted.2.2.1 R hRV M hM).1 ⟨i, h⟩ hZ)
  have hGn : ((ff.equations i : K) : E) = ff.roots i ^ ff.rootDegree := (ff.isStronglyVeryGood_atCenter.1.1.2.2.1 i).symm
  have hpt : IsPoint R := Seeing.isPoint_of_mem_isVariety hW (ff.isOpenIn_adaptedNbhd.1 hRV)
  have hGO : ((ff.equations i : K) : E) ∈ kummerNormalization K (Statement.mapToExtension K R) ff.roots ff.rootDegree := by
    rw [hGn]; exact Subalgebra.pow_mem _ hnO _
  have hGiO : (((ff.equations i)⁻¹ : K) : E) ∈ kummerNormalization K (Statement.mapToExtension K R) ff.roots ff.rootDegree := by
    rw [IntermediateField.coe_inv, hGn, ← inv_pow]; exact Subalgebra.pow_mem _ hinv _
  have hG0 : ff.equations i ≠ 0 := by
    intro h0
    apply root_ne_zero ff i
    have : ff.roots i ^ ff.rootDegree = 0 := by rw [← hGn, h0]; simp
    exact (pow_eq_zero_iff (ff.isStronglyVeryGood_atCenter.1.1.1).ne').mp this
  exact ⟨mem_of_isIntegral_toE hpt hGO.1, hG0, mem_of_isIntegral_toE hpt hGiO.1⟩

end Foliation.AllRanks.Global.EtaleSpreading
