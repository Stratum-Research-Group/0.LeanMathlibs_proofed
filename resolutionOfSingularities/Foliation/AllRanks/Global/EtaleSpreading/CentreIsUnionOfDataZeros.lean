import Foliation.AllRanks.Global.EtaleSpreading.KummerCoverEtaleOffCentre

universe u

namespace Foliation.AllRanks.Global.EtaleSpreading

open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Statement.RationalCharts Curves.GlobalStep LocalGoodness Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable {K : IntermediateField k E} {F : Submodule K (Derivation k K K)} {X : Model k K} {π : IdealSheaf k K}

theorem vgPoint_root_ne_zero (P : StrongVGPoint K F X π) (i : Fin P.numEquations) : P.roots i ≠ 0 := by
  intro h0
  obtain ⟨J, -, -, -, hprinc⟩ := P.isNormalizedBlowupModel
  obtain ⟨g, hg0, hg⟩ := hprinc P.point P.point_mem
  obtain ⟨-, a, ha, hv3⟩ := P.isStronglyVeryGood_roots
  obtain ⟨M, hM⟩ := Ideal.exists_maximal (kummerNormalization K (Statement.mapToExtension K P.point) P.roots P.rootDegree)
  obtain ⟨w, -, -, hfw⟩ := hv3 M hM
  have hp : ∏ j, P.roots j ^ a j = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (by rw [h0]; exact zero_pow (ha i).ne')
  have hf0 : P.fπ = 0 := by
    have : ((P.fπ : K) : E) = 0 := by rw [hfw, hp, mul_zero]
    exact_mod_cast this
  have hgm : g ∈ spanIn P.point {g} := Submodule.subset_span (Set.mem_singleton g)
  rw [← hg, P.hfπ, hf0] at hgm
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hgm
  rw [smul_zero] at hc
  exact hg0 hc.symm

theorem le_locAt_maximal (O : Subalgebra k E) {M : Ideal O} (hM : M.IsMaximal) : O ≤ Statement.RationalCharts.localizationAt O M :=
  fun x hx => Algebra.subset_adjoin ⟨⟨x, hx⟩, 1, fun h1 => hM.ne_top ((Ideal.eq_top_iff_one _).mpr h1), by simp⟩

theorem centre_eq_iUnion_dataZeros (hS : FoliationSetting K F X π) (P : StrongVGPoint K F X π) (V : Model k K) (hV : IsAdaptedNbhd P V) :
    (∀ R ∈ V, ((1 : K) ∉ pullback X π R ↔ ∃ i, P.equations i ∈ nonUnits R)) ∧ ∀ i, ∀ R ∈ V, P.equations i ∈ R := by
  haveI : IsAlgClosed k := hS.1
  have hpt : ∀ R ∈ V, IsPoint R := fun R hR => Seeing.isPoint_of_mem_isVariety P.isNormalVariety (hV.1.1 hR)
  have hGn : ∀ i, ((P.equations i : K) : E) = P.roots i ^ P.rootDegree := fun i => (P.isStronglyVeryGood_roots.1.1.2.2.1 i).symm
  have hm : 0 < P.rootDegree := P.isStronglyVeryGood_roots.1.1.1
  have hmemA : ∀ {R : Subalgebra k K} {x : K}, x ∈ R → (x : E) ∈ Statement.mapToExtension K R :=
    fun {R x} hx => Subalgebra.mem_map.mpr ⟨x, hx, rfl⟩
  have hGO : ∀ i, ∀ R ∈ V, ((P.equations i : K) : E) ∈ kummerNormalization K (Statement.mapToExtension K R) P.roots P.rootDegree := by
    intro i R hR; rw [hGn]; exact Subalgebra.pow_mem _ (hV.2.2.1 R hR i) _
  have hGR : ∀ i, ∀ R ∈ V, P.equations i ∈ R := fun i R hR => mem_of_isIntegral_toE (hpt R hR) (hGO i R hR).1
  refine ⟨fun R hR => ⟨fun hZ => ?_, fun ⟨i, hi⟩ hZ => ?_⟩, hGR⟩
  · obtain ⟨M, hM⟩ := Ideal.exists_maximal (kummerNormalization K (Statement.mapToExtension K R) P.roots P.rootDegree)
    obtain ⟨i, hi⟩ := (hV.2.2.2.2.1 R hR M hM).2 hZ
    refine ⟨i, hGR i R hR, fun hu => hi ?_⟩
    have hn0 := vgPoint_root_ne_zero P i
    have e : (P.roots i)⁻¹ = P.roots i ^ (P.rootDegree - 1) * (((P.equations i)⁻¹ : K) : E) := by
      obtain ⟨m', hm'⟩ : ∃ m', P.rootDegree = m' + 1 := ⟨P.rootDegree - 1, by omega⟩
      rw [IntermediateField.coe_inv, hGn, hm', Nat.add_sub_cancel, pow_succ]
      field_simp
    have hO : (P.roots i)⁻¹ ∈ kummerNormalization K (Statement.mapToExtension K R) P.roots P.rootDegree := by
      rw [e]
      exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (hV.2.2.1 R hR i) _)
        (Local.Uniformization.le_onor K _ (mem_of_mem_toE K R) _ _ (hmemA hu.2.2))
    exact le_locAt_maximal _ hM hO
  · apply hi.2
    have hinv : (P.roots i)⁻¹ ∈ kummerNormalization K (Statement.mapToExtension K R) P.roots P.rootDegree :=
      mem_of_forall_maximal_mem_localisation _ (fun M hM => by
        by_contra h
        exact (hV.2.2.2.2.1 R hR M hM).1 ⟨i, h⟩ hZ)
    have hGiO : (((P.equations i)⁻¹ : K) : E) ∈ kummerNormalization K (Statement.mapToExtension K R) P.roots P.rootDegree := by
      rw [IntermediateField.coe_inv, hGn, ← inv_pow]; exact Subalgebra.pow_mem _ hinv _
    have hG0 : P.equations i ≠ 0 := by
      intro h0
      apply vgPoint_root_ne_zero P i
      have : P.roots i ^ P.rootDegree = 0 := by rw [← hGn, h0]; simp
      exact (pow_eq_zero_iff hm.ne').mp this
    exact ⟨hGR i R hR, hG0, mem_of_isIntegral_toE (hpt R hR) hGiO.1⟩

end Foliation.AllRanks.Global.EtaleSpreading
