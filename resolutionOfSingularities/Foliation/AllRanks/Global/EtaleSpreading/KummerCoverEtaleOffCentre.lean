import Foliation.AllRanks.Global.EtaleSpreading.DataUnitOffCentre
import Foliation.AllRanks.Global.KummerCharts.KummerChartChangeOfTrivialization

universe u

namespace Foliation.AllRanks.Global.EtaleSpreading

open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Statement.RationalCharts Curves.GlobalStep LocalGoodness Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable {K : IntermediateField k E} {F : Submodule K (Derivation k K K)} {X : Model k K} {π : IdealSheaf k K}

theorem mem_genericOpen_of_offCentre (hS : FoliationSetting K F X π) (ff : FrameData K F X π) {W' V : Model k K}
    (hB : ff.residualLocus.Nonempty) (hV : ff.IsFrameOpenIn W' V) {R : Subalgebra k K} (hR : R ∈ V)
    (hZ : (1 : K) ∈ pullback X π R) : R ∈ ff.Vξ := by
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
  refine hVξ R hR (fun hOB => hOB ?_)
  have h1 : (1 : K) ∈ pullback ff.model (pullback X π) R := by rw [hpp]; exact hZ
  obtain ⟨-, n, hn⟩ := hpi.2.1 (pullback X π) hβc R hRW' h1
  rw [one_pow, Seeing.spanIn_isCoherentIdeal_eq hW'v hpi.1 hRW'] at hn
  exact hn

theorem toE_point_normal_fraction [Desingularization.PerfectBaseField k] {R : Subalgebra k K} (hR : IsPoint R) :
    IsIntegrallyClosed (Statement.mapToExtension K R) ∧ ∀ z ∈ K, ∃ a ∈ Statement.mapToExtension K R, ∃ b ∈ Statement.mapToExtension K R, b ≠ 0 ∧ z = a / b := by
  obtain ⟨-, -, hfrac, -, -, hic, -⟩ := (ChartProperties.subalgebraSpectrumProperties k).pt hR
  haveI := hic
  refine ⟨IsIntegrallyClosed.of_equiv
    (Subalgebra.equivMapOfInjective R K.val Subtype.val_injective).toRingEquiv, ?_⟩
  intro z hz
  obtain ⟨a, ha, b, hb, hb0, hab⟩ := hfrac ⟨z, hz⟩
  refine ⟨(a : E), Subalgebra.mem_map.mpr ⟨a, ha, rfl⟩, (b : E), Subalgebra.mem_map.mpr ⟨b, hb, rfl⟩, ?_, ?_⟩
  · intro h0; apply hb0; exact_mod_cast h0
  · have := congrArg (fun t : K => (t : E)) hab
    simpa using this

variable (K F X π)

theorem kummerCover_etale_offCentre : NormalizationEtaleOffZ K F X π := by
  intro hS ff W' V hB hV R hR hZ
  haveI : IsAlgClosed k := hS.1
  haveI : CharZero k := hS.2.1
  have hRV : R ∈ ff.Vξ := mem_genericOpen_of_offCentre hS ff hB hV hR hZ
  have hpt : IsPoint R := Seeing.isPoint_of_mem_isVariety ff.isNormalVariety (ff.isOpenIn_adaptedNbhd.1 hRV)
  obtain ⟨hnorm, hfracA⟩ := toE_point_normal_fraction hpt
  have hGu : ∀ i, IsUnitIn R (ff.equations i) := fun i => data_isUnit_offCentre K F X π hS ff W' V hB hV i R hR hZ
  have hm : 0 < ff.rootDegree := ff.isStronglyVeryGood_atCenter.1.1.1
  have hGn : ∀ i, ((ff.equations i : K) : E) = ff.roots i ^ ff.rootDegree := fun i => (ff.isStronglyVeryGood_atCenter.1.1.2.2.1 i).symm
  have hAK : ∀ z ∈ Statement.mapToExtension K R, z ∈ K := mem_of_mem_toE K R
  have hmemA : ∀ {x : K}, x ∈ R → (x : E) ∈ Statement.mapToExtension K R := fun {x} hx => Subalgebra.mem_map.mpr ⟨x, hx, rfl⟩
  let S : Finset E := Finset.univ.image ff.roots ∪ (Polynomial.nthRoots ff.rootDegree (1 : E)).toFinset
  have hSu : ∀ x ∈ S, ∃ n : ℕ, 0 < n ∧ ∃ u : Statement.mapToExtension K R, IsUnit u ∧ x ^ n = algebraMap (Statement.mapToExtension K R) E u := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      refine ⟨ff.rootDegree, hm, ⟨((ff.equations i : K) : E), hmemA (hGu i).1⟩, ?_, (hGn i).symm⟩
      refine isUnit_iff_exists_inv.mpr ⟨⟨(((ff.equations i)⁻¹ : K) : E), hmemA (hGu i).2.2⟩, ?_⟩
      apply Subtype.ext
      have h0 : ((ff.equations i : K) : E) ≠ 0 := by
        intro h; apply (hGu i).2.1; exact_mod_cast h
      simp only [Subalgebra.coe_mul, Subalgebra.coe_one, IntermediateField.coe_inv]
      exact mul_inv_cancel₀ h0
    · refine ⟨ff.rootDegree, hm, 1, isUnit_one, ?_⟩
      rw [map_one]
      exact (Polynomial.mem_nthRoots hm).mp (Multiset.mem_toFinset.mp hx)
  obtain ⟨het, hic⟩ := KummerCharts.etale_adjoin_roots_of_isUnit (R := Statement.mapToExtension K R) (L := E) Subtype.val_injective
    (fun n hn => KummerCharts.isUnit_natCast_subalgebra (Statement.mapToExtension K R) n hn) S hSu
  have hle : Statement.mapToExtension K R ≤ kummerNormalization K (Statement.mapToExtension K R) ff.roots ff.rootDegree := Local.Uniformization.le_onor K _ hAK _ _
  have hSK : ∀ x ∈ (S : Set E), x ∈ kummerExtension K ff.roots ff.rootDegree := by
    intro x hx
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with hx | hx
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      exact Local.Uniformization.n_mem_kprime K ff.roots ff.rootDegree i
    · exact IntermediateField.subset_adjoin K _
        (Or.inr ((Polynomial.mem_nthRoots hm).mp (Multiset.mem_toFinset.mp hx)))
  have hsub : ∀ x, x ∈ Algebra.adjoin (Statement.mapToExtension K R) (S : Set E) ↔ x ∈ kummerNormalization K (Statement.mapToExtension K R) ff.roots ff.rootDegree := by
    intro x
    constructor
    · intro hx
      refine Algebra.adjoin_induction (fun y hy => ?_) (fun a => ?_) (fun y z _ _ hy hz => ?_)
        (fun y z _ _ hy hz => ?_) hx
      · obtain ⟨n, hn, u, -, hyu⟩ := hSu y (Finset.mem_coe.mp hy)
        exact ⟨KummerCharts.isIntegral_of_pow_eq_algebraMap hn hyu, hSK y hy⟩
      · exact hle a.2
      · exact Subalgebra.add_mem _ hy hz
      · exact Subalgebra.mul_mem _ hy hz
    · intro hx
      have hint : IsIntegral (Statement.mapToExtension K R) x := hx.1
      let A := Statement.mapToExtension K R
      let T := Algebra.adjoin A (S : Set E)
      letI aAT : Algebra A T := T.algebra
      letI aTE : Algebra T E := T.toAlgebra
      let aAE : Algebra A E := A.toAlgebra
      letI : @IsScalarTower A T E aAT.toSMul aTE.toSMul aAE.toSMul :=
        @IsScalarTower.of_algebraMap_eq A T E A.toCommSemiring T.toCommSemiring inferInstance
          aAT aTE aAE (fun _ => rfl)
      refine (KummerCharts.isIntegrallyClosed_subalgebra_iff T).1 hic x hint.tower_top ?_
      let B : Subring E := (Algebra.adjoin (Statement.mapToExtension K R) (S : Set E)).toSubring
      have hKB : ∀ z ∈ K, z ∈ KummerCharts.fracSubfield B := by
        intro z hz
        obtain ⟨a, ha, b, hb, hb0, hab⟩ := hfracA z hz
        exact ⟨a, (Algebra.adjoin (Statement.mapToExtension K R) (S : Set E)).algebraMap_mem (⟨a, ha⟩ : Statement.mapToExtension K R),
          b, (Algebra.adjoin (Statement.mapToExtension K R) (S : Set E)).algebraMap_mem (⟨b, hb⟩ : Statement.mapToExtension K R), hb0, hab⟩
      let Fd : IntermediateField K E := (KummerCharts.fracSubfield B).toIntermediateField (fun c => hKB c c.2)
      have hl : IntermediateField.adjoin K (Set.range ff.roots ∪ {z : E | z ^ ff.rootDegree = 1}) ≤ Fd := by
        rw [IntermediateField.adjoin_le_iff]
        intro z hz
        have hzS : z ∈ (S : Set E) := by
          rcases hz with ⟨i, rfl⟩ | hz
          · exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
          · exact Finset.mem_coe.mpr (Finset.mem_union_right _
              (Multiset.mem_toFinset.mpr ((Polynomial.mem_nthRoots hm).mpr hz)))
        exact ⟨z, Algebra.subset_adjoin hzS, 1, B.one_mem, one_ne_zero, (div_one z).symm⟩
      exact hl hx.2
  refine ⟨hle, ?_⟩
  letI : Algebra (Statement.mapToExtension K R) (kummerNormalization K (Statement.mapToExtension K R) ff.roots ff.rootDegree) := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  let e : Algebra.adjoin (Statement.mapToExtension K R) (S : Set E) ≃ₐ[Statement.mapToExtension K R] kummerNormalization K (Statement.mapToExtension K R) ff.roots ff.rootDegree :=
    { toFun := fun x => ⟨x, (hsub x).1 x.2⟩
      invFun := fun x => ⟨x, (hsub x).2 x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  exact Algebra.Etale.of_equiv e

end Foliation.AllRanks.Global.EtaleSpreading
