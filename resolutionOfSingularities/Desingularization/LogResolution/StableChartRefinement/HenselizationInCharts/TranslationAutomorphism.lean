import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.IsometricExtension
import Desingularization.LogResolution.ThickLocalUniformization.SharpClosurePBasis
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.ResidueIntegrality
import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.HenselizationSubalgebra
open IntermediateField Filter Topology
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FormalFlows.TranslationAutomorphism
namespace BoundedCoefficients
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω}

abbrev subfieldAlgebra {κ : Subfield Ω} (hκ : ∀ c ∈ κ, c ∈ L) : Algebra κ L :=
  ((κ.subtype).codRestrict L.toSubring fun c => hκ c c.2 : κ →+* L).toAlgebra

theorem finiteType_of_isAffineModel (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) {κ : Subfield Ω} {B : Subalgebra k Ω}
    (hB : IsAffineModel κ (normValuation Ω) L B) (hκ : ∀ c ∈ κ, c ∈ L) : letI := subfieldAlgebra hκ; Algebra.EssFiniteType κ L := by
  letI := subfieldAlgebra hκ
  haveI := GaussExtensions.essFiniteType_overGround hk hB
  let f : GaussExtensions.overGround κ L (fun c hc => hB.le_toSubalgebra (hB.ground_subset c hc)) →ₐ[κ] L :=
    { toFun := fun x => ⟨x.1, x.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl,
      map_add' := fun _ _ => rfl, commutes' := fun _ => rfl }
  exact Algebra.EssFiniteType.of_surjective f fun y => ⟨⟨y.1, y.2⟩, rfl⟩

theorem norm_coe_eq_one_of_isAffineModel {κ : Subfield Ω} {B : Subalgebra k Ω} (hB : IsAffineModel κ (normValuation Ω) L B) (c : κ) (hc : c ≠ 0) : ‖(c : Ω)‖ = 1 :=
  congrArg NNReal.toReal (GaussExtensions.valuation_algebraMap_eq_one_of_isAffineModel hB c hc)

theorem isPBasis_coords (A : PowerSeriesFlow L) (p : ℕ) [Fact p.Prime] [CharP Ω p] : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p A.tt := by
  have h : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis (ringExpChar Ω) A.tt := A.pb
  rwa [ringExpChar.eq Ω p] at h

variable [CompleteSpace Ω]

theorem mapsTo_sharpClosureOf_and_norm_sub_le (p : ℕ) [Fact p.Prime] [CharP Ω p] (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω))
    (A : PowerSeriesFlow L) {κ : Subfield Ω} (hA : A.IsLocalRingOfFiniteType κ) {N : ℕ} {a : Fin N → Ω} (g : Ω ≃ₐ[k] Ω) (hg : ∀ x, ‖g x‖ = ‖x‖)
    (hga : ∀ i, g (a i) = a i) {β : Ω} (hβ : β ∈ adjoinFamily L a) {r : ℝ≥0} (hr : r < 1) (hβr : ‖β‖₊ ≤ 1 * r)
    (hev : ∀ f : L, (f : Ω) ∈ A.Sg → g f = evalSeries A β f) :
    g '' sharpClosureOf κ (adjoinFamily L a) ⊆ sharpClosureOf κ (adjoinFamily L a) ∧ ∀ c ∈ κ, ‖g c - c‖ ≤ r := by
  obtain ⟨B, hB, hBS⟩ := hA
  have hκS := mem_axisRing_of_mem_subfield A hB hBS
  have hκL : ∀ c ∈ κ, c ∈ L := fun c hc => hB.le_toSubalgebra (hB.ground_subset c hc)
  have hLa : L ≤ adjoinFamily L a := le_sup_left
  have hκa : κ ≤ (adjoinFamily L a).toSubfield := fun c hc => hLa (hκL c hc)
  have hlink : ∀ c ∈ κ, ‖g c - c‖ ≤ r := fun c hc => by
    have h := nnnorm_evalSeries_sub_le A (coeffBounded_of_mem_axisRing A (f := ⟨c, hκL c hc⟩) (hκS c hc)) hβr hr
    rw [← hev ⟨c, hκL c hc⟩ (hκS c hc), one_mul] at h
    exact_mod_cast h
  refine ⟨?_, hlink⟩
  unfold sharpClosureOf
  rw [inf_eq_left.2 hκa]
  have hff : (frobenius κ p).Finite := frobenius_finite_of_isAffineModel hB
  obtain ⟨e, ⟨t₀⟩⟩ := Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization.exists_taylorDatum_of_frobenius_finite p κ hff
  have hpart : ∀ (f : L) n, ∑ e ∈ Finset.range n, A.coeff e f * β ^ e ∈ adjoinFamily L a := fun f n =>
    sum_mem fun e _ => mul_mem (hLa (coeffElem A e f).2) (pow_mem hβ e)
  have hclS : ∀ f : L, (f : Ω) ∈ A.Sg → g f ∈ (adjoinFamily L a).toSubfield.topologicalClosure := fun f hf => by
    rw [hev f hf]
    exact mem_closure_of_tendsto (hasSum_evalSeries A (coeffBounded_of_mem_axisRing A hf) hβr hr).tendsto_sum_nat
      (Eventually.of_forall fun n => hpart f n)
  letI := subfieldAlgebra hκL
  haveI := finiteType_of_isAffineModel hk hB hκL
  have hZ := Desingularization.LogResolution.ThickLocalUniformization.mapMemSharpClosureOfPBasis p e Ω κ (adjoinFamily L a).toSubfield t₀ L hκa (norm_coe_eq_one_of_isAffineModel hB) hff A.D A.tt (isPBasis_coords A p)
    ((g : Ω →+* Ω).comp (L.val : L →+* Ω)) r (by exact_mod_cast hr) (fun c => hlink c c.2)
    (fun x => by
      obtain ⟨n, d, hn, hd, h0, e⟩ := exists_num_den_mem_axisRing A x
      have hf : (x : Ω) = n / d := by rw [← e]; push_cast; field_simp
      show g x ∈ (adjoinFamily L a).toSubfield.topologicalClosure
      rw [hf, map_div₀]; exact div_mem (hclS n hn) (hclS d hd))
    (fun i => by
      refine Desingularization.LogResolution.ThickLocalUniformization.NondegenerateZeros.mem_sharpClosure_of_mem ?_
      obtain ⟨d, hd⟩ := A.poly i
      show g (A.tt i) ∈ adjoinFamily L a
      rw [hev _ (A.tt_mem i), evalSeries_eq_sum_range A _ (d := d) fun e he => hd e he]
      exact hpart _ _)
  let U : IntermediateField k Ω := ((Desingularization.LogResolution.ThickLocalUniformization.NondegenerateZeros.sharpClosureSubfield κ (adjoinFamily L a).toSubfield).comap (g : Ω →+* Ω)).toIntermediateField
    fun x => hZ (algebraMap k L x)
  have hU : adjoinFamily L a ≤ U := sup_le (fun x hx => hZ ⟨x, hx⟩) (adjoin_le_iff.2 (by
    rintro _ ⟨i, rfl⟩
    show g (a i) ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions.sharpClosure κ (adjoinFamily L a).toSubfield
    rw [hga]; exact Desingularization.LogResolution.ThickLocalUniformization.NondegenerateZeros.mem_sharpClosure_of_mem (mem_adjoinFamily L a i)))
  refine Desingularization.LogResolution.ThickLocalUniformization.NondegenerateZeros.image_sharpClosure_subset_of_isTwist (norm_coe_eq_one_of_isAffineModel hB) t₀ (fun b => g (t₀.s b) - t₀.s b) (fun b => ⟨?_, ?_⟩) g.toRingEquiv hg
    ⟨fun b => by simp, r, by exact_mod_cast hr, fun c => hlink c c.2⟩ fun x hx => hU hx
  · exact (Desingularization.LogResolution.ThickLocalUniformization.NondegenerateZeros.sharpClosureSubfield κ (adjoinFamily L a).toSubfield).sub_mem (hU (hκa (t₀.s b).2))
      (Desingularization.LogResolution.ThickLocalUniformization.NondegenerateZeros.mem_sharpClosure_of_mem (hκa (t₀.s b).2))
  · exact (hlink _ (t₀.s b).2).trans_lt (by exact_mod_cast hr)

theorem exists_isometricAutFixing_isTranslationAutomorphism (p : ℕ) [Fact p.Prime] [CharP Ω p] (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω))
    {c : Cardinal.{u}} (hBig : IsCardinalSaturated k Ω c) (hL : max (Cardinal.mk L) Cardinal.aleph0 < c)
    (A : PowerSeriesFlow L) {κ : Subfield Ω} (hA : A.IsLocalRingOfFiniteType κ) {N : ℕ} {a : Fin N → Ω} (hG : IsGaussPoint (normValuation Ω) L.val a 1) (z' : L) (j : Fin N)
    (hz : ‖(z' : Ω)‖₊ ≤ A.radius) (hzfix : A.τ z' = PowerSeries.C z') :
    ∃ Φ : IsometricAutFixing L a, Φ.PreservesSharpClosure κ ∧ IsTranslationAutomorphism A z' j Φ ∧ Φ.RespectsLaw ∧ (¬ A.IsTightAt ‖(z' : Ω)‖₊ → Φ.IsTrivialOnGraded) := by
  obtain ⟨g, hg, hgL, hga⟩ := exists_isometric_algEquiv_extending hBig hL hG (nnnorm_specializationAlgHom A hG z' j hz) (isGaussPoint_specializationAlgHom A hG z' j hz)
  let Φ : IsometricAutFixing L a := ⟨g, hg, hga⟩
  have hLa : L ≤ adjoinFamily L a := le_sup_left
  have hz1 := nnnorm_param_lt_one A z' hz
  have hβ : (z' : Ω) * a j ∈ adjoinFamily L a := mul_mem (hLa z'.2) (mem_adjoinFamily L a j)
  have h1 := mapsTo_sharpClosureOf_and_norm_sub_le p hk A hA g hg hga hβ hz1 (nnnorm_mul_coord_le_one_mul A hG z' j hz) fun f hf => by
    rw [hgL, specializationAlgHom_of_mem_axisRing A hG z' j hz hf]
  have hg' : ∀ y, ‖g.symm y‖ = ‖y‖ := fun y => by rw [← hg (g.symm y), AlgEquiv.apply_symm_apply]
  have hga' : ∀ i, g.symm (a i) = a i := fun i => by rw [AlgEquiv.symm_apply_eq, hga]
  have hγm : inverseParameter A z' j (a := a) ∈ adjoinFamily L a := div_mem (neg_mem hβ) (add_mem (one_mem _) (mul_mem (hLa A.lawc.2) hβ))
  have hγ : g.symm (inverseParameter A z' j (a := a)) = inverseParameter A z' j (a := a) := by
    rw [AlgEquiv.symm_apply_eq]
    unfold inverseParameter
    rw [map_div₀, map_neg, map_add, map_one, map_mul, map_mul, map_mul, hga, hgL, hgL,
      specializationAlgHom_of_toPowerSeries_eq_C A hG z' j hz hzfix, specializationAlgHom_of_toPowerSeries_eq_C A hG z' j hz A.map_lawConst_eq_C]
  have hγn : ‖inverseParameter A z' j (a := a)‖₊ ≤ 1 * ‖(z' : Ω)‖₊ := by rw [one_mul]; exact nnnorm_inverseParameter_le A hG z' j hz
  have h2 := mapsTo_sharpClosureOf_and_norm_sub_le p hk A hA g.symm hg' hga' hγm hz1 hγn fun f hf => by
    have h := hasSum_map_isometric_algEquiv g.symm hg' (hasSum_specializationAlgHom_inverseParameter A hG z' j hz hf)
    refine h.unique ?_
    convert hasSum_evalSeries A (coeffBounded_of_mem_axisRing A hf) hγn hz1 using 2 with e
    rw [map_mul, map_pow, hγ, ← hgL, AlgEquiv.symm_apply_apply, coe_coeffElem]
  refine ⟨Φ, ⟨Set.Subset.antisymm h1.1 fun x hx => ⟨g.symm x, h2.1 ⟨x, hx, rfl⟩, by simp [Φ]⟩,
    _, by exact_mod_cast hz1, h1.2⟩, ⟨fun f hf => ?_, fun f hf => ?_⟩, respectsLaw_of_aut_eq_specializationAlgHom A hG z' j hz hzfix Φ hgL,
    fun hnt f hfL hf0 => ?_⟩
  · show HasSum _ (g f)
    rw [hgL, specializationAlgHom_of_mem_axisRing A hG z' j hz hf]
    exact hasSum_evalSeries A (coeffBounded_of_mem_axisRing A hf) (nnnorm_mul_coord_le_one_mul A hG z' j hz) hz1
  · have hfz : f = z' := Subtype.ext hf
    subst hfz
    refine ⟨hzfix, ?_⟩
    show g f = f
    rw [hgL, specializationAlgHom_of_toPowerSeries_eq_C A hG f j hz hzfix]
  · show ‖g f - f‖ < ‖f‖
    have h1 := nnnorm_specializationAlgHom_sub_lt A hG z' j hz hnt ⟨f, hfL⟩ hf0
    rw [← hgL] at h1
    exact_mod_cast h1

end BoundedCoefficients
end Desingularization.LogResolution.FormalFlows.TranslationAutomorphism
