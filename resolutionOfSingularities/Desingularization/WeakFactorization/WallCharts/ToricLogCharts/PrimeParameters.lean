import Desingularization.WeakFactorization.WallCharts.ToricLogCharts.RegularityAndSnc
import Desingularization.AlgebraicIndependence.RegularLocalRingQuotient
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.GoodLocusPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.SncOfEtaleLogChartSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.WallCharts.ToricLogCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.LogCharts Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.SncRegularity IsLocalRing

universe u

private theorem false_of_linearIndependent_eq_smul {F M : Type*} {ι : Type*} [Field F] [AddCommGroup M] [Module F M] {v : ι → M}
    (h : LinearIndependent F v) {i j : ι} (hij : i ≠ j) (c : F) (he : v j = c • v i) : False := by
  classical
  rw [linearIndependent_iff'] at h
  have key := h {j, i} (fun t => if t = j then 1 else -c)
    (by rw [Finset.sum_pair hij.symm]; simp [hij, he]) j (by simp)
  simp at key

private theorem toCotangent_mul {R : Type*} [CommRing R] [IsLocalRing R] (r a : R) (ha : a ∈ maximalIdeal R)
    (hra : r * a ∈ maximalIdeal R) :
    ((maximalIdeal R).toCotangent ⟨r * a, hra⟩ : CotangentSpace R) =
      algebraMap R (ResidueField R) r • ((maximalIdeal R).toCotangent ⟨a, ha⟩ : CotangentSpace R) := by
  rw [algebraMap_smul, ← LinearMap.map_smul]
  rfl

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

private theorem isUnit_iff_isUnitIn_val (R : Subalgebra k K) (x : R) :
    IsUnit x ↔ _root_.Desingularization.LogRegularModels.IsUnitIn R (x : K) := by
  rw [_root_.Desingularization.LogRegularModels.IsUnitIn.eq_1]
  constructor
  · rintro ⟨u, rfl⟩
    have h : ((u : R) : K) * ((u⁻¹ : Rˣ) : R) = 1 := congrArg Subtype.val u.val_inv
    refine ⟨(u : R).2, ?_, ?_⟩
    · intro h0
      rw [h0, zero_mul] at h
      exact zero_ne_one h
    · rw [inv_eq_of_mul_eq_one_right h]
      exact ((u⁻¹ : Rˣ) : R).2
  · rintro ⟨-, hne, hinv⟩
    exact isUnit_iff_exists_inv.mpr ⟨⟨(x : K)⁻¹, hinv⟩, Subtype.ext (mul_inv_cancel₀ hne)⟩

private theorem linearIndependent_cotangent_of_span {R : Type*} [CommRing R] [IsRegularLocalRing R] {n : ℕ}
    (x : Fin n → R) (hx : ∀ i, x i ∈ maximalIdeal R) (hspan : Ideal.span (Set.range x) = maximalIdeal R)
    (hdim : ringKrullDim R = n) :
    LinearIndependent (ResidueField R) (fun i => (maximalIdeal R).toCotangent ⟨x i, hx i⟩) := by
  apply linearIndependent_of_top_le_span_of_card_eq_finrank
  · rw [top_le_iff]
    have hfun : (fun i => (maximalIdeal R).toCotangent ⟨x i, hx i⟩) =
        (maximalIdeal R).toCotangent ∘ (fun i => (⟨x i, hx i⟩ : maximalIdeal R)) := rfl
    rw [hfun, Set.range_comp, IsLocalRing.CotangentSpace.span_image_eq_top_iff,
      ← (Submodule.map_injective_of_injective (Submodule.injective_subtype _)).eq_iff,
      Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp]
    exact hspan
  · have h := (IsRegularLocalRing.iff_finrank_cotangentSpace R).mp inferInstance
    rw [hdim] at h
    rw [Fintype.card_fin]
    exact_mod_cast h.symm

theorem regular_parameters_prime (R : Subalgebra k K) {c' : ℕ} (z : Fin c' → K) (hz : ∀ j, z j ∈ R)
    (hmax : _root_.Desingularization.LogRegularModels.nonUnits R = _root_.Desingularization.LogRegularModels.spanIn R (Set.range z)) (hreg : IsRegularLocalRing R) (hdim : ringKrullDim R = c') :
    (∀ j, z j ≠ 0) ∧ (∀ j, (Ideal.span {(⟨z j, hz j⟩ : R)}).IsPrime) ∧
      ∀ j j', j ≠ j' → ∀ s ∈ R, z j ≠ s * z j' := by
  haveI := hreg
  set zz : Fin c' → R := fun j => ⟨z j, hz j⟩ with hzz
  have hspanR : Ideal.span (Set.range zz) = maximalIdeal R := by
    ext x
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_isUnitIn_val R x]
    have hx : (x : K) ∈ _root_.Desingularization.LogRegularModels.nonUnits R ↔
        ¬ _root_.Desingularization.LogRegularModels.IsUnitIn R (x : K) := by
      rw [_root_.Desingularization.LogRegularModels.nonUnits.eq_1, Set.mem_ofPred_eq]
      exact ⟨fun h => h.2, fun h => ⟨x.2, h⟩⟩
    rw [← hx, hmax, _root_.Desingularization.LogRegularModels.spanIn.eq_1, SetLike.mem_coe]
    have hmap : Submodule.map (Algebra.linearMap R K) (Ideal.span (Set.range zz)) =
        Submodule.span R (Set.range z) := by
      rw [Ideal.span, Submodule.map_span, ← Set.range_comp]
      rfl
    rw [← hmap, Submodule.mem_map]
    constructor
    · intro h
      exact ⟨x, h, rfl⟩
    · rintro ⟨y, hy, hyx⟩
      have hyx' : y = x := Subtype.ext hyx
      rwa [← hyx']
  have hzm : ∀ j, zz j ∈ maximalIdeal R := fun j => hspanR ▸ Ideal.subset_span ⟨j, rfl⟩
  have hli := linearIndependent_cotangent_of_span zz hzm hspanR hdim
  refine ⟨fun j h0 => ?_, fun j => ?_, fun j j' hjj' s hs heq => ?_⟩
  · apply Desingularization.LocalCoordinates.RegularAndNormalCrossings.RegularLocalRing.notMem_maximalIdeal_sq
      zz hzm hli j
    have h0' : zz j = 0 := Subtype.ext h0
    rw [h0']
    exact zero_mem _
  · exact Desingularization.LocalCoordinates.RegularAndNormalCrossings.RegularLocalRing.isPrime_span_singleton
      zz hzm hli j
  · have hmul : (⟨s, hs⟩ : R) * zz j' ∈ maximalIdeal R := Ideal.mul_mem_left _ _ (hzm j')
    have hsub : (⟨zz j, hzm j⟩ : maximalIdeal R) = ⟨(⟨s, hs⟩ : R) * zz j', hmul⟩ :=
      Subtype.ext (Subtype.ext heq)
    apply false_of_linearIndependent_eq_smul hli (Ne.symm hjj') (algebraMap R (ResidueField R) ⟨s, hs⟩)
    show (maximalIdeal R).toCotangent ⟨zz j, hzm j⟩ = _
    rw [hsub]
    exact toCotangent_mul _ _ (hzm j') hmul

theorem exponents_nonneg (R : Subalgebra k K) {c' : ℕ} (z : Fin c' → K) (hz : ∀ j, z j ∈ R)
    (hmax : _root_.Desingularization.LogRegularModels.nonUnits R = _root_.Desingularization.LogRegularModels.spanIn R (Set.range z)) (hreg : IsRegularLocalRing R) (hdim : ringKrullDim R = c')
    {ι : Type} [Fintype ι] (b : ι ↪ Fin c') (U : K) (hU : _root_.Desingularization.LogRegularModels.IsUnitIn R U) (e : ι → ℤ)
    (h : U * ∏ i, z (b i) ^ e i ∈ R) : ∀ i, 0 ≤ e i := by
  haveI := hreg
  obtain ⟨hne, hprime, hdist⟩ := regular_parameters_prime R z hz hmax hreg hdim
  obtain ⟨hUR, hU0, hUinv⟩ := hU
  intro i₀
  by_contra hneg'
  have hneg : e i₀ < 0 := by omega
  set zz : Fin c' → R := fun j => ⟨z j, hz j⟩ with hzz
  have key : ∀ i, z (b i) ^ e i * z (b i) ^ (-e i).toNat = z (b i) ^ (e i).toNat := by
    intro i
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (hne (b i))]
    congr 1
    omega
  have eqK : (U * ∏ i, z (b i) ^ e i) * ∏ i, z (b i) ^ (-e i).toNat =
      U * ∏ i, z (b i) ^ (e i).toNat := by
    rw [mul_assoc, ← Finset.prod_mul_distrib]
    simp_rw [key]
  set Y : R := ⟨_, h⟩ with hY
  set Uu : R := ⟨U, hUR⟩ with hUu
  set D : R := ∏ i, zz (b i) ^ (-e i).toNat with hD
  set N : R := ∏ i, zz (b i) ^ (e i).toNat with hN
  have eqR : Y * D = Uu * N := by
    apply Subtype.ext
    simp only [hY, hUu, hD, hN, hzz, Subalgebra.coe_mul, SubmonoidClass.coe_finsetProd, SubmonoidClass.coe_pow]
    exact eqK
  have hp0 : zz (b i₀) ≠ 0 := fun h0 => hne (b i₀) (congrArg Subtype.val h0)
  have hp : Prime (zz (b i₀)) := (Ideal.span_singleton_prime hp0).mp (hprime (b i₀))
  have hpD : zz (b i₀) ∣ D :=
    (dvd_pow_self _ (by omega : (-e i₀).toNat ≠ 0)).trans
      (Finset.dvd_prod_of_mem (fun i => zz (b i) ^ (-e i).toNat) (Finset.mem_univ i₀))
  have hpUN : zz (b i₀) ∣ Uu * N := eqR ▸ dvd_mul_of_dvd_right hpD Y
  have hUunit : IsUnit Uu :=
    isUnit_iff_exists_inv.mpr ⟨⟨U⁻¹, hUinv⟩, Subtype.ext (mul_inv_cancel₀ hU0)⟩
  have hpN : zz (b i₀) ∣ N := hUunit.dvd_mul_left.mp hpUN
  obtain ⟨i, -, hi⟩ := (hp.dvd_finsetProd_iff _).mp hpN
  by_cases hep : (e i).toNat = 0
  · rw [hep, pow_zero] at hi
    exact hp.not_isUnit (isUnit_of_dvd_one hi)
  · have hii : i ≠ i₀ := by
      rintro rfl
      apply hep
      omega
    obtain ⟨s, hs⟩ := hp.dvd_of_dvd_pow hi
    apply hdist (b i) (b i₀) (fun hb => hii (b.injective hb)) s s.2
    have hs' := congrArg Subtype.val hs
    rw [mul_comm]
    exact hs'

end Desingularization.WeakFactorization.WallCharts.ToricLogCharts
