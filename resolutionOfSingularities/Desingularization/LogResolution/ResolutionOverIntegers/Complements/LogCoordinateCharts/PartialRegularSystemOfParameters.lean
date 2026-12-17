import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.ExtendToMaximalIdealGenerators
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.GradedRingOfHomogeneous
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.HomogeneousRegularity
open IsLocalRing Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
universe u

theorem exists_mem_eq_unit_mul_of_span_eq_span_singleton {R : Type*} [CommRing R] [IsLocalRing R] [IsDomain R] (T : Set R) {a : R} (ha : a ≠ 0)
    (h : Ideal.span T = Ideal.span {a}) : ∃ t ∈ T, ∃ u : R, IsUnit u ∧ t = u * a := by
  classical
  have haT : a ∈ Ideal.span T := h ▸ Ideal.mem_span_singleton_self a
  obtain ⟨n, f, g, hsum⟩ := Submodule.mem_span_set'.1 haT
  have hc : ∀ i, ∃ c : R, (g i : R) = c * a := fun i => by
    have : (g i : R) ∈ Ideal.span {a} := h ▸ Ideal.subset_span (g i).2
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 this
    exact ⟨c, hc.symm⟩
  choose c hc using hc
  have h1 : (∑ i, f i * c i) * a = a := by
    conv_rhs => rw [← hsum]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_eq_mul, hc i, mul_assoc]
  have h2 : ∑ i, f i * c i = 1 := by
    have : (∑ i, f i * c i - 1) * a = 0 := by rw [sub_mul, h1, one_mul, sub_self]
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right ha)
  obtain ⟨i, hi⟩ : ∃ i, IsUnit (f i * c i) := by
    by_contra hno
    push Not at hno
    have : ∑ i, f i * c i ∈ maximalIdeal R :=
      Ideal.sum_mem _ fun i _ => (mem_maximalIdeal _).2 (hno i)
    rw [h2] at this
    exact (maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).2 this)
  exact ⟨g i, (g i).2, c i, isUnit_of_mul_isUnit_right hi, hc i⟩

theorem isPartOfRegularSystemOfParameters_of_eq_unit_mul {R : Type*} [CommRing R] [IsLocalRing R] {s : ℕ} {x0 x : Fin s → R} (hx0 : IsPartOfRegularSystemOfParameters x0)
    (u : Fin s → R) (hu : ∀ i, IsUnit (u i)) (hx : ∀ i, x i = u i * x0 i) : IsPartOfRegularSystemOfParameters x := by
  obtain ⟨hm, hli⟩ := hx0
  have hxm : ∀ i, x i ∈ maximalIdeal R := fun i => by rw [hx i]; exact Ideal.mul_mem_left _ _ (hm i)
  refine ⟨hxm, ?_⟩
  let w : Fin s → (ResidueField R)ˣ := fun i => (hu i).unit.map (residue R : R →* ResidueField R)
  have e : (fun i => (maximalIdeal R).toCotangent ⟨x i, hxm i⟩) =
      w • (fun i => (maximalIdeal R).toCotangent ⟨x0 i, hm i⟩) := by
    funext i
    have h1 : (⟨x i, hxm i⟩ : maximalIdeal R) = u i • ⟨x0 i, hm i⟩ := Subtype.ext (by simp [hx i])
    rw [h1, map_smul]
    change u i • (maximalIdeal R).toCotangent ⟨x0 i, hm i⟩ =
      (w i : ResidueField R) • (maximalIdeal R).toCotangent ⟨x0 i, hm i⟩
    simp only [w, Units.coe_map, IsUnit.unit_spec, MonoidHom.coe_coe]
    exact (algebraMap_smul (ResidueField R) (u i) _).symm
  rw [e]
  exact hli.units_smul w

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.HomogeneousRegularity
