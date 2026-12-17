import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.SpecAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ProductSpanOverNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.PrimeElementIn
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.BoundaryEquationNonUnits
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.CompositeValuationRing
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SncCoordinateDrop Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.CompositeValuationRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.RestrictResidueMap

section
variable {k K : Type u} [CommRing k] [IsNoetherianRing k] [Field K] [Algebra k K]

theorem exists_isNormalAffineChart_of_mem {X : PointSpace k K} (hX : IsNormalVariety X) {R0 : Subalgebra k K} (h : R0 ∈ X) :
    ∃ A, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A ∧ R0 ∈ spec A ∧ spec A ⊆ X := by
  obtain ⟨⟨s, -, -, hch, hXe⟩, -⟩ := hX
  rw [hXe] at h ⊢
  obtain ⟨A, hAs, hRA⟩ := Set.mem_iUnion₂.1 h
  exact ⟨A, hch A hAs, hRA, Set.subset_biUnion_of_mem hAs⟩

theorem le_of_mem_spec {A R : Subalgebra k K} (h : R ∈ spec A) : A ≤ R :=
  ((Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.specAxioms_of_isNoetherianRing k).spec_iff.1 h).2.1

theorem isLocalSubalgebra_of_mem {X : PointSpace k K} (hX : IsNormalVariety X) {R0 : Subalgebra k K} (h : R0 ∈ X) : IsLocalSubalgebra R0 := by
  obtain ⟨A, -, hRA, -⟩ := exists_isNormalAffineChart_of_mem hX h
  exact ((Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.specAxioms_of_isNoetherianRing k).spec_iff.1 hRA).1

theorem spanIn_boundaryIdealWithDivisors_subset_nonUnitsIn {m : ℕ} {π : IdealSheaf k K} {D : Fin m → Set (Subalgebra k K)} {R O : Subalgebra k K} (hRO : R ≤ O)
    (hval : IsValuationSubalgebra O) {i : Fin m} (hO : O ∈ D i) (hπR : π R ⊆ R) :
    spanIn R (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors π D R) ⊆ nonUnitsIn O := by
  have hG : {f | ∃ a ∈ π R, ∃ b ∈ Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.allDivisorsIdeal D R, f = a * b} ⊆ nonUnitsIn O := by
    rintro f ⟨a, ha, b, hb, rfl⟩
    have hbO : b ∈ nonUnitsIn O := hb.2 O (Set.mem_iUnion.2 ⟨i, hO⟩) hRO
    rw [mul_comm]
    exact AdmissibleIdealPullback.mul_mem_nonUnitsIn hbO (hRO (hπR ha))
  have h1 : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors π D R ⊆ nonUnitsIn O := AdmissibleIdealPullback.spanIn_subset_nonUnitsIn hRO hval hG
  exact AdmissibleIdealPullback.spanIn_subset_nonUnitsIn hRO hval h1

theorem exists_boundaryEquation_center_of_le [FaithfulSMul k K] {W : PointSpace k K} (hW : IsNormalVariety W) {R : Subalgebra k K} (hRW : R ∈ W)
    {πR : Set K} (C : LogCoordinates R πR) (hS : IsPositiveOrthant C) {O : Subalgebra k K} (hOW : O ∈ W) (hval : IsValuationSubalgebra O)
    [IsNoetherianRing O] (hRO : R ≤ O) (hπ : spanIn R πR ⊆ nonUnitsIn O) :
    ∃ l, C.boundaryEquation l ∈ nonUnitsIn O ∧ (∀ z ∈ R, z ∈ nonUnitsIn O ↔ z ∈ spanIn R {C.boundaryEquation l}) ∧
      ∀ t ∈ O, ∃ s ∈ R, IsUnitIn O s ∧ s * t ∈ R := by
  obtain ⟨A, hA, hRA, hAW⟩ := exists_isNormalAffineChart_of_mem hW hRW
  have hpt : IsChartPoint R := ⟨A, hA, hRA⟩
  have hAR := le_of_mem_spec hRA
  have hcen := exists_isUnitIn_mul_mem_of_mem_spec (mem_spec_of_isValuationSubalgebra hW hAW hOW hval (hAR.trans hRO)) hAR
  obtain ⟨l, hl⟩ := AdmissibleIdealPullback.exists_boundaryEquation_mem_nonUnitsIn hRO C hS hπ
  have hx0 : C.boundaryEquation l ≠ 0 := by
    show (C.e l : K) ≠ 0
    exact Units.ne_zero _
  refine ⟨l, hl, fun z hz => ⟨fun hzO => mem_spanIn_singleton_of_mem_nonUnitsIn hRO hval hcen hl hx0 (isPrimeElementIn_boundaryEquation hpt C hS l)
    (boundaryEquation_mem_nonUnitsIn hpt C hS l) hz hzO, fun hzx => AdmissibleIdealPullback.spanIn_subset_nonUnitsIn hRO hval (Set.singleton_subset_iff.2 hl) hzx⟩, hcen⟩

theorem le_center_of_dominates {A R c V : Subalgebra k K} (hRA : R ∈ spec A) (hcA : c ∈ spec A) (hRV : R ≤ V)
    (hd : Dominates V c) : R ≤ c := by
  have hl := ((Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.specAxioms_of_isNoetherianRing k).spec_iff.1 hRA).2
  have hAc := le_of_mem_spec hcA
  intro t ht
  obtain ⟨a, ha, b, hb, hu, rfl⟩ := hl.2 t ht
  have hbu : IsUnitIn c b := by
    by_contra hn
    exact (hd.2 ⟨hAc hb, hn⟩).2 ⟨hRV hu.1, hu.2.1, hRV hu.2.2⟩
  rw [div_eq_mul_inv]
  exact c.mul_mem (hAc ha) hbu.2.2

end

section
variable {k K KH : Type u} [CommRing k] [Field K] [Algebra k K] [Field KH] [Algebra k KH]
variable {O : Subalgebra k K} {ρ : O →ₐ[k] KH}

theorem isUnitIn_sub_one_of_isUnitIn_one_sub {R : Subalgebra k K} {x : K} (h : IsUnitIn R (1 - x)) : IsUnitIn R (x - 1) := by
  refine ⟨R.sub_mem ?_ R.one_mem, fun h0 => h.2.1 (by rw [← neg_sub, h0, neg_zero]), ?_⟩
  · have := R.sub_mem R.one_mem h.1
    simpa using this
  · rw [← neg_sub, inv_neg]
    exact R.neg_mem h.2.2

theorem dominates_compositeValuationRing (hres : IsResidueMap O ρ) {R' : Subalgebra k K} (hR'O : R' ≤ O) (hloc : IsLocalSubalgebra R') :
    Dominates (compositeValuationRing O ρ (residueSubalgebra O ρ R')) R' := by
  refine ⟨le_compositeValuationRing hR'O le_rfl, fun z hz => ⟨le_compositeValuationRing hR'O le_rfl hz.1, fun hu => hz.2 ?_⟩⟩
  obtain ⟨⟨hzO, -⟩, hz0, ⟨hziO, hzi⟩⟩ := hu
  obtain ⟨w, hw, hwe⟩ := mem_residueSubalgebra_iff.1 hzi
  have hzR := hz.1
  have hkey : ρ (⟨z, hzO⟩ * w) = 1 := by
    rw [map_mul, hwe, ← map_mul]
    have : (⟨z, hzO⟩ * ⟨z⁻¹, hziO⟩ : O) = 1 := Subtype.ext (by simp [hz0])
    rw [this, map_one]
  have hnu : ¬ IsUnitIn O ((⟨z, hzO⟩ * w - 1 : O) : K) :=
    (hres.2 (⟨z, hzO⟩ * w - 1)).1 (by rw [map_sub, hkey, map_one, sub_self])
  have hcoe : ((⟨z, hzO⟩ * w - 1 : O) : K) = z * (w : K) - 1 := by simp
  rw [hcoe] at hnu
  rcases hloc (z * w) (R'.mul_mem hzR hw) with h1 | h1
  · rw [mul_comm] at h1
    exact isUnitIn_of_isUnitIn_mul hw hzR h1
  · exact absurd (isUnitIn_sub_one_of_isUnitIn_one_sub ⟨hR'O h1.1, h1.2.1, hR'O h1.2.2⟩) hnu

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.RestrictResidueMap
