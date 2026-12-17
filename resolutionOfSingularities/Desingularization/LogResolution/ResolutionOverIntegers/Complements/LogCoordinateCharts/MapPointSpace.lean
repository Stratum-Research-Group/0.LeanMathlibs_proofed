import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.MapSubalgebraLocalProperties
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.SubalgebraTransport
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] (φ : K ≃ₐ[k] K')

def mapPointSpace (W : PointSpace k K) : PointSpace k K' := {R | mapSubalgebra φ.symm R ∈ W}

def mapIdealSheaf (J : IdealSheaf k K) : IdealSheaf k K' := fun R => (φ : K → K') '' J (mapSubalgebra φ.symm R)

theorem mapSubalgebra_mem_mapPointSpace_iff {W : PointSpace k K} {R : Subalgebra k K} : mapSubalgebra φ R ∈ mapPointSpace φ W ↔ R ∈ W := by
  unfold mapPointSpace; rw [Set.mem_ofPred_eq, mapSubalgebra_symm_mapSubalgebra]

theorem mapIdealSheaf_mapSubalgebra (J : IdealSheaf k K) (R : Subalgebra k K) : mapIdealSheaf φ J (mapSubalgebra φ R) = (φ : K → K') '' J R := by
  unfold mapIdealSheaf; rw [mapSubalgebra_symm_mapSubalgebra]

theorem mapSubalgebra_adjoin_div (R : Subalgebra k K) (S : Set K) (j : K) :
    mapSubalgebra φ (Algebra.adjoin k ((R : Set K) ∪ (fun f => f / j) '' S)) =
      Algebra.adjoin k ((mapSubalgebra φ R : Set K') ∪ (fun f => f / φ j) '' ((φ : K → K') '' S)) := by
  unfold mapSubalgebra
  rw [AlgHom.map_adjoin, Set.image_union, Subalgebra.coe_map, Set.image_image, Set.image_image]
  congr 3
  funext f
  simp [map_div₀]

variable [FaithfulSMul k K] [FaithfulSMul k K']

theorem mapSubalgebra_mem_spec_mapSubalgebra_iff (hB : ChartAxioms k) {A R : Subalgebra k K} : mapSubalgebra φ R ∈ spec (mapSubalgebra φ A) ↔ R ∈ spec A := by
  rw [hB.spec_iff, hB.spec_iff, isLocalSubalgebra_mapSubalgebra_iff, isLocalizationOf_mapSubalgebra_iff]

theorem mem_spec_mapSubalgebra_iff (hB : ChartAxioms k) {A : Subalgebra k K} {R' : Subalgebra k K'} :
    R' ∈ spec (mapSubalgebra φ A) ↔ mapSubalgebra φ.symm R' ∈ spec A := by
  conv_lhs => rw [← mapSubalgebra_mapSubalgebra_symm φ R']
  exact mapSubalgebra_mem_spec_mapSubalgebra_iff φ hB

theorem isIntegral_mapSubalgebra_apply_iff (hB : ChartAxioms k) {A : Subalgebra k K} {x : K} : IsIntegral (mapSubalgebra φ A) (φ x) ↔ IsIntegral A x := by
  rw [hB.normal_val, hB.normal_val]
  constructor
  · intro h O hO hAO
    exact (apply_mem_mapSubalgebra_iff φ).1 (h (mapSubalgebra φ O) ((isValuationSubalgebra_mapSubalgebra_iff φ).2 hO) ((mapSubalgebra_le_mapSubalgebra_iff φ).2 hAO))
  · intro h O hO hAO
    have hle : A ≤ mapSubalgebra φ.symm O := by rw [← mapSubalgebra_le_mapSubalgebra_iff φ, mapSubalgebra_mapSubalgebra_symm]; exact hAO
    have := h (mapSubalgebra φ.symm O) ((isValuationSubalgebra_mapSubalgebra_iff φ.symm).2 hO) hle
    rw [mem_mapSubalgebra_iff] at this; simpa using this

theorem mapSubalgebra_normalization (hB : ChartAxioms k) (A : Subalgebra k K) : mapSubalgebra φ (normalization A) = normalization (mapSubalgebra φ A) := by
  unfold Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization mapSubalgebra
  rw [AlgHom.map_adjoin]
  congr 1; ext y
  constructor
  · rintro ⟨x, hx, rfl⟩; exact (isIntegral_mapSubalgebra_apply_iff φ hB).2 hx
  · intro hy
    have hy' : IsIntegral (mapSubalgebra φ A) (φ (φ.symm y)) := by rw [AlgEquiv.apply_symm_apply]; exact hy
    exact ⟨φ.symm y, (isIntegral_mapSubalgebra_apply_iff φ hB).1 hy', by simp⟩

theorem isNormalAffineChart_mapSubalgebra (hB : ChartAxioms k) {A : Subalgebra k K} (h : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A) : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart (mapSubalgebra φ A) := by
  obtain ⟨hfg, hfr, hic⟩ := h
  refine ⟨hfg.map _, fun x => ?_, fun x hx => ?_⟩
  · obtain ⟨a, ha, b, hb, hb0, he⟩ := hfr (φ.symm x)
    refine ⟨φ a, (apply_mem_mapSubalgebra_iff φ).2 ha, φ b, (apply_mem_mapSubalgebra_iff φ).2 hb, (map_ne_zero φ).2 hb0, ?_⟩
    rw [← map_div₀, ← he]; simp
  · have : IsIntegral (mapSubalgebra φ A) (φ (φ.symm x)) := by simpa using hx
    exact (mem_mapSubalgebra_iff φ).2 (hic _ ((isIntegral_mapSubalgebra_apply_iff φ hB).1 this))

theorem mapSubalgebra_mem_normalizedBlowup (hB : ChartAxioms k) {W : PointSpace k K} {J : IdealSheaf k K} {R' : Subalgebra k K} (h : R' ∈ normalizedBlowup W J) :
    mapSubalgebra φ R' ∈ normalizedBlowup (mapPointSpace φ W) (mapIdealSheaf φ J) := by
  obtain ⟨R, hR, j, hj, hj0, A, hA, hR'A, hd⟩ := h
  refine ⟨mapSubalgebra φ R, (mapSubalgebra_mem_mapPointSpace_iff φ).2 hR, φ j, ?_, (map_ne_zero φ).2 hj0, mapSubalgebra φ A, ?_, (mapSubalgebra_mem_spec_mapSubalgebra_iff φ hB).2 hR'A,
    (dominates_mapSubalgebra_iff φ).2 hd⟩
  · rw [mapIdealSheaf_mapSubalgebra]; exact ⟨j, hj, rfl⟩
  · rw [hA, mapSubalgebra_normalization φ hB, mapSubalgebra_adjoin_div, mapIdealSheaf_mapSubalgebra]

end
end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.SubalgebraTransport
