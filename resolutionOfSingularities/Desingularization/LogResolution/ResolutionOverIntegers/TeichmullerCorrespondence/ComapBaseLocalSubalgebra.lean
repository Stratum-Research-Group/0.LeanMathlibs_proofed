import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.WeightedHomogeneousPresentation
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPairsWithReduction
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalizationAtPoint
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.AwayCharts
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ValuationSubalgebras
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LaurentChartExtendedIdeal
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K]

theorem exists_isNormalAffineChart_mem_spec {W : PointSpace Λ K} (hW : IsNormalVariety W) {R : Subalgebra Λ K} (hR : R ∈ W) :
    ∃ A : Subalgebra Λ K, IsNormalAffineChart A ∧ R ∈ spec A ∧ spec A ⊆ W := by
  obtain ⟨⟨s, -, -, hc, e⟩, -⟩ := hW
  rw [e] at hR
  obtain ⟨A, hA, hRA⟩ := Set.mem_iUnion₂.1 hR
  exact ⟨A, hc A hA, hRA, by rw [e]; exact Set.subset_biUnion_of_mem hA⟩

theorem isLocalSubalgebra_of_mem {W : PointSpace Λ K} (hW : IsNormalVariety W) {R : Subalgebra Λ K} (hR : R ∈ W) : IsLocalSubalgebra R := by
  obtain ⟨A, -, hRA, -⟩ := exists_isNormalAffineChart_mem_spec hW hR
  exact (NormalAffineChart.mem_spec_iff.1 hRA).1

theorem ideal_subset_of_isCoherentIdeal {W : PointSpace Λ K} (hW : IsNormalVariety W) {J : IdealSheaf Λ K} (hJ : IsCoherentIdeal W J) {R : Subalgebra Λ K}
    (hR : R ∈ W) : J R ⊆ R := by
  obtain ⟨A, hA, hRA, hAW⟩ := exists_isNormalAffineChart_mem_spec hW hR
  obtain ⟨S, -, hS, -, e⟩ := hJ A hA hAW
  rw [e R hRA]
  intro x hx
  change x ∈ Submodule.span R S at hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact NormalAffineChart.le_of_mem_spec hRA (hS hy)
  | zero => exact zero_mem _
  | add a b _ _ ha hb => exact add_mem ha hb
  | smul r a _ ha => rw [Subalgebra.smul_def, smul_eq_mul]; exact mul_mem r.2 ha

theorem eq_of_dominates {W : PointSpace Λ K} (hW : IsNormalVariety W) {R R' S : Subalgebra Λ K}
    (hR : R ∈ W) (hR' : R' ∈ W) (hS : IsLocalSubalgebra S) (h1 : Dominates S R) (h2 : Dominates S R') : R = R' := by
  obtain ⟨O, hO, hOS⟩ := AwayLocalization.exists_isValuationSubalgebra_dominates hS
  exact hW.2 R hR R' hR' O hO (NormalAffineChart.dominates_trans hOS h1) (NormalAffineChart.dominates_trans hOS h2)

theorem mem_spec_of_le {W : PointSpace Λ K} (hW : IsNormalVariety W) {A R : Subalgebra Λ K}
    (hA : spec A ⊆ W) (hR : R ∈ W) (hAR : A ≤ R) : R ∈ spec A := by
  have hL := isLocalSubalgebra_of_mem hW hR
  obtain ⟨R'', ⟨h1, h2⟩, -⟩ := NormalAffineChart.existsUnique_mem_spec_dominates hL hAR
  have := eq_of_dominates hW (hA h1) hR hL h2 (NormalAffineChart.dominates_refl R)
  rw [← this]; exact h1

theorem pullback_subset {X : PointSpace Λ K} {J : IdealSheaf Λ K} (hJ : ∀ R ∈ X, J R ⊆ R) (R : Subalgebra Λ K) :
    pullback X J R ⊆ R := by
  intro x hx
  change x ∈ Submodule.span R _ at hx
  induction hx using Submodule.span_induction with
  | mem y hy => obtain ⟨R0, hR0, hd, hy⟩ := hy; exact hd.1 (hJ R0 hR0 hy)
  | zero => exact zero_mem _
  | add a b _ _ ha hb => exact add_mem ha hb
  | smul r a _ ha => rw [Subalgebra.smul_def, smul_eq_mul]; exact mul_mem r.2 ha

theorem pullback_subset_nonUnitsIn {X : PointSpace Λ K} {J : IdealSheaf Λ K} (hJ : ∀ R ∈ X, J R ⊆ R) {R : Subalgebra Λ K}
    (h1 : (1 : K) ∉ pullback X J R) : pullback X J R ⊆ nonUnitsIn R := by
  intro x hx
  refine ⟨pullback_subset hJ R hx, fun hu => h1 ?_⟩
  have : x⁻¹ * x ∈ pullback X J R := by
    change _ ∈ Submodule.span R _
    change x ∈ Submodule.span R _ at hx
    have := Submodule.smul_mem _ (⟨x⁻¹, hu.2.2⟩ : R) hx
    rwa [Subalgebra.smul_def, smul_eq_mul] at this
  rwa [inv_mul_cancel₀ hu.2.1] at this
end

section
variable {Λ K K' : Type u} [CommRing Λ] [Field K] [Field K'] [Algebra Λ K] [Algebra K K'] [Algebra Λ K']
  [IsScalarTower Λ K K']

theorem mem_comapBase {R' : Subalgebra Λ K'} {x : K} : x ∈ comapBase R' ↔ algebraMap K K' x ∈ R' := Iff.rfl

theorem isUnitIn_comapBase_iff {R' : Subalgebra Λ K'} {x : K} : IsUnitIn (comapBase R') x ↔ IsUnitIn R' (algebraMap K K' x) := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, fun h => h2 (by simpa using h), ?_⟩
    have := (mem_comapBase (R' := R')).1 h3
    rwa [map_inv₀] at this
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, fun h => h2 (by simp [h]), ?_⟩
    show algebraMap K K' x⁻¹ ∈ R'
    rwa [map_inv₀]

theorem isLocalSubalgebra_comapBase {R' : Subalgebra Λ K'} (h : IsLocalSubalgebra R') : IsLocalSubalgebra (comapBase (K := K) R') := by
  intro x hx
  rcases h _ hx with h1 | h1
  · exact Or.inl (isUnitIn_comapBase_iff.2 h1)
  · exact Or.inr (isUnitIn_comapBase_iff.2 (by rwa [map_sub, map_one]))

theorem algebraMap_mem_nonUnitsIn_of_mem_comapBase {R' : Subalgebra Λ K'} {x : K} (h : x ∈ nonUnitsIn (comapBase R')) :
    algebraMap K K' x ∈ nonUnitsIn R' :=
  ⟨h.1, fun hu => h.2 (isUnitIn_comapBase_iff.2 hu)⟩

variable [FaithfulSMul Λ K] [FaithfulSMul Λ K']

theorem one_not_mem_pullToExtension {X : PointSpace Λ K} (hX : IsNormalVariety X) {J : IdealSheaf Λ K}
    {R : Subalgebra Λ K} (hR : R ∈ X) {R' : Subalgebra Λ K'} (hR' : IsLocalSubalgebra R') (hd : Dominates (comapBase R') R)
    (hJn : J R ⊆ nonUnitsIn R) : (1 : K') ∉ pullToExtension X J R' := by
  have hsub : (algebraMap K K') '' {f | ∃ R1 ∈ X, Dominates (comapBase R') R1 ∧ f ∈ J R1} ⊆ nonUnitsIn R' := by
    rintro _ ⟨f, ⟨R1, hR1, hd1, hf⟩, rfl⟩
    have e : R1 = R := eq_of_dominates hX hR1 hR (isLocalSubalgebra_comapBase hR') hd1 hd
    subst e
    exact algebraMap_mem_nonUnitsIn_of_mem_comapBase (hd.2 (hJn hf))
  intro h1
  have h2 : (1 : K') ∈ spanIn R' (nonUnitsIn R') := Submodule.span_mono hsub h1
  rw [NormalAffineChart.spanIn_nonUnitsIn_eq hR'] at h2
  exact h2.2 ⟨one_mem _, one_ne_zero, by simp⟩

theorem one_mem_pullToExtension {X : PointSpace Λ K} {J : IdealSheaf Λ K} {R : Subalgebra Λ K} (hR : R ∈ X) {R' : Subalgebra Λ K'}
    (hd : Dominates (comapBase R') R) (h1 : (1 : K) ∈ J R) : (1 : K') ∈ pullToExtension X J R' :=
  Submodule.subset_span ⟨1, ⟨R, hR, hd, h1⟩, map_one _⟩
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LaurentChartExtendedIdeal
