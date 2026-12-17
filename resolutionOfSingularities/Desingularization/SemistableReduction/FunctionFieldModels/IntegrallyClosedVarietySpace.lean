import Desingularization.SemistableReduction.FunctionFieldModels.ChartSubalgebraSpectrum
import Desingularization.SemistableReduction.FunctionFieldModels.ValuativeSeparatedness
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.SemistableReduction.SchemeModels
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels
universe u
namespace AffineCharts

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : FunctionFieldModel S k K)

theorem isFractionRing_stalkSubalgebra {x : S} {U : S.Opens} (hU : IsAffineOpen U) (hx : x ∈ U) :
    IsFractionRing (M.stalkSubalgebra x) K := by
  have hF := spansFractionField_chartSubalgebra M hU (genericPoint_mem hx)
  have hle := chartSubalgebra_le_stalkSubalgebra M U x hx
  have : FaithfulSMul (M.stalkSubalgebra x) K :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 Subtype.val_injective
  refine IsFractionRing.of_field (M.stalkSubalgebra x) K ?_
  intro z
  obtain ⟨a, ha, b, hb, -, rfl⟩ := hF z
  exact ⟨⟨a, hle ha⟩, ⟨b, hle hb⟩, rfl⟩

theorem mem_chartSubalgebra_of_isIntegral (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) (hN : ∀ x, IsIntegrallyClosed (M.stalkSubalgebra x)) {U : S.Opens}
    (hU : IsAffineOpen U) (h : genericPoint S ∈ U) (z : K) (hz : IsIntegral (chartSubalgebra M U h) z) : z ∈ chartSubalgebra M U h := by
  rw [hB.mem_local]
  intro R hR
  obtain ⟨x, hx, rfl⟩ := exists_eq_stalkSubalgebra_of_mem_spec M hB hU h R hR
  have hle : chartSubalgebra M U h ≤ M.stalkSubalgebra x := chartSubalgebra_le_stalkSubalgebra M U x hx
  have hz' : IsIntegral (M.stalkSubalgebra x) z :=
    hB.normal_val.2 (fun O hO hO' => hB.normal_val.1 hz O hO (hle.trans hO'))
  have := isFractionRing_stalkSubalgebra M hU hx
  obtain ⟨w, hw⟩ := (IsIntegrallyClosed.isIntegral_iff (R := M.stalkSubalgebra x) (K := K)).1 hz'
  rw [← hw]
  exact w.2

noncomputable def baseFieldToSections (U : S.Opens) : k →+* Γ(S, U) :=
  (M.s.appLE ⊤ U (by simp)).hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom

theorem sectionsToField_baseFieldToSections (U : S.Opens) (h : genericPoint S ∈ U) (c : k) : sectionsToField M U h (baseFieldToSections M U c) = algebraMap k K c := by
  rw [← M.kcomp c]
  simp only [baseFieldToSections, sectionsToField, RingHom.comp_apply, Scheme.Hom.appLE]
  rw [CommRingCat.comp_apply, TopCat.Presheaf.germ_res_apply]
  rfl

theorem fg_chartSubalgebra {U : S.Opens} (hU : IsAffineOpen U) (h : genericPoint S ∈ U) : (chartSubalgebra M U h).FG := by
  have H := HasRingHomProperty.appLE (P := @LocallyOfFiniteType) M.s M.ft ⟨⊤, isAffineOpen_top _⟩ ⟨U, hU⟩ (by simp)
  have hft : (baseFieldToSections M U).FiniteType :=
    RingHom.FiniteType.comp H (RingHom.FiniteType.of_surjective _
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of k)).inv).2)
  let _ : Algebra k Γ(S, U) := (baseFieldToSections M U).toAlgebra
  have : Algebra.FiniteType k Γ(S, U) := hft
  let ψk : Γ(S, U) →ₐ[k] K := { sectionsToField M U h with commutes' := sectionsToField_baseFieldToSections M U h }
  have hA : chartSubalgebra M U h = ψk.range := by
    ext z; exact Iff.rfl
  rw [hA, ← Algebra.map_top]
  exact Algebra.FiniteType.out.map ψk

theorem isChart_chartSubalgebra (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) (hN : ∀ x, IsIntegrallyClosed (M.stalkSubalgebra x)) {U : S.Opens}
    (hU : IsAffineOpen U) (h : genericPoint S ∈ U) : Desingularization.LogRegularModels.IsAffineChart (chartSubalgebra M U h) :=
  ⟨fg_chartSubalgebra M hU h, spansFractionField_chartSubalgebra M hU h, mem_chartSubalgebra_of_isIntegral M hB hN hU h⟩

theorem exists_isAffineOpen_mem (x : S) : ∃ U : S.Opens, IsAffineOpen U ∧ x ∈ U := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  exact ⟨U, hU, hxU⟩

noncomputable def affineOpenNhd (x : S) : S.Opens := (exists_isAffineOpen_mem x).choose
theorem isAffineOpen_affineOpenNhd (x : S) : IsAffineOpen (affineOpenNhd x) := (exists_isAffineOpen_mem x).choose_spec.1
theorem mem_affineOpenNhd (x : S) : x ∈ affineOpenNhd x := (exists_isAffineOpen_mem x).choose_spec.2
end AffineCharts

theorem isVarietySpaceOfIntegrallyClosed_of_subalgebraSpectrumProperties (k : Type u) [Field k] (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) : IsVarietySpaceOfIntegrallyClosed k := by
  intro K _ _ S _ M hN
  have := M.qc
  have : CompactSpace S := QuasiCompact.compactSpace_of_compactSpace M.s
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x : S => ((AffineCharts.affineOpenNhd x : S.Opens) : Set S))
    (fun x => (AffineCharts.affineOpenNhd x).isOpen) (fun y _ => Set.mem_iUnion.2 ⟨y, AffineCharts.mem_affineOpenNhd y⟩)
  refine ⟨⟨(fun x => AffineCharts.chartSubalgebra M (AffineCharts.affineOpenNhd x) (AffineCharts.genericPoint_mem (AffineCharts.mem_affineOpenNhd x))) '' (t : Set S),
    t.finite_toSet.image _, ?_, ?_, ?_⟩, ?_⟩
  · obtain ⟨x⟩ := (inferInstance : Nonempty S)
    obtain ⟨i, hi, -⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ x))
    exact ⟨_, i, hi, rfl⟩
  · rintro _ ⟨x, -, rfl⟩
    exact AffineCharts.isChart_chartSubalgebra M hB hN (AffineCharts.isAffineOpen_affineOpenNhd x) _
  · ext R
    constructor
    · rintro ⟨y, rfl⟩
      obtain ⟨i, hi, hyi⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ y))
      exact Set.mem_iUnion₂.2 ⟨_, ⟨i, hi, rfl⟩, AffineCharts.stalkSubalgebra_mem_spec_chartSubalgebra M hB (AffineCharts.isAffineOpen_affineOpenNhd i) y hyi⟩
    · intro hR
      obtain ⟨_, ⟨i, hi, rfl⟩, hR⟩ := Set.mem_iUnion₂.1 hR
      obtain ⟨y, -, rfl⟩ := AffineCharts.exists_eq_stalkSubalgebra_of_mem_spec M hB (AffineCharts.isAffineOpen_affineOpenNhd i) _ R hR
      exact ⟨y, rfl⟩
  · rintro R ⟨x, rfl⟩ R' ⟨y, rfl⟩ O hO h1 h2
    rw [eq_of_dominated_by_valuationRing k K S M x y O hO h1 h2]
end Desingularization.SemistableReduction.SchemeModels
