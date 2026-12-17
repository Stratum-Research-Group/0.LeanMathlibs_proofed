import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FunctionFieldModels.ChartSpectrum
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FunctionFieldModels.SeparatedValuativeCriterion
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
universe u
namespace VarietyCharts

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : FunctionFieldModel S k K)

theorem isFractionRing_stalkSubalgebra {x : S} {U : S.Opens} (hU : IsAffineOpen U) (hx : x ∈ U) :
    IsFractionRing (M.stalkSubalgebra x) K := by
  have hF := isFractionSubalgebra_chart M hU (genericPoint_mem hx)
  have hle := chart_le_stalkSubalgebra M U x hx
  have : FaithfulSMul (M.stalkSubalgebra x) K :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 Subtype.val_injective
  refine IsFractionRing.of_field (M.stalkSubalgebra x) K ?_
  intro z
  obtain ⟨a, ha, b, hb, -, rfl⟩ := hF z
  exact ⟨⟨a, hle ha⟩, ⟨b, hle hb⟩, rfl⟩

theorem mem_chart_of_isIntegral (hB : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.SubalgebraSpecProperties k) (hN : ∀ x, IsIntegrallyClosed (M.stalkSubalgebra x)) {U : S.Opens}
    (hU : IsAffineOpen U) (h : genericPoint S ∈ U) (z : K) (hz : IsIntegral (chart M U h) z) : z ∈ chart M U h := by
  rw [hB.mem_local]
  intro R hR
  obtain ⟨x, hx, rfl⟩ := exists_eq_stalkSubalgebra_of_mem_spec_chart M hB hU h R hR
  have hle : chart M U h ≤ M.stalkSubalgebra x := chart_le_stalkSubalgebra M U x hx
  have hz' : IsIntegral (M.stalkSubalgebra x) z :=
    hB.normal_val.2 (fun O hO hO' => hB.normal_val.1 hz O hO (hle.trans hO'))
  have := isFractionRing_stalkSubalgebra M hU hx
  obtain ⟨w, hw⟩ := (IsIntegrallyClosed.isIntegral_iff (R := M.stalkSubalgebra x) (K := K)).1 hz'
  rw [← hw]
  exact w.2

noncomputable def algebraMapSections (U : S.Opens) : k →+* Γ(S, U) :=
  (M.s.appLE ⊤ U (by simp)).hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom

theorem sectionsToField_algebraMapSections (U : S.Opens) (h : genericPoint S ∈ U) (c : k) : sectionsToField M U h (algebraMapSections M U c) = algebraMap k K c := by
  rw [← M.kcomp c]
  simp only [algebraMapSections, sectionsToField, RingHom.comp_apply, Scheme.Hom.appLE]
  rw [CommRingCat.comp_apply, TopCat.Presheaf.germ_res_apply]
  rfl

theorem chart_fg {U : S.Opens} (hU : IsAffineOpen U) (h : genericPoint S ∈ U) : (chart M U h).FG := by
  have H := HasRingHomProperty.appLE (P := @LocallyOfFiniteType) M.s M.ft ⟨⊤, isAffineOpen_top _⟩ ⟨U, hU⟩ (by simp)
  have hft : (algebraMapSections M U).FiniteType :=
    RingHom.FiniteType.comp H (RingHom.FiniteType.of_surjective _
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of k)).inv).2)
  let _ : Algebra k Γ(S, U) := (algebraMapSections M U).toAlgebra
  have : Algebra.FiniteType k Γ(S, U) := hft
  let ψk : Γ(S, U) →ₐ[k] K := { sectionsToField M U h with commutes' := sectionsToField_algebraMapSections M U h }
  have hA : chart M U h = ψk.range := by
    ext z; exact Iff.rfl
  rw [hA, ← Algebra.map_top]
  exact Algebra.FiniteType.out.map ψk

theorem isAffineChart_chart (hB : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.SubalgebraSpecProperties k) (hN : ∀ x, IsIntegrallyClosed (M.stalkSubalgebra x)) {U : S.Opens}
    (hU : IsAffineOpen U) (h : genericPoint S ∈ U) : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsAffineChart (chart M U h) :=
  ⟨chart_fg M hU h, isFractionSubalgebra_chart M hU h, mem_chart_of_isIntegral M hB hN hU h⟩

theorem exists_isAffineOpen_mem (x : S) : ∃ U : S.Opens, IsAffineOpen U ∧ x ∈ U := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  exact ⟨U, hU, hxU⟩

noncomputable def affineOpenAround (x : S) : S.Opens := (exists_isAffineOpen_mem x).choose
theorem isAffineOpen_affineOpenAround (x : S) : IsAffineOpen (affineOpenAround x) := (exists_isAffineOpen_mem x).choose_spec.1
theorem mem_affineOpenAround (x : S) : x ∈ affineOpenAround x := (exists_isAffineOpen_mem x).choose_spec.2
end VarietyCharts

theorem isVarietyOfIntegrallyClosedStalks (k : Type u) [Field k] (hB : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.SubalgebraSpecProperties k) : IsVarietyOfIntegrallyClosedStalks k := by
  intro K _ _ S _ M hN
  have := M.qc
  have : CompactSpace S := QuasiCompact.compactSpace_of_compactSpace M.s
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x : S => ((VarietyCharts.affineOpenAround x : S.Opens) : Set S))
    (fun x => (VarietyCharts.affineOpenAround x).isOpen) (fun y _ => Set.mem_iUnion.2 ⟨y, VarietyCharts.mem_affineOpenAround y⟩)
  refine ⟨⟨(fun x => VarietyCharts.chart M (VarietyCharts.affineOpenAround x) (VarietyCharts.genericPoint_mem (VarietyCharts.mem_affineOpenAround x))) '' (t : Set S),
    t.finite_toSet.image _, ?_, ?_, ?_⟩, ?_⟩
  · obtain ⟨x⟩ := (inferInstance : Nonempty S)
    obtain ⟨i, hi, -⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ x))
    exact ⟨_, i, hi, rfl⟩
  · rintro _ ⟨x, -, rfl⟩
    exact VarietyCharts.isAffineChart_chart M hB hN (VarietyCharts.isAffineOpen_affineOpenAround x) _
  · ext R
    constructor
    · rintro ⟨y, rfl⟩
      obtain ⟨i, hi, hyi⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ y))
      exact Set.mem_iUnion₂.2 ⟨_, ⟨i, hi, rfl⟩, VarietyCharts.stalkSubalgebra_mem_spec_chart M hB (VarietyCharts.isAffineOpen_affineOpenAround i) y hyi⟩
    · intro hR
      obtain ⟨_, ⟨i, hi, rfl⟩, hR⟩ := Set.mem_iUnion₂.1 hR
      obtain ⟨y, -, rfl⟩ := VarietyCharts.exists_eq_stalkSubalgebra_of_mem_spec_chart M hB (VarietyCharts.isAffineOpen_affineOpenAround i) _ R hR
      exact ⟨y, rfl⟩
  · rintro R ⟨x, rfl⟩ R' ⟨y, rfl⟩ O hO h1 h2
    rw [eq_of_valuationRing_dominates k K S M x y O hO h1 h2]
end Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels
