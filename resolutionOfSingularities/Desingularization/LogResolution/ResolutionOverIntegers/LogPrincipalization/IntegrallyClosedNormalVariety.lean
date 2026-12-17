import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.ChartOfOpen
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.VarietyValuativeSeparation
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.NormalAffineCharts
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u
namespace VarietyCharts

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] {S : Scheme.{u}} [IsIntegral S] (M : FunctionFieldModel S k K)

theorem isFractionRing_point {x : S} {U : S.Opens} (hU : IsAffineOpen U) (hx : x ∈ U) :
    IsFractionRing (M.point x) K := by
  have hF := isFractionField_chartOfOpen M hU (genericPoint_mem hx)
  have hle := chartOfOpen_le_point M U x hx
  have : FaithfulSMul (M.point x) K :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 Subtype.val_injective
  refine IsFractionRing.of_field (M.point x) K ?_
  intro z
  obtain ⟨a, ha, b, hb, -, rfl⟩ := hF z
  exact ⟨⟨a, hle ha⟩, ⟨b, hle hb⟩, rfl⟩

theorem mem_chartOfOpen_of_isIntegral (hN : ∀ x, IsIntegrallyClosed (M.point x)) {U : S.Opens}
    (hU : IsAffineOpen U) (h : genericPoint S ∈ U) (z : K) (hz : IsIntegral (chartOfOpen M U h) z) : z ∈ chartOfOpen M U h := by
  rw [NormalAffineChart.mem_iff_forall_mem_spec]
  intro R hR
  obtain ⟨x, hx, rfl⟩ := exists_mem_eq_point_of_mem_spec M hU h R hR
  have hle : chartOfOpen M U h ≤ M.point x := chartOfOpen_le_point M U x hx
  have hz' : IsIntegral (M.point x) z :=
    AwayLocalization.isIntegral_iff_forall_isValuationSubalgebra.2 (fun O hO hO' => AwayLocalization.isIntegral_iff_forall_isValuationSubalgebra.1 hz O hO (hle.trans hO'))
  have := isFractionRing_point M hU hx
  obtain ⟨w, hw⟩ := (IsIntegrallyClosed.isIntegral_iff (R := M.point x) (K := K)).1 hz'
  rw [← hw]
  exact w.2

noncomputable def baseToSections (U : S.Opens) : k →+* Γ(S, U) :=
  (M.s.appLE ⊤ U (by simp)).hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom

theorem sectionsToField_baseToSections (U : S.Opens) (h : genericPoint S ∈ U) (c : k) : sectionsToField M U h (baseToSections M U c) = algebraMap k K c := by
  rw [← M.kcomp c]
  simp only [baseToSections, sectionsToField, RingHom.comp_apply, Scheme.Hom.appLE]
  rw [CommRingCat.comp_apply, TopCat.Presheaf.germ_res_apply]
  rfl

theorem fg_chartOfOpen {U : S.Opens} (hU : IsAffineOpen U) (h : genericPoint S ∈ U) : (chartOfOpen M U h).FG := by
  have H := HasRingHomProperty.appLE (P := @LocallyOfFiniteType) M.s M.ft ⟨⊤, isAffineOpen_top _⟩ ⟨U, hU⟩ (by simp)
  have hft : (baseToSections M U).FiniteType :=
    RingHom.FiniteType.comp H (RingHom.FiniteType.of_surjective _
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of k)).inv).2)
  let _ : Algebra k Γ(S, U) := (baseToSections M U).toAlgebra
  have : Algebra.FiniteType k Γ(S, U) := hft
  let ψk : Γ(S, U) →ₐ[k] K := { sectionsToField M U h with commutes' := sectionsToField_baseToSections M U h }
  have hA : chartOfOpen M U h = ψk.range := by
    ext z; exact Iff.rfl
  rw [hA, ← Algebra.map_top]
  exact Algebra.FiniteType.out.map ψk

theorem isNormalAffineChart_chartOfOpen (hN : ∀ x, IsIntegrallyClosed (M.point x)) {U : S.Opens}
    (hU : IsAffineOpen U) (h : genericPoint S ∈ U) : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart (chartOfOpen M U h) :=
  ⟨fg_chartOfOpen M hU h, isFractionField_chartOfOpen M hU h, mem_chartOfOpen_of_isIntegral M hN hU h⟩

theorem exists_isAffineOpen_mem (x : S) : ∃ U : S.Opens, IsAffineOpen U ∧ x ∈ U := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  exact ⟨U, hU, hxU⟩

noncomputable def affineOpenAround (x : S) : S.Opens := (exists_isAffineOpen_mem x).choose
theorem isAffineOpen_affineOpenAround (x : S) : IsAffineOpen (affineOpenAround x) := (exists_isAffineOpen_mem x).choose_spec.1
theorem mem_affineOpenAround (x : S) : x ∈ affineOpenAround x := (exists_isAffineOpen_mem x).choose_spec.2
end VarietyCharts

theorem isNormalVarietyOfIntegrallyClosed (k : Type u) [CommRing k] : IsNormalVarietyOfIntegrallyClosed k := by
  intro K _ _ _ S _ M hN
  have := M.qc
  have : CompactSpace S := QuasiCompact.compactSpace_of_compactSpace M.s
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x : S => ((VarietyCharts.affineOpenAround x : S.Opens) : Set S))
    (fun x => (VarietyCharts.affineOpenAround x).isOpen) (fun y _ => Set.mem_iUnion.2 ⟨y, VarietyCharts.mem_affineOpenAround y⟩)
  refine ⟨⟨(fun x => VarietyCharts.chartOfOpen M (VarietyCharts.affineOpenAround x) (VarietyCharts.genericPoint_mem (VarietyCharts.mem_affineOpenAround x))) '' (t : Set S),
    t.finite_toSet.image _, ?_, ?_, ?_⟩, ?_⟩
  · obtain ⟨x⟩ := (inferInstance : Nonempty S)
    obtain ⟨i, hi, -⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ x))
    exact ⟨_, i, hi, rfl⟩
  · rintro _ ⟨x, -, rfl⟩
    exact VarietyCharts.isNormalAffineChart_chartOfOpen M hN (VarietyCharts.isAffineOpen_affineOpenAround x) _
  · ext R
    constructor
    · rintro ⟨y, rfl⟩
      obtain ⟨i, hi, hyi⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ y))
      exact Set.mem_iUnion₂.2 ⟨_, ⟨i, hi, rfl⟩, VarietyCharts.point_mem_spec_chartOfOpen M (VarietyCharts.isAffineOpen_affineOpenAround i) y hyi⟩
    · intro hR
      obtain ⟨_, ⟨i, hi, rfl⟩, hR⟩ := Set.mem_iUnion₂.1 hR
      obtain ⟨y, -, rfl⟩ := VarietyCharts.exists_mem_eq_point_of_mem_spec M (VarietyCharts.isAffineOpen_affineOpenAround i) _ R hR
      exact ⟨y, rfl⟩
  · rintro R ⟨x, rfl⟩ R' ⟨y, rfl⟩ O hO h1 h2
    rw [eq_of_dominates_point_of_valuation M x y O hO h1 h2]
end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
