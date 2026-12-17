import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelRing.ChartModelRing
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncLogCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.FunctionFieldModel
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TransverseColours.LogCoordinateUnits
open AlgebraicGeometry CategoryTheory Topology

universe u

section

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TransverseColours.exists_mul_eq_one_iff_isUnitIn {R : Subalgebra k K} {f : K} (hf : f ∈ R) : (∃ b ∈ R, f * b = 1) ↔ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R f := by
  constructor
  · rintro ⟨b, hb, hfb⟩
    have h0 : f ≠ 0 := by rintro rfl; simp at hfb
    refine ⟨hf, h0, ?_⟩
    have : f⁻¹ = b := inv_eq_of_mul_eq_one_right hfb
    rw [this]; exact hb
  · rintro ⟨-, h0, hi⟩
    exact ⟨f⁻¹, hi, mul_inv_cancel₀ h0⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TransverseColours.one_notMem_spanIn_of_not_isUnitIn {R : Subalgebra k K} {f : K} (hf : f ∈ R) (hu : ¬ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R f) : (1 : K) ∉ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R {f} := by
  intro h1
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h1
  apply hu
  rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TransverseColours.exists_mul_eq_one_iff_isUnitIn hf]
  refine ⟨(c : K), c.2, ?_⟩
  rw [mul_comm]; exact hc

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TransverseColours.prod_zpow_add {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) :
    (∏ i, e i ^ (a + b) i) = (∏ i, e i ^ a i) * ∏ i, e i ^ b i := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Pi.add_apply, zpow_add]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TransverseColours.prod_zpow_single {r : ℕ} (e : Fin r → Kˣ) (i : Fin r) :
    (∏ j, e j ^ (Pi.single i (1 : ℤ) : Fin r → ℤ) j) = e i := by
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · intro h; exact absurd (Finset.mem_univ i) h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TransverseColours.isUnitIn_logCoordinate {R R' : Subalgebra k K} (hle : R ≤ R') {πR : K} (hπR : πR ∈ R) {πs : Set K}
    (hπs : πs = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R {πR}) (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LogCoordinates R πs) (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsSncLogCoordinates C) (hu : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R' πR) (i : Fin C.r) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R' ((C.e i : Kˣ) : K) := by
  have hC' : ∀ a, a ∈ C.Q ↔ ∀ i, 0 ≤ a i := hC
  obtain ⟨a₀, ha₀, hcof, hrad⟩ := C.bdry
  set δ : Fin C.r → ℤ := Pi.single i 1 with hδ
  have hδQ : δ ∈ C.Q := (hC' δ).mpr fun j => by
    by_cases h : j = i
    · subst h; simp [hδ]
    · simp [hδ, h]
  obtain ⟨n, hn⟩ := hcof δ hδQ
  have hnq := (hC' _).mp hn i
  have ha₀i : 0 ≤ a₀ i := (hC' a₀).mp ha₀ i
  have hδi : δ i = 1 := by simp [hδ]
  simp only [Pi.sub_apply, Pi.smul_apply, hδi] at hnq
  have h1 : 1 ≤ a₀ i := by
    by_contra h
    have : a₀ i = 0 := by omega
    rw [this] at hnq; simp at hnq
  have hrest : a₀ - δ ∈ C.Q := (hC' _).mpr fun j => by
    by_cases h : j = i
    · subst h; simp [hδ]; omega
    · simp [hδ, h]; exact (hC' a₀).mp ha₀ j
  have hπrad : πR ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.radicalIn R πs := by
    refine ⟨hπR, 1, ?_⟩
    rw [pow_one, hπs]
    exact Submodule.subset_span (Submodule.subset_span rfl)
  rw [hrad] at hπrad
  obtain ⟨-, m, hm⟩ := hπrad
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hm
  have hsplit : ((∏ j, C.e j ^ a₀ j : Kˣ) : K) = ((C.e i : Kˣ) : K) * ((∏ j, C.e j ^ (a₀ - δ) j : Kˣ) : K) := by
    have : a₀ = δ + (a₀ - δ) := by abel
    conv_lhs => rw [this, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TransverseColours.prod_zpow_add, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TransverseColours.prod_zpow_single]
    push_cast; rfl
  have hei : ((C.e i : Kˣ) : K) ∈ R := by
    have := C.mem δ hδQ
    rwa [hδ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TransverseColours.prod_zpow_single] at this
  have hE' := C.mem _ hrest
  obtain ⟨hπ1, hπ0, hπi⟩ := hu
  rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TransverseColours.exists_mul_eq_one_iff_isUnitIn (hle hei)]
  refine ⟨(c : K) * ((∏ j, C.e j ^ (a₀ - δ) j : Kˣ) : K) * (πR⁻¹) ^ m, ?_, ?_⟩
  · exact R'.mul_mem (R'.mul_mem (hle c.2) (hle hE')) (R'.pow_mem hπi m)
  · have hc' : (c : K) * ((∏ j, C.e j ^ a₀ j : Kˣ) : K) = πR ^ m := hc
    rw [hsplit] at hc'
    calc ((C.e i : Kˣ) : K) * ((c : K) * ((∏ j, C.e j ^ (a₀ - δ) j : Kˣ) : K) * πR⁻¹ ^ m)
        = ((c : K) * (((C.e i : Kˣ) : K) * ((∏ j, C.e j ^ (a₀ - δ) j : Kˣ) : K))) * πR⁻¹ ^ m := by ring
      _ = πR ^ m * πR⁻¹ ^ m := by rw [hc']
      _ = 1 := by rw [← mul_pow, mul_inv_cancel₀ hπ0, one_pow]

end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TransverseColours.toFunctionField_stalkSpecializes {x' x : S} (h : x' ⤳ x) (a : S.presheaf.stalk x) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField x').hom ((S.presheaf.stalkSpecializes h).hom a) = (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField x).hom a := by
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField]
  exact TopCat.Presheaf.stalkSpecializes_comp_apply S.presheaf _ h a

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TransverseColours.mem_pt_toFunctionField (M : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel S k K) (x : S) (a : S.presheaf.stalk x) :
    M.φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField x).hom a) ∈ M.point x :=
  Algebra.subset_adjoin ⟨a, rfl⟩

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TransverseColours.LogCoordinateUnits
