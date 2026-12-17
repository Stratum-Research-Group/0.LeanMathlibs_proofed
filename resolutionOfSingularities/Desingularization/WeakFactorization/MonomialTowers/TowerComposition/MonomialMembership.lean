import Desingularization.WeakFactorization.MonomialTowers.TowerComposition.MonomialHullPresentation
import Desingularization.SemistableReduction.LogChartAlgebra.TaylorCoeffIdealSheaf
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.MonomialTowers.TowerComposition
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra MvPowerSeries

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

private theorem mul_mem_spanIn_singleton_aux {R : Subalgebra k K} {c : K} (hc : c ∈ R) (v : K) :
    c * v ∈ _root_.Desingularization.LogRegularModels.spanIn R {v} :=
  Submodule.smul_mem _ (⟨c, hc⟩ : R) (Submodule.subset_span rfl)

theorem mem_monomials_of_isUnitIn {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (hπ : π R ⊆ R) {v : K} (hv : _root_.Desingularization.LogRegularModels.IsUnitIn R v) :
    v ∈ _root_.Desingularization.LogRegularModels.monomials π R := by
  obtain ⟨hvR, hv0, hviR⟩ := hv
  refine ⟨hvR, hv0, fun f hf => ⟨hπ hf, 1, ?_⟩⟩
  have hfv : f ^ 1 = f * v⁻¹ * v := by field_simp
  rw [hfv]
  exact mul_mem_spanIn_singleton_aux (R.mul_mem (hπ hf) hviR) v

theorem mul_mem_monomials {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} {m m' : K} (hm : m ∈ _root_.Desingularization.LogRegularModels.monomials π R) (hm' : m' ∈ _root_.Desingularization.LogRegularModels.monomials π R) :
    m * m' ∈ _root_.Desingularization.LogRegularModels.monomials π R := by
  obtain ⟨hmR, hm0, hmπ⟩ := hm
  obtain ⟨hm'R, hm'0, hm'π⟩ := hm'
  refine ⟨R.mul_mem hmR hm'R, mul_ne_zero hm0 hm'0, fun f hf => ?_⟩
  obtain ⟨hfR, a, ha⟩ := hmπ hf
  obtain ⟨-, b, hb⟩ := hm'π hf
  refine ⟨hfR, a + b, ?_⟩
  change f ^ a ∈ (Submodule.span R {m} : Set K) at ha
  change f ^ b ∈ (Submodule.span R {m'} : Set K) at hb
  change f ^ (a + b) ∈ (Submodule.span R {m * m'} : Set K)
  rw [SetLike.mem_coe, Submodule.mem_span_singleton] at ha hb ⊢
  obtain ⟨c, hc⟩ := ha
  obtain ⟨d, hd⟩ := hb
  refine ⟨c * d, ?_⟩
  rw [pow_add, ← hc, ← hd, Subalgebra.smul_def, Subalgebra.smul_def, Subalgebra.smul_def,
    Subalgebra.coe_mul]
  ring

theorem pow_mem_monomials {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (hπ : π R ⊆ R) {m : K} (hm : m ∈ _root_.Desingularization.LogRegularModels.monomials π R) (n : ℕ) :
    m ^ n ∈ _root_.Desingularization.LogRegularModels.monomials π R := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact ⟨R.one_mem, one_ne_zero, fun f hf => ⟨hπ hf, 1, by
      simpa using mul_mem_spanIn_singleton_aux (hπ hf) (1 : K)⟩⟩
  | succ n ih =>
    rw [pow_succ]
    exact mul_mem_monomials ih hm

theorem prod_mem_monomials {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (hπ : π R ⊆ R) {ι : Type*} (s : Finset ι) {f : ι → K}
    (h : ∀ i ∈ s, f i ∈ _root_.Desingularization.LogRegularModels.monomials π R) : ∏ i ∈ s, f i ∈ _root_.Desingularization.LogRegularModels.monomials π R := by
  have h1 : (1 : K) ∈ _root_.Desingularization.LogRegularModels.monomials π R :=
    ⟨R.one_mem, one_ne_zero, fun f hf => ⟨hπ hf, 1, by
      simpa using mul_mem_spanIn_singleton_aux (hπ hf) (1 : K)⟩⟩
  exact Finset.prod_induction f (· ∈ _root_.Desingularization.LogRegularModels.monomials π R)
    (fun a b ha hb => mul_mem_monomials ha hb) h1 h

theorem monomials_congr {π π' : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (h : π R = π' R) : _root_.Desingularization.LogRegularModels.monomials π R = _root_.Desingularization.LogRegularModels.monomials π' R := by
  unfold _root_.Desingularization.LogRegularModels.monomials
  rw [h]

theorem monomialHull_congr_boundary {π π' II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (h : π R = π' R) :
    monomialHull π II R = monomialHull π' II R := by
  unfold monomialHull
  rw [monomials_congr h]

theorem isUnitIn_of_le {R R' : Subalgebra k K} (h : R ≤ R') {v : K} (hv : _root_.Desingularization.LogRegularModels.IsUnitIn R v) : _root_.Desingularization.LogRegularModels.IsUnitIn R' v := by
  exact ⟨h hv.1, hv.2.1, h hv.2.2⟩

end

variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]
variable {K : Type u} [Field K] [Algebra k K]

theorem mem_span_of_mul_free_coordinate_mem_span {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (hpt : Desingularization.SemistableReduction.BirationalAlgebra.IsPoint R) (hloc : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R) (L : _root_.Desingularization.LogRegularModels.LogCoordinates R (π R))
    {S : Set K} (hS : S ⊆ _root_.Desingularization.LogRegularModels.monomials π R) {m : K} (hm : m ∈ _root_.Desingularization.LogRegularModels.monomials π R) (t : Fin L.c) (h : m * L.y t ∈ _root_.Desingularization.LogRegularModels.spanIn R S) :
    m ∈ _root_.Desingularization.LogRegularModels.spanIn R S := by
  classical
  obtain ⟨τ, h0, hT, hk'⟩ :=
    ((Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogChartProperties.existsUniqueTaylorMapAtPoint
      k) K π R hpt L).1 1
  have hk : ∀ f ∈ R, HasCoeffsIn (R : Set K) (τ f) := hk' R.one_mem
  have he : ∀ i, Desingularization.SemistableReduction.BallFamilies.MapsToUnitMultiple (R : Set K) τ (L.e i : K) :=
    fun i => Desingularization.SemistableReduction.BallFamilies.LogCoordinateSystems.mapsToUnitMultiple_of_eq_mul_one_add_X
      _ (hT.1 i)
  have hMU : ∀ x ∈ _root_.Desingularization.LogRegularModels.monomials π R,
      Desingularization.SemistableReduction.BallFamilies.MapsToUnitMultiple (R : Set K) τ x := by
    intro x hx
    obtain ⟨a, -, ha⟩ :=
      (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogChartProperties.monomialDivisorUnitTimesMonomial
        k) K π R hpt L x hx
    have hne : LogCharts.laurentMonomial L.e a ≠ 0 := by
      unfold LogCharts.laurentMonomial
      exact Units.ne_zero _
    rw [← div_mul_cancel₀ x hne]
    exact Desingularization.SemistableReduction.BallFamilies.LogCoordinateSystems.mapsToUnitMultiple_mul
      (mapsToUnitMultiple_of_isUnitIn τ h0 hk ha)
      (Desingularization.SemistableReduction.BallFamilies.LogCoordinateSystems.mapsToUnitMultiple_laurentMonomial L.e he a)
  set j : Fin L.r ⊕ Fin L.c ⊕ Fin L.d := Sum.inr (Sum.inl t) with hj
  have key := coeff_mem_spanIn_of_mapsToUnitMultiple τ hk (fun s hs => hMU s (hS hs)) _ h (Finsupp.single j 1)
  obtain ⟨u, hu, -, hτm⟩ := hMU m hm
  rw [map_mul, coeff_single_one_mul, h0, h0, hT.2.1 t, hτm] at key
  have hcy : coeff (Finsupp.single j 1) (C (L.y t) + C 1 * X j : MvPowerSeries (Fin L.r ⊕ Fin L.c ⊕ Fin L.d) K) = 1 := by
    rw [map_add, coeff_C, coeff_C_mul, coeff_X]
    simp
  rw [hcy, coeff_C_mul] at key
  have hc : coeff (Finsupp.single j 1) u ∈ R := hu _
  have hnu : ∀ b ∈ R, b * L.y t ∈ _root_.Desingularization.LogRegularModels.nonUnits R := by
    intro b hb
    rw [L.maxl]
    exact Submodule.smul_mem _ (⟨b, hb⟩ : R) (Submodule.subset_span (Or.inr ⟨t, rfl⟩))
  have hny := hnu _ (R.neg_mem hc)
  rw [neg_mul] at hny
  have hw : _root_.Desingularization.LogRegularModels.IsUnitIn R (1 + coeff (Finsupp.single j 1) u * L.y t) := by
    rcases hloc _ hny.1 with h1 | h1
    · exact absurd h1 hny.2
    · simpa [sub_neg_eq_add] using h1
  have hmw : m * (1 + coeff (Finsupp.single j 1) u * L.y t) ∈ _root_.Desingularization.LogRegularModels.spanIn R S := by
    convert key using 1
    ring
  have hfin := Submodule.smul_mem (Submodule.span R S) (⟨_, hw.2.2⟩ : R) hmw
  have hm' : m = (1 + coeff (Finsupp.single j 1) u * L.y t)⁻¹ * (m * (1 + coeff (Finsupp.single j 1) u * L.y t)) := by
    field_simp [hw.2.1]
  rw [hm']
  exact hfin

end Desingularization.WeakFactorization.MonomialTowers.TowerComposition
