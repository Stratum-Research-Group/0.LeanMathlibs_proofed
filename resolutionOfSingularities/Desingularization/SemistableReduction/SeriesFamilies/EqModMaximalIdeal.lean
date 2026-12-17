import Desingularization.SemistableReduction.SeriesFamilies.RankAndRestrictionConditions
import Desingularization.SemistableReduction.LogChartAlgebra.IntegralClosureAndIdealSheaves
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.BallCodimension
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

section
variable (hb : BirationalAlgebra.SubalgebraSpectrumProperties k) {z : Subalgebra k K} (hz : BirationalAlgebra.IsLocalSubalgebra z)
include hb hz

theorem mem_span_nonunits_iff {x : K} : x ∈ Submodule.span z (Desingularization.LogRegularModels.nonUnits z) ↔ x ∈ Desingularization.LogRegularModels.nonUnits z := by
  have h := hb.nonU_add hz
  constructor
  · intro hx; rw [← h]; exact hx
  · intro hx; exact Submodule.subset_span hx

theorem nonunit_add {x y : K} (hx : x ∈ Desingularization.LogRegularModels.nonUnits z) (hy : y ∈ Desingularization.LogRegularModels.nonUnits z) : x + y ∈ Desingularization.LogRegularModels.nonUnits z :=
  (mem_span_nonunits_iff hb hz).1 (Submodule.add_mem _ ((mem_span_nonunits_iff hb hz).2 hx) ((mem_span_nonunits_iff hb hz).2 hy))

theorem nonunit_sub {x y : K} (hx : x ∈ Desingularization.LogRegularModels.nonUnits z) (hy : y ∈ Desingularization.LogRegularModels.nonUnits z) : x - y ∈ Desingularization.LogRegularModels.nonUnits z :=
  (mem_span_nonunits_iff hb hz).1 (Submodule.sub_mem _ ((mem_span_nonunits_iff hb hz).2 hx) ((mem_span_nonunits_iff hb hz).2 hy))

theorem nonunit_mul {a x : K} (ha : a ∈ z) (hx : x ∈ Desingularization.LogRegularModels.nonUnits z) : a * x ∈ Desingularization.LogRegularModels.nonUnits z := by
  have := Submodule.smul_mem (Submodule.span z (Desingularization.LogRegularModels.nonUnits z)) (⟨a, ha⟩ : z) ((mem_span_nonunits_iff hb hz).2 hx)
  exact (mem_span_nonunits_iff hb hz).1 (by simpa [Subalgebra.smul_def] using this)

theorem nonunit_sum {ι : Type*} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, f i ∈ Desingularization.LogRegularModels.nonUnits z) : ∑ i ∈ s, f i ∈ Desingularization.LogRegularModels.nonUnits z :=
  (mem_span_nonunits_iff hb hz).1 (Submodule.sum_mem _ fun i hi => (mem_span_nonunits_iff hb hz).2 (h i hi))

theorem isUnit_add_nonunit {a x : K} (ha : Desingularization.LogRegularModels.IsUnitIn z a) (hx : x ∈ Desingularization.LogRegularModels.nonUnits z) : Desingularization.LogRegularModels.IsUnitIn z (a + x) := by
  by_contra hn
  have hmem : a + x ∈ Desingularization.LogRegularModels.nonUnits z := ⟨z.add_mem ha.1 hx.1, hn⟩
  have : a + x - x ∈ Desingularization.LogRegularModels.nonUnits z := nonunit_sub hb hz hmem hx
  simp at this
  exact this.2 ha
end

def EqModMaximalIdeal {σ : Type} (z : Subalgebra k K) (F F' : MvPowerSeries σ K) : Prop :=
  HasCoeffsIn z F ∧ HasCoeffsIn z F' ∧ ∀ d, coeff d (F' - F) ∈ Desingularization.LogRegularModels.nonUnits z

section
variable {σ : Type} (hb : BirationalAlgebra.SubalgebraSpectrumProperties k) {z : Subalgebra k K} (hz : BirationalAlgebra.IsLocalSubalgebra z)
include hb hz

theorem hasCoeffsIn_mul {F G : MvPowerSeries σ K} (hF : HasCoeffsIn z F) (hG : HasCoeffsIn z G) : HasCoeffsIn z (F * G) := by
  classical
  intro d
  rw [coeff_mul]
  exact z.sum_mem fun p _ => z.mul_mem (hF _) (hG _)

theorem coeff_mul_mem_nonunits {F G : MvPowerSeries σ K} (hF : HasCoeffsIn z F) (hG : ∀ d, coeff d G ∈ Desingularization.LogRegularModels.nonUnits z) :
    ∀ d, coeff d (F * G) ∈ Desingularization.LogRegularModels.nonUnits z := by
  classical
  intro d
  rw [coeff_mul]
  exact nonunit_sum hb hz _ _ fun p _ => nonunit_mul hb hz (hF _) (hG _)

theorem eqModMaximalIdeal_refl {F : MvPowerSeries σ K} (hF : HasCoeffsIn z F) : EqModMaximalIdeal z F F :=
  ⟨hF, hF, fun d => by simp only [sub_self, map_zero]; exact ⟨z.zero_mem, fun h => h.2.1 rfl⟩⟩

theorem eqModMaximalIdeal_mul {F F' G G' : MvPowerSeries σ K} (hF : EqModMaximalIdeal z F F') (hG : EqModMaximalIdeal z G G') : EqModMaximalIdeal z (F * G) (F' * G') := by
  classical
  refine ⟨hasCoeffsIn_mul hb hz hF.1 hG.1, hasCoeffsIn_mul hb hz hF.2.1 hG.2.1, fun d => ?_⟩
  have : F' * G' - F * G = F' * (G' - G) + G * (F' - F) := by ring
  rw [this, map_add]
  exact nonunit_add hb hz (coeff_mul_mem_nonunits hb hz hF.2.1 hG.2.2 d) (coeff_mul_mem_nonunits hb hz hG.1 hF.2.2 d)

theorem eqModMaximalIdeal_add {F F' G G' : MvPowerSeries σ K} (hF : EqModMaximalIdeal z F F') (hG : EqModMaximalIdeal z G G') : EqModMaximalIdeal z (F + G) (F' + G') := by
  refine ⟨fun d => by rw [map_add]; exact z.add_mem (hF.1 d) (hG.1 d),
    fun d => by rw [map_add]; exact z.add_mem (hF.2.1 d) (hG.2.1 d), fun d => ?_⟩
  have : F' + G' - (F + G) = (F' - F) + (G' - G) := by ring
  rw [this, map_add]
  exact nonunit_add hb hz (hF.2.2 d) (hG.2.2 d)

theorem eqModMaximalIdeal_pow {F F' : MvPowerSeries σ K} (hF : EqModMaximalIdeal z F F') (n : ℕ) : EqModMaximalIdeal z (F ^ n) (F' ^ n) := by
  classical
  induction n with
  | zero =>
    simp only [pow_zero]
    exact eqModMaximalIdeal_refl hb hz fun d => by
      rw [coeff_one]; split_ifs
      · exact z.one_mem
      · exact z.zero_mem
  | succ n ih => rw [pow_succ, pow_succ]; exact eqModMaximalIdeal_mul hb hz ih hF

theorem eqModMaximalIdeal_prod {ι : Type*} (s : Finset ι) (F F' : ι → MvPowerSeries σ K) (h : ∀ i ∈ s, EqModMaximalIdeal z (F i) (F' i)) :
    EqModMaximalIdeal z (∏ i ∈ s, F i) (∏ i ∈ s, F' i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact eqModMaximalIdeal_refl hb hz fun d => by
      rw [coeff_one]; split_ifs
      · exact z.one_mem
      · exact z.zero_mem
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact eqModMaximalIdeal_mul hb hz (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem eqModMaximalIdeal_sum {ι : Type*} (s : Finset ι) (F F' : ι → MvPowerSeries σ K) (h : ∀ i ∈ s, EqModMaximalIdeal z (F i) (F' i)) :
    EqModMaximalIdeal z (∑ i ∈ s, F i) (∑ i ∈ s, F' i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact eqModMaximalIdeal_refl hb hz fun d => by simp only [map_zero]; exact z.zero_mem
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact eqModMaximalIdeal_add hb hz (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem hasCoeffsIn_C {c : K} (hc : c ∈ z) : HasCoeffsIn z (C c : MvPowerSeries σ K) := by
  classical
  intro d
  rw [coeff_C]; split_ifs
  · exact hc
  · exact z.zero_mem

theorem hasUnitCoeff_of_eqModMaximalIdeal {F F' : MvPowerSeries σ K} (h : EqModMaximalIdeal z F F') (hU : HasUnitCoeff z F) : HasUnitCoeff z F' := by
  obtain ⟨d, hd⟩ := hU
  refine ⟨d, ?_⟩
  have : coeff d F' = coeff d F + coeff d (F' - F) := by rw [map_sub]; ring
  rw [this]
  exact isUnit_add_nonunit hb hz hd (h.2.2 d)

theorem eqModMaximalIdeal_homogeneousForm {ρ : ℕ} (q : MvPolynomial (Fin ρ) K) (hq : ∀ α, q.coeff α ∈ z) (D : ℕ)
    (F G F' G' : Fin ρ → MvPowerSeries σ K) (hF : ∀ i, EqModMaximalIdeal z (F i) (F' i)) (hG : ∀ i, EqModMaximalIdeal z (G i) (G' i)) :
    EqModMaximalIdeal z (homogeneousForm q D F G) (homogeneousForm q D F' G') := by
  unfold homogeneousForm
  refine eqModMaximalIdeal_sum hb hz _ _ _ fun α _ => eqModMaximalIdeal_mul hb hz (eqModMaximalIdeal_refl hb hz (hasCoeffsIn_C hb hz (hq α))) ?_
  exact eqModMaximalIdeal_prod hb hz _ _ _ fun i _ => eqModMaximalIdeal_mul hb hz (eqModMaximalIdeal_pow hb hz (hF i) _) (eqModMaximalIdeal_pow hb hz (hG i) _)

theorem ratiosAlgIndependentAt_of_eqModMaximalIdeal {ρ : ℕ} (F G F' G' : Fin ρ → MvPowerSeries σ K) (h : RatiosAlgIndependentAt z F G)
    (hF : ∀ i d, coeff d (F' i - F i) ∈ Desingularization.LogRegularModels.nonUnits z) (hG : ∀ i d, coeff d (G' i - G i) ∈ Desingularization.LogRegularModels.nonUnits z) : RatiosAlgIndependentAt z F' G' := by
  have nF : ∀ i, EqModMaximalIdeal z (F i) (F' i) := fun i => ⟨(h.1 i).1, fun d => by
    have : coeff d (F' i) = coeff d (F i) + coeff d (F' i - F i) := by rw [map_sub]; ring
    rw [this]; exact z.add_mem ((h.1 i).1 d) (hF i d).1, hF i⟩
  have nG : ∀ i, EqModMaximalIdeal z (G i) (G' i) := fun i => ⟨(h.1 i).2.1, fun d => by
    have : coeff d (G' i) = coeff d (G i) + coeff d (G' i - G i) := by rw [map_sub]; ring
    rw [this]; exact z.add_mem ((h.1 i).2.1 d) (hG i d).1, hG i⟩
  refine ⟨fun i => ⟨(nF i).2.1, (nG i).2.1, hasUnitCoeff_of_eqModMaximalIdeal hb hz (nG i) (h.1 i).2.2⟩, ?_⟩
  intro D q hq hu hdeg
  exact hasUnitCoeff_of_eqModMaximalIdeal hb hz (eqModMaximalIdeal_homogeneousForm hb hz q hq D F G F' G' nF nG) (h.2 D q hq hu hdeg)
end

end Desingularization.SemistableReduction.BallFamilies.BallCodimension
