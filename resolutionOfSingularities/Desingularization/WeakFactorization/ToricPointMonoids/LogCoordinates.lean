import Desingularization.WeakFactorization.ToricPointMonoids.ToricPointMonoid
import Desingularization.WeakFactorization.MonomialMembership
import Desingularization.LogResolution.RegularSystemMonomials.TransverseCharts.LaurentMonomials
import Desingularization.SemistableReduction.LogChartAlgebra.GoodLocusPropertiesSupplement
import Desingularization.SemistableReduction.FamilyLocalUniformization.LogChartAlgebra.GoodLocusProperties
import Desingularization.SemistableReduction.FamilyLocalUniformization.LogChartAlgebra.GoodLocusProperties
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.GoodLocusPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.SncOfEtaleLogChartSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.WeakFactorization.ToricPointMonoids
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.LogCharts Desingularization.WeakFactorization

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem monomial_add (C : ToricChart k K) (a b : Fin C.dim → ℤ) : C.monomial (a + b) = C.monomial a * C.monomial b := by
  simp only [ToricChart.monomial, ofAdd_add, map_mul, Units.val_mul]

theorem monomial_ne_zero (C : ToricChart k K) (a : Fin C.dim → ℤ) : C.monomial a ≠ 0 := by
  exact Units.ne_zero _

theorem isUnitIn_left_of_mul {R : Subalgebra k K} {a b : K} (ha : a ∈ R) (hb : b ∈ R) (h : _root_.Desingularization.LogRegularModels.IsUnitIn R (a * b)) : _root_.Desingularization.LogRegularModels.IsUnitIn R a := by
  obtain ⟨_, hab0, habi⟩ := h
  have ha0 : a ≠ 0 := left_ne_zero_of_mul hab0
  have hb0 : b ≠ 0 := right_ne_zero_of_mul hab0
  refine ⟨ha, ha0, ?_⟩
  have key : a⁻¹ = b * (a * b)⁻¹ := by
    rw [mul_inv, mul_left_comm, mul_inv_cancel₀ hb0, mul_one]
  rw [key]
  exact R.mul_mem hb habi

theorem isUnitIn_inv {R : Subalgebra k K} {a : K} (h : _root_.Desingularization.LogRegularModels.IsUnitIn R a) : _root_.Desingularization.LogRegularModels.IsUnitIn R a⁻¹ := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨h3, inv_ne_zero h2, by rw [inv_inv]; exact h1⟩

theorem mem_of_isUnitIn_div {R : Subalgebra k K} {a b : K} (ha : a ∈ R) (h : _root_.Desingularization.LogRegularModels.IsUnitIn R (a / b)) (hb : b ≠ 0) : b ∈ R := by
  obtain ⟨_, h2, h3⟩ := h
  have ha0 : a ≠ 0 := (div_ne_zero_iff.1 h2).1
  have key : b = a * (a / b)⁻¹ := by
    rw [inv_div, mul_div_cancel₀ b ha0]
  rw [key]
  exact R.mul_mem ha h3

theorem neg_mem_toricPointMonoid_of_isUnitIn {C : ToricChart k K} {R : Subalgebra k K} {D : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (T : ToricPoint C R D) {w : Fin C.dim → ℤ}
    (hw : w ∈ toricPointMonoid T) (hU : _root_.Desingularization.LogRegularModels.IsUnitIn R (C.monomial w)) : -w ∈ toricPointMonoid T := by
  have hw' := hw
  unfold toricPointMonoid at hw'
  obtain ⟨y, hy, z, hz, rfl⟩ := AddSubmonoid.mem_sup.1 hw'
  have hyM : y ∈ (T.faceMonoid ⊔ AddSubmonoid.closure (T.freeGenerator '' (T.freeCoords : Set (Fin C.dim))) : AddSubmonoid (Fin C.dim → ℤ)) :=
    AddSubmonoid.mem_sup_left hy
  have hzM : z ∈ (T.faceMonoid ⊔ AddSubmonoid.closure (T.freeGenerator '' (T.freeCoords : Set (Fin C.dim))) : AddSubmonoid (Fin C.dim → ℤ)) :=
    AddSubmonoid.mem_sup_right hz
  have hyR := monomial_mem_of_mem_toricPoint_monoid T hyM
  have hzR := monomial_mem_of_mem_toricPoint_monoid T hzM
  rw [monomial_add] at hU
  have hyU : _root_.Desingularization.LogRegularModels.IsUnitIn R (C.monomial y) := isUnitIn_left_of_mul hyR hzR hU
  have hzU : _root_.Desingularization.LogRegularModels.IsUnitIn R (C.monomial z) := by
    rw [mul_comm] at hU
    exact isUnitIn_left_of_mul hzR hyR hU
  
  have hz0 : ∀ s ∈ AddSubmonoid.closure (T.freeGenerator '' (T.freeCoords : Set (Fin C.dim))),
      _root_.Desingularization.LogRegularModels.IsUnitIn R (C.monomial s) → s = 0 := by
    intro s hs
    induction hs using AddSubmonoid.closure_induction with
    | mem g hg =>
      obtain ⟨j, hj, rfl⟩ := hg
      intro hU'
      exact absurd hU' (T.not_isUnitIn_freeGenerator j hj)
    | zero => intro _; rfl
    | add s t hs ht ihs iht =>
      intro hU'
      have hsR := monomial_mem_of_mem_toricPoint_monoid T (AddSubmonoid.mem_sup_right hs)
      have htR := monomial_mem_of_mem_toricPoint_monoid T (AddSubmonoid.mem_sup_right ht)
      rw [monomial_add] at hU'
      have h1 := ihs (isUnitIn_left_of_mul hsR htR hU')
      rw [mul_comm] at hU'
      have h2 := iht (isUnitIn_left_of_mul htR hsR hU')
      rw [h1, h2, add_zero]
  rw [hz0 z hz hzU, add_zero]
  unfold toricPointMonoid
  exact AddSubmonoid.mem_sup_left (T.neg_mem_of_isUnitIn y hy hyU)

end

theorem exists_log_coordinates {k K : Type u} [Field k] [PerfectField k] [Field K] [Algebra k K] {C : ToricChart k K}
    {R : Subalgebra k K} {D : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (T : ToricPoint C R D) (hS : C.IsSmoothAt C.center) :
    ∃ (a' : Fin C.dim → ℤ) (Cc : _root_.Desingularization.LogRegularModels.LogCoordinates R ({C.monomial a'} : Set K)), a' ∈ toricPointMonoid T ∧ Desingularization.SemistableReduction.BirationalAlgebra.IsPoint R ∧
      (∀ b ∈ toricPointMonoid T, ∃ N : ℕ, N • a' - b ∈ toricPointMonoid T) ∧
      (∀ x ∈ AddSubgroup.closure (toricPointMonoid T : Set (Fin C.dim → ℤ)), C.monomial x ∈ R → x ∈ toricPointMonoid T) ∧
      ∀ b ∈ Cc.Q, ∃ x ∈ toricPointMonoid T, _root_.Desingularization.LogRegularModels.IsUnitIn R (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial Cc.e b / C.monomial x) := by
  have : Desingularization.PerfectBaseField k := Desingularization.PerfectBaseField.of_perfectField k
  obtain ⟨A, r, d, e, Q, y, W, a', ha', θ, hE, hRA, hlm, hiff, hsurj, hord⟩ := exists_log_chart T hS
  obtain ⟨Cc, φ, _hφs, hQ, _hker, hratio, -⟩ :=
    Desingularization.SemistableReduction.FamilyLocalUniformization.BirationalAlgebra.LogCharts.LogChartProperties.logChartPointHasLogCoord k K _ A r 0 d e Q y W _ hE R hRA
  have hPt : Desingularization.SemistableReduction.BirationalAlgebra.IsPoint R := ⟨A, hE.1, hRA⟩
  have ha'R : C.monomial a' ∈ R := by
    have h := ha'
    unfold toricPointMonoid at h
    exact monomial_mem_of_mem_toricPoint_monoid T h
  
  have hface : ∀ b ∈ AddSubgroup.closure {b | b ∈ Q ∧ _root_.Desingularization.LogRegularModels.IsUnitIn R (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e b)},
      b ∈ Q ∧ -b ∈ Q := by
    intro b hb
    induction hb using AddSubgroup.closure_induction with
    | mem b hb =>
      obtain ⟨hbQ, hbU⟩ := hb
      refine ⟨hbQ, ?_⟩
      obtain ⟨m, rfl⟩ := hsurj b
      have hmM : (m : Fin C.dim → ℤ) ∈ toricPointMonoid T := (hiff m).2 hbQ
      rw [hlm m] at hbU
      have hneg := neg_mem_toricPointMonoid_of_isUnitIn T hmM hbU
      have := (hiff (-m)).1 (by simpa using hneg)
      simpa [map_neg] using this
    | zero => exact ⟨Q.zero_mem, by simp [Q.zero_mem]⟩
    | add b c _ _ hb hc =>
      refine ⟨Q.add_mem hb.1 hc.1, ?_⟩
      rw [neg_add]
      exact Q.add_mem hb.2 hc.2
    | neg b _ hb =>
      rw [neg_neg]
      exact ⟨hb.2, hb.1⟩
  refine ⟨a', Cc, ha', hPt, hord, ?_, ?_⟩
  · intro x hx hxR
    let x' : AddSubgroup.closure (toricPointMonoid T : Set (Fin C.dim → ℤ)) := ⟨x, hx⟩
    show (x' : Fin C.dim → ℤ) ∈ toricPointMonoid T
    rw [hiff x']
    have hlmx : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e (θ x') ∈ R := by rw [hlm x']; exact hxR
    have hCcR : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial Cc.e (φ (θ x')) ∈ R :=
      mem_of_isUnitIn_div hlmx (hratio (θ x')) (Desingularization.LogResolution.RegularSystemMonomials.TransverseCharts.laurentMonomial_ne_zero _ _)
    have hCcQ : φ (θ x') ∈ Cc.Q :=
      Desingularization.LogResolution.RegularSystemMonomials.TransverseCharts.mem_monoid_of_laurentMonomial_mem
        (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogChartProperties.monomialDivisorUnitTimesMonomial k)
        (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogChartProperties.monomialUnitExponentZero k)
        (π := fun _ => ({C.monomial a'} : Set K)) hPt
        (by intro z hz; rw [Set.mem_singleton_iff.1 hz]; exact ha'R) Cc hCcR
    rw [hQ] at hCcQ
    obtain ⟨q, hq, hφq⟩ := hCcQ
    have hdiff : _root_.Desingularization.LogRegularModels.IsUnitIn R (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e (θ x' - q)) := by
      have h := hratio (θ x' - q)
      rwa [map_sub, hφq, sub_self,
        Desingularization.LogResolution.RegularSystemMonomials.TransverseCharts.laurentMonomial_zero, div_one] at h
    have hmem := Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogChartProperties.unitMonomialExponentMemUnitFaceGroup k K _ A r 0 d e Q y W _ hE R hRA _ hdiff
    have := Q.add_mem hq (hface _ hmem).1
    simpa using this
  · intro b hb
    rw [hQ] at hb
    obtain ⟨q, hq, rfl⟩ := hb
    obtain ⟨x', rfl⟩ := hsurj q
    refine ⟨x', (hiff x').2 hq, ?_⟩
    have h := isUnitIn_inv (hratio (θ x'))
    rwa [inv_div, hlm x'] at h

end Desingularization.WeakFactorization.ToricPointMonoids
