import Desingularization.WeakFactorization.ToricPointMonoids.LogCoordinates
import Desingularization.WeakFactorization.ToricMonomialConditions
import Desingularization.SemistableReduction.LogChartAlgebra.BoundaryComponentValuation
import Desingularization.SemistableReduction.LogChartAlgebra.SncRegularityResidue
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

theorem monomial_nsmul (C : ToricChart k K) (N : ℕ) (a : Fin C.dim → ℤ) : C.monomial (N • a) = C.monomial a ^ N := by
  simp only [ToricChart.monomial, ofAdd_nsmul, map_pow, Units.val_pow_eq_pow_val]

theorem monomial_sub (C : ToricChart k K) (a b : Fin C.dim → ℤ) : C.monomial (a - b) = C.monomial a / C.monomial b := by
  simp only [ToricChart.monomial, ofAdd_sub, map_div, Units.val_div_eq_div_val]

theorem isUnitIn_mul {R : Subalgebra k K} {a b : K} (ha : _root_.Desingularization.LogRegularModels.IsUnitIn R a) (hb : _root_.Desingularization.LogRegularModels.IsUnitIn R b) : _root_.Desingularization.LogRegularModels.IsUnitIn R (a * b) := by
  obtain ⟨ha1, ha2, ha3⟩ := ha
  obtain ⟨hb1, hb2, hb3⟩ := hb
  refine ⟨R.mul_mem ha1 hb1, mul_ne_zero ha2 hb2, ?_⟩
  rw [mul_inv]
  exact R.mul_mem ha3 hb3

variable {C : ToricChart k K} {R : Subalgebra k K} {D : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (T : ToricPoint C R D)

theorem nonneg_on_face_of_mem_closure {s : Fin C.dim → ℤ} (hs : s ∈ AddSubmonoid.closure (T.freeGenerator '' (T.freeCoords : Set (Fin C.dim)))) :
    ∀ j ∈ T.freeCoords, 0 ≤ s j := by
  intro j hj
  induction hs using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    obtain ⟨-, hii, hother⟩ := T.freeGenerator_spec i hi
    by_cases hji : j = i
    · subst hji; simp [hii]
    · simp [hother j hj hji]
  | zero => simp
  | add x y _ _ ihx ihy => simpa using add_nonneg ihx ihy

theorem eq_sum_of_mem_closure {s : Fin C.dim → ℤ} (hs : s ∈ AddSubmonoid.closure (T.freeGenerator '' (T.freeCoords : Set (Fin C.dim)))) :
    s = ∑ j ∈ T.freeCoords, s j • T.freeGenerator j := by
  induction hs using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    have hspec := T.freeGenerator_spec i hi
    rw [Finset.sum_eq_single i]
    · simp [hspec.2.1]
    · intro j hj hji
      simp [hspec.2.2 j hj hji]
    · intro h; exact absurd hi h
  | zero => simp
  | add x y _ _ ihx ihy =>
    conv_lhs => rw [ihx, ihy]
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem nonneg_on_face_of_mem_cone {z : Fin C.dim → ℤ} (hz : z ∈ toricPointMonoid T) : ∀ j ∈ T.freeCoords, 0 ≤ z j := by
  intro j hj
  have hz' : z ∈ T.faceMonoid ⊔ AddSubmonoid.closure (T.freeGenerator '' (T.freeCoords : Set (Fin C.dim))) := hz
  obtain ⟨y, hy, w, hw, rfl⟩ := AddSubmonoid.mem_sup.mp hz'
  have h1 := T.faceMonoid_apply_freeCoords y hy j hj
  have h2 := nonneg_on_face_of_mem_closure T hw j hj
  simp only [Pi.add_apply, h1, zero_add]
  exact h2

theorem mem_face_monoid_of_vanish {x : Fin C.dim → ℤ} (hx : x ∈ toricPointMonoid T) (h0 : ∀ j ∈ T.freeCoords, x j = 0) : x ∈ T.faceMonoid := by
  have hx' : x ∈ T.faceMonoid ⊔ AddSubmonoid.closure (T.freeGenerator '' (T.freeCoords : Set (Fin C.dim))) := hx
  obtain ⟨y, hy, w, hw, rfl⟩ := AddSubmonoid.mem_sup.mp hx'
  have hw0 : w = 0 := by
    rw [eq_sum_of_mem_closure T hw]
    refine Finset.sum_eq_zero fun j hj => ?_
    have h1 := T.faceMonoid_apply_freeCoords y hy j hj
    have h2 := h0 j hj
    simp only [Pi.add_apply, h1, zero_add] at h2
    simp [h2]
  rw [hw0, add_zero]
  exact hy

end

end Desingularization.WeakFactorization.ToricPointMonoids

namespace Desingularization.WeakFactorization
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.LogCharts Desingularization.WeakFactorization.ToricPointMonoids

universe u

theorem exists_face_monomial_of_monomial : MonomialsAreToric.{u} := by
  intro k K _ _ _ _ C R D T hS f hf
  have : Desingularization.PerfectBaseField k := ⟨inferInstance⟩
  obtain ⟨hfR, hf0, hDf⟩ := hf
  obtain ⟨a', Cc, ha', hpt, harch, hsat, hQ⟩ := exists_log_coordinates T hS
  obtain ⟨a₀, ha₀, -, hrad⟩ := T.boundary_radical
  have hmonoR : ∀ x ∈ toricPointMonoid T, C.monomial x ∈ R := by
    intro x hx
    obtain ⟨p, -, hR⟩ := T.mem_spec
    rw [hR]
    apply Algebra.subset_adjoin
    left
    show C.monomial x ∈ ((C.adjoinMonomials _ : Subalgebra k K) : Set K)
    apply Algebra.subset_adjoin
    right
    exact ⟨x, hx, rfl⟩
  have ha₀T : a₀ ∈ toricPointMonoid T := AddSubmonoid.mem_sup_left ha₀
  have ha₀R : C.monomial a₀ ∈ R := hmonoR a₀ ha₀T
  
  have hpow : ∃ M : ℕ, ∃ r : R, (r : K) * f = C.monomial a₀ ^ M := by
    have h1 : C.monomial a₀ ∈ _root_.Desingularization.LogRegularModels.radical R (D R) := by
      rw [hrad]
      refine ⟨ha₀R, 1, ?_⟩
      rw [pow_one]
      exact Submodule.subset_span rfl
    obtain ⟨-, n, hn⟩ := h1
    have h2 : _root_.Desingularization.LogRegularModels.spanIn R (D R) ⊆
        _root_.Desingularization.LogRegularModels.radical R {f} := by
      intro y hy
      have hy' : y ∈ _root_.Desingularization.LogRegularModels.spanIn R
          (_root_.Desingularization.LogRegularModels.radical R {f}) := by
        show y ∈ ((Submodule.span R _ : Submodule R K) : Set K)
        exact Submodule.span_mono hDf hy
      exact Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.MonomialSpanIdeals.spanIn_radical_subset R f hy'
    obtain ⟨-, m, hm⟩ := h2 hn
    rw [← pow_mul] at hm
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp (SetLike.mem_coe.mp hm)
    exact ⟨n * m, r, by rw [← hr]; rfl⟩
  obtain ⟨M, r, hr⟩ := hpow
  
  have ha'R : C.monomial a' ∈ R := hmonoR a' ha'
  obtain ⟨N, hN⟩ := harch a₀ ha₀T
  have hcR : C.monomial (N • a' - a₀) ∈ R := hmonoR _ hN
  have hfm : f ∈ _root_.Desingularization.LogRegularModels.monomials
      (fun _ => ({C.monomial a'} : Set K)) R := by
    refine ⟨hfR, hf0, ?_⟩
    intro y hy
    rw [Set.mem_singleton_iff.mp hy]
    refine ⟨ha'R, N * M, ?_⟩
    have hsplit : C.monomial a' ^ N = C.monomial a₀ * C.monomial (N • a' - a₀) := by
      rw [← monomial_nsmul, ← monomial_add]
      congr 1
      abel
    have hval : C.monomial a' ^ (N * M) = ((⟨_, hcR⟩ : R) ^ M * r : R) * f := by
      rw [pow_mul, hsplit, mul_pow, ← hr]
      push_cast
      ring
    show C.monomial a' ^ (N * M) ∈ ((Submodule.span R {f} : Submodule R K) : Set K)
    rw [SetLike.mem_coe, Submodule.mem_span_singleton]
    exact ⟨_, by rw [hval]; rfl⟩
  obtain ⟨b, hb, hub⟩ :=
    Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogChartProperties.monomialDivisorUnitTimesMonomial
      k K (fun _ => ({C.monomial a'} : Set K)) R hpt Cc f hfm
  obtain ⟨x, hx, hux⟩ := hQ b hb
  have hlb : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial Cc.e b ≠ 0 :=
    (div_ne_zero_iff.mp hub.2.1).2
  have hfx : _root_.Desingularization.LogRegularModels.IsUnitIn R (f / C.monomial x) := by
    have h := isUnitIn_mul hub hux
    rwa [div_mul_div_cancel₀ hlb] at h
  refine ⟨x, mem_face_monoid_of_vanish T hx fun j hj => ?_, hfx⟩
  have hge := nonneg_on_face_of_mem_cone T hx j hj
  have hdiff : M • a₀ - x ∈ toricPointMonoid T := by
    apply hsat
    · exact AddSubgroup.sub_mem _ (AddSubgroup.nsmul_mem _ (AddSubgroup.subset_closure ha₀T) M)
        (AddSubgroup.subset_closure hx)
    · have heq : C.monomial (M • a₀ - x) = (r : K) * (f / C.monomial x) := by
        rw [monomial_sub, monomial_nsmul, ← hr, mul_div_assoc]
      rw [heq]
      exact R.mul_mem r.2 hfx.1
  have hle := nonneg_on_face_of_mem_cone T hdiff j hj
  have h0 := T.faceMonoid_apply_freeCoords a₀ ha₀ j hj
  simp only [Pi.sub_apply, Pi.smul_apply, h0, smul_zero, zero_sub, Left.nonneg_neg_iff] at hle
  exact le_antisymm hle hge

end Desingularization.WeakFactorization
