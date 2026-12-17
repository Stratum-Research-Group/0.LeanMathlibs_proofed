import Desingularization.WeakFactorization.ToricBasisUpdate.RefinedToricChart
import Desingularization.WeakFactorization.ToricBasisUpdate.MonomialArithmetic
import Desingularization.SemistableReduction.LogChartAlgebra.SubalgebraSpectrum
import Desingularization.SemistableReduction.FunctionFieldModels.IntegrallyClosedOfRegular
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizeIntegral
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizeIntegralSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.ToricBasisUpdate
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization Desingularization.WeakFactorization.ToricTowers

universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isIntegral_of_le {S T : Subalgebra k K} (h : S ≤ T) {x : K} (hx : IsIntegral S x) : IsIntegral T x := by
  obtain ⟨p, hp, hpx⟩ := hx
  refine ⟨p.map (Subalgebra.inclusion h).toRingHom, hp.map _, ?_⟩
  rw [Polynomial.eval₂_map]
  exact hpx

theorem le_normalization (B : Subalgebra k K) : B ≤ _root_.Desingularization.LogRegularModels.normalization B := by
  intro x hx
  apply Algebra.subset_adjoin
  show IsIntegral B ((⟨x, hx⟩ : B) : K)
  exact isIntegral_algebraMap (R := B) (A := K) (x := ⟨x, hx⟩)

theorem normalization_le {B S : Subalgebra k K} (hBS : B ≤ S) (hS : ∀ x, IsIntegral S x → x ∈ S) : _root_.Desingularization.LogRegularModels.normalization B ≤ S := by
  apply Algebra.adjoin_le
  intro x hx
  exact hS x (isIntegral_of_le hBS hx)

theorem mem_nonUnits_iff_mem_span {R : Subalgebra k K} (hl : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R) {x : K} :
    x ∈ _root_.Desingularization.LogRegularModels.nonUnits R ↔ x ∈ _root_.Desingularization.LogRegularModels.spanIn R (_root_.Desingularization.LogRegularModels.nonUnits R) := by
  constructor
  · intro hx
    exact Submodule.subset_span hx
  · intro hx
    induction hx using Submodule.span_induction with
    | mem y hy => exact hy
    | zero =>
      refine ⟨R.zero_mem, ?_⟩
      rintro ⟨-, h0, -⟩
      exact h0 rfl
    | add a b _ _ ha hb =>
      obtain ⟨haR, hau⟩ := ha
      obtain ⟨hbR, hbu⟩ := hb
      refine ⟨R.add_mem haR hbR, ?_⟩
      rintro ⟨-, hne, hinv⟩
      have ha' : a * (a + b)⁻¹ ∈ R := R.mul_mem haR hinv
      rcases hl _ ha' with ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩
      · apply hau
        refine ⟨haR, fun h => h1 (by rw [h, zero_mul]), ?_⟩
        have : a⁻¹ = (a + b)⁻¹ * (a * (a + b)⁻¹)⁻¹ := by
          rw [mul_inv, inv_inv, mul_left_comm, inv_mul_cancel₀ hne, mul_one]
        rw [this]
        exact R.mul_mem hinv h2
      · have hb' : 1 - a * (a + b)⁻¹ = b * (a + b)⁻¹ := by
          field_simp
          ring
        rw [hb'] at h1 h2
        apply hbu
        refine ⟨hbR, fun h => h1 (by rw [h, zero_mul]), ?_⟩
        have : b⁻¹ = (a + b)⁻¹ * (b * (a + b)⁻¹)⁻¹ := by
          rw [mul_inv, inv_inv, mul_left_comm, inv_mul_cancel₀ hne, mul_one]
        rw [this]
        exact R.mul_mem hinv h2
    | smul r a _ ha =>
      obtain ⟨haR, hau⟩ := ha
      have hra : r • a = (r : K) * a := rfl
      rw [hra]
      refine ⟨R.mul_mem r.2 haR, ?_⟩
      rintro ⟨-, hne, hinv⟩
      apply hau
      refine ⟨haR, fun h => hne (by rw [h, mul_zero]), ?_⟩
      have : a⁻¹ = (r : K) * ((r : K) * a)⁻¹ := by
        have hr : (r : K) ≠ 0 := fun h => hne (by rw [h, zero_mul])
        rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hr, one_mul]
      rw [this]
      exact R.mul_mem r.2 hinv

section
variable {X : ToricChart k K} {N : ℕ} {sg : ℤ} {R : Subalgebra k K} {D C : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (T : ToricChartData X N sg R D)
  (Tc : Finset (BasisIndex T.toToricBasis))

noncomputable abbrev generator (t : BasisIndex T.toToricBasis) : K := X.monomial (T.exponentVectors t)

theorem kind_ne_two_of_coordinates (hC : CoordinatesWithCenter T.toToricBasis Tc C R) : ∀ s ∈ Tc, originalKind s ≠ 2 := by
  obtain ⟨-, hne, -⟩ := hC
  intro s hs
  rcases s with i | j | l
  · show (0 : Fin 3) ≠ 2
    decide
  · show (1 : Fin 3) ≠ 2
    decide
  · exact absurd rfl (hne _ hs l)

theorem generator_mem_center (hC : CoordinatesWithCenter T.toToricBasis Tc C R) {t : BasisIndex T.toToricBasis} (ht : t ∈ Tc) : generator T t ∈ C R := by
  obtain ⟨-, -, hCR⟩ := hC
  rw [hCR]
  apply Submodule.subset_span
  exact ⟨T.exponentVectors t, ⟨t, ht, rfl⟩, rfl⟩

theorem generator_mem_nonUnits (t : BasisIndex T.toToricBasis) (ht : originalKind t ≠ 2) : generator T t ∈ _root_.Desingularization.LogRegularModels.nonUnits R := by
  rcases t with i | j | l
  · exact T.coordinate_nonunit i
  · exact T.unit_nonzero j
  · exact absurd rfl ht

theorem weight_zsmul (X : ToricChart k K) (z : ℤ) (v : Fin X.dim → ℤ) : X.weight (z • v) = z * X.weight v := by
  show X.weightHom (z • v) = z * X.weightHom v
  rw [map_zsmul, smul_eq_mul]

theorem generator_isUnitIn (hOK : GoodChart X) (t : BasisIndex T.toToricBasis) (ht : originalKind t = 2) : _root_.Desingularization.LogRegularModels.IsUnitIn R (generator T t) := by
  rcases t with i | j | l
  · exact absurd ht (by show (0 : Fin 3) ≠ 2; decide)
  · exact absurd ht (by show (1 : Fin 3) ≠ 2; decide)
  · unfold GoodChart at hOK
    obtain ⟨-, -, hT⟩ := hOK
    obtain ⟨-, -, hunit, -⟩ := hT N sg R D T
    have h := hunit (T.exponentVectors (.inr (.inr l))) (T.mem_maximal _)
    have hc : ∀ i, T.coordShifted i (T.exponentVectors (.inr (.inr l))) = 0 := fun i => by
      show T.coefficients (.inl i) (T.exponentVectors (.inr (.inr l))) = 0
      rw [T.dual]
      simp
    have hu : ∀ j, T.unitShifted j (T.exponentVectors (.inr (.inr l))) = 0 := fun j => by
      show T.coefficients (.inr (.inl j)) (T.exponentVectors (.inr (.inr l))) = 0
      rw [T.dual]
      simp
    simp only [hc, hu, zpow_zero, pow_zero, Finset.prod_const_one, mul_one, div_one] at h
    exact h

end

end Desingularization.WeakFactorization.ToricBasisUpdate
