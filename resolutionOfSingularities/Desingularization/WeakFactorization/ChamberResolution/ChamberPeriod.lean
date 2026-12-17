import Desingularization.WeakFactorization.ToricPointHypotheses
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.ChamberResolution
open Desingularization.SemistableReduction.BallPresentations

universe u
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

theorem mem_degree_iff {F : GradedExtension k K L} {n : ℤ} {x : L} : x ∈ F.homogeneousPart n ↔ ∃ g, x = F.embedding g * F.gradingElement ^ n := by
  show x ∈ F.grading.pc (fun _ => n) ↔ _
  exact F.mem_grading_iff n x

theorem parameter_ne_zero (F : GradedExtension k K L) : F.gradingElement ≠ 0 := by
  intro h
  apply F.transcendental
  rw [h]
  exact isAlgebraic_zero

theorem inv_mem_degree {F : GradedExtension k K L} {a : ℤ} {x : L} (hx : x ∈ F.homogeneousPart a) : x⁻¹ ∈ F.homogeneousPart (-a) := by
  obtain ⟨g, rfl⟩ := mem_degree_iff.mp hx
  refine mem_degree_iff.mpr ⟨g⁻¹, ?_⟩
  rw [mul_inv, map_inv₀, zpow_neg]

theorem pow_mem_degree {F : GradedExtension k K L} {a : ℤ} {x : L} (hx : x ∈ F.homogeneousPart a) (m : ℕ) : x ^ m ∈ F.homogeneousPart (m * a) := by
  obtain ⟨g, rfl⟩ := mem_degree_iff.mp hx
  refine mem_degree_iff.mpr ⟨g ^ m, ?_⟩
  rw [mul_pow, map_pow, ← zpow_natCast (F.gradingElement ^ a), ← zpow_mul, mul_comm a]

theorem exists_period (F : GradedExtension k K L) (C : Chamber F) : ∃ N : ℕ, 0 < N ∧
    ∀ A ∈ C.charts, ∃ h ∈ A, h ≠ 0 ∧ h⁻¹ ∈ A ∧ h ∈ F.homogeneousPart N := by
  classical
  have key : ∀ A ∈ C.charts, ∃ m : ℕ, 0 < m ∧
      ∃ u ∈ A, u ≠ 0 ∧ u⁻¹ ∈ A ∧ u ∈ F.homogeneousPart m := by
    intro A hA
    obtain ⟨h, hA', h0, hinv, n, hn, hdeg⟩ := C.exists_homogeneous_unit A hA
    refine ⟨n.natAbs, Int.natAbs_pos.mpr hn, ?_⟩
    rcases le_or_gt 0 n with hle | hlt
    · refine ⟨h, hA', h0, hinv, ?_⟩
      rwa [Int.natAbs_of_nonneg hle]
    · refine ⟨h⁻¹, hinv, inv_ne_zero h0, by rwa [inv_inv], ?_⟩
      have := inv_mem_degree hdeg
      rwa [Int.ofNat_natAbs_of_nonpos hlt.le]
  choose! m hm0 hu using key
  have hfin : C.charts.Finite := C.cover.1
  refine ⟨∏ A ∈ hfin.toFinset, m A, ?_, ?_⟩
  · exact Finset.prod_pos fun A hA => hm0 A (hfin.mem_toFinset.mp hA)
  · intro A hA
    obtain ⟨q, hq⟩ : m A ∣ ∏ A ∈ hfin.toFinset, m A :=
      Finset.dvd_prod_of_mem m (hfin.mem_toFinset.mpr hA)
    obtain ⟨u, huA, hu0, huinv, hudeg⟩ := hu A hA
    refine ⟨u ^ q, pow_mem huA q, pow_ne_zero q hu0, ?_, ?_⟩
    · rw [← inv_pow]
      exact pow_mem huinv q
    · have := pow_mem_degree hudeg q
      rw [hq]
      convert this using 2
      push_cast
      ring

noncomputable def chamberPeriod (F : GradedExtension k K L) (C : Chamber F) : ℕ := by
  classical exact Nat.find (exists_period F C)

theorem chamberPeriod_spec (F : GradedExtension k K L) (C : Chamber F) : 0 < chamberPeriod F C ∧
    ∀ A ∈ C.charts, ∃ h ∈ A, h ≠ 0 ∧ h⁻¹ ∈ A ∧ h ∈ F.homogeneousPart (chamberPeriod F C) := by
  unfold chamberPeriod
  convert Nat.find_spec (exists_period F C)

theorem chamberPeriod_eq_one (F : GradedExtension k K L) (C : Chamber F)
    (hf : ∀ A ∈ C.charts, ∃ t ∈ A, t ≠ 0 ∧ t⁻¹ ∈ A ∧ t ∈ F.homogeneousPart 1) : chamberPeriod F C = 1 := by
  have hspec := chamberPeriod_spec F C
  refine le_antisymm ?_ hspec.1
  unfold chamberPeriod
  convert Nat.find_min' (exists_period F C) ⟨one_pos, hf⟩

end Desingularization.WeakFactorization.ChamberResolution
