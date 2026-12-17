import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.UntiltKernel
import Mathlib.RingTheory.Valuation.LocalSubring
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.UntiltPoint
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} [Algebra k (WittVector p O)]

theorem seminorm_nonneg (P : UntiltPoint V k K) (x : K) : 0 ≤ P.seminorm x := by
  unfold UntiltPoint.seminorm; split_ifs <;> simp

theorem seminorm_mul (hCy : UntiltFieldIsValued V) (P : UntiltPoint V k K) {x y : K} (hx : x ∈ P.R) (hy : y ∈ P.R) :
    P.seminorm (x * y) = P.seminorm x * P.seminorm y := by
  unfold UntiltPoint.seminorm
  rw [dif_pos (P.R.mul_mem hx hy), dif_pos hx, dif_pos hy]
  have : (⟨x * y, P.R.mul_mem hx hy⟩ : P.R) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
  rw [this, map_mul, (hCy P.ξ P.dist).2.2.1]
  push_cast; rfl

theorem seminorm_add_le_max (hCy : UntiltFieldIsValued V) (P : UntiltPoint V k K) {x y : K} (hx : x ∈ P.R) (hy : y ∈ P.R) :
    P.seminorm (x + y) ≤ max (P.seminorm x) (P.seminorm y) := by
  unfold UntiltPoint.seminorm
  rw [dif_pos (P.R.add_mem hx hy), dif_pos hx, dif_pos hy]
  have : (⟨x + y, P.R.add_mem hx hy⟩ : P.R) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
  rw [this, map_add]
  have h := (hCy P.ξ P.dist).2.2.2.1 (P.η ⟨x, hx⟩) (P.η ⟨y, hy⟩)
  have h' : ((untiltFieldNorm V P.ξ (P.η ⟨x, hx⟩ + P.η ⟨y, hy⟩) : NNReal) : ℝ) ≤
      ((max (untiltFieldNorm V P.ξ (P.η ⟨x, hx⟩)) (untiltFieldNorm V P.ξ (P.η ⟨y, hy⟩)) : NNReal) : ℝ) := by
    exact_mod_cast h
  simpa using h'

theorem seminorm_one (hCy : UntiltFieldIsValued V) (P : UntiltPoint V k K) : P.seminorm 1 = 1 := by
  haveI := (hCy P.ξ P.dist).2.1
  have h1 : P.seminorm 1 = P.seminorm 1 * P.seminorm 1 := by rw [← seminorm_mul hCy P P.R.one_mem P.R.one_mem, one_mul]
  have h0 : P.seminorm 1 ≠ 0 := by
    unfold UntiltPoint.seminorm
    rw [dif_pos P.R.one_mem]
    have : (⟨1, P.R.one_mem⟩ : P.R) = 1 := rfl
    rw [this, map_one]
    intro h
    have h2 : untiltFieldNorm V P.ξ 1 = 0 := by exact_mod_cast h
    exact one_ne_zero (((hCy P.ξ P.dist).2.2.2.2.1 1).1 h2)
  have := mul_left_cancel₀ h0 (h1.symm.trans (mul_one _).symm).symm
  linarith [this]

theorem untiltRingNorm_le_one (hCy : UntiltFieldIsValued V) {ξ : WittVector p O} (hd : IsDistinguished V ξ) (x : UntiltRing V ξ) :
    untiltRingNorm V ξ x ≤ 1 := by
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [(hCy ξ hd).1]
  exact (ChartDistanceProperties.untiltNormIsValuation V ξ hd).2.2.2.2.2.1 w

theorem inv_mem_support_of_seminorm_eq_one (hCy : UntiltFieldIsValued V) (P : UntiltPoint V k K) {x : K} (hx : x ∈ P.R) (h1 : P.seminorm x = 1) :
    x ≠ 0 ∧ x⁻¹ ∈ P.R ∧ P.seminorm x⁻¹ = 1 := by
  have hη : P.η ⟨x, hx⟩ ≠ 0 := by
    intro h0
    unfold UntiltPoint.seminorm at h1
    rw [dif_pos hx, h0, ((hCy P.ξ P.dist).2.2.2.2.1 0).2 rfl] at h1
    norm_num at h1
  have hU : IsUnitIn P.R x := by
    by_contra hn; exact hη ((P.ker ⟨x, hx⟩).2 hn)
  obtain ⟨-, hx0, hxi⟩ := hU
  refine ⟨hx0, hxi, ?_⟩
  have := seminorm_mul hCy P hx hxi
  rw [mul_inv_cancel₀ hx0, seminorm_one hCy P, h1, one_mul] at this
  exact this.symm

theorem eq_one_of_mul_eq_one_of_le_one (a b : ℝ) (ha : 0 ≤ a) (hb1 : b ≤ 1) (hab : a * b = 1) (ha1 : a ≤ 1) :
    a = 1 := by
  nlinarith

def integerSubalgebra (hCy : UntiltFieldIsValued V) (P : UntiltPoint V k K) : Subalgebra k K where
  carrier := {x | x ∈ P.R ∧ P.seminorm x ≤ 1}
  mul_mem' := fun {x y} hx hy => ⟨P.R.mul_mem hx.1 hy.1, by
    rw [seminorm_mul hCy P hx.1 hy.1]
    exact mul_le_one₀ hx.2 (seminorm_nonneg P y) hy.2⟩
  add_mem' := fun {x y} hx hy => ⟨P.R.add_mem hx.1 hy.1, (seminorm_add_le_max hCy P hx.1 hy.1).trans (max_le hx.2 hy.2)⟩
  algebraMap_mem' := fun a => ⟨P.R.algebraMap_mem a, by
    unfold UntiltPoint.seminorm
    rw [dif_pos (P.R.algebraMap_mem a)]
    have : (⟨algebraMap k K a, P.R.algebraMap_mem a⟩ : P.R) = algebraMap k P.R a := rfl
    rw [this, AlgHom.commutes, IsScalarTower.algebraMap_apply k (UntiltRing V P.ξ) (UntiltField V P.ξ),
      (hCy P.ξ P.dist).2.2.2.2.2.1]
    exact_mod_cast untiltRingNorm_le_one hCy P.dist _⟩

theorem integerSubalgebra_isUnit_iff_seminorm_eq_one (hCy : UntiltFieldIsValued V) (P : UntiltPoint V k K) (y : integerSubalgebra hCy P) : IsUnit y ↔ P.seminorm y = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have e : ((u : integerSubalgebra hCy P) : K) * ((u⁻¹ : (integerSubalgebra hCy P)ˣ) : integerSubalgebra hCy P) = 1 := by
      exact congrArg Subtype.val u.mul_inv
    have h := seminorm_mul hCy P (u : integerSubalgebra hCy P).2.1 (u⁻¹ : (integerSubalgebra hCy P)ˣ).1.2.1
    rw [e, seminorm_one hCy P] at h
    exact eq_one_of_mul_eq_one_of_le_one _ _ (seminorm_nonneg P _) ((u⁻¹ : (integerSubalgebra hCy P)ˣ).1.2.2) h.symm (u : integerSubalgebra hCy P).2.2
  · intro h1
    obtain ⟨hx0, hxi, hv⟩ := inv_mem_support_of_seminorm_eq_one hCy P y.2.1 h1
    exact IsUnit.of_mul_eq_one (⟨(y : K)⁻¹, hxi, hv.le⟩ : integerSubalgebra hCy P) (Subtype.ext (mul_inv_cancel₀ hx0))

instance instIsLocalRingIntegerSubalgebra (hCy : UntiltFieldIsValued V) (P : UntiltPoint V k K) : IsLocalRing (integerSubalgebra hCy P) := by
  have : Nontrivial (integerSubalgebra hCy P) := ⟨⟨0, 1, fun h => zero_ne_one (congrArg Subtype.val h)⟩⟩
  refine IsLocalRing.of_nonunits_add ?_
  intro a b ha hb
  have hlt : ∀ x : integerSubalgebra hCy P, x ∈ nonunits (integerSubalgebra hCy P) → P.seminorm x < 1 := fun x hx =>
    lt_of_le_of_ne x.2.2 (fun h => hx ((integerSubalgebra_isUnit_iff_seminorm_eq_one hCy P x).2 h))
  intro hu
  have h := (integerSubalgebra_isUnit_iff_seminorm_eq_one hCy P _).1 hu
  have h2 : P.seminorm ((a : K) + b) ≤ max (P.seminorm a) (P.seminorm b) := seminorm_add_le_max hCy P a.2.1 b.2.1
  have h3 : P.seminorm ((a + b : integerSubalgebra hCy P) : K) < 1 := lt_of_le_of_lt h2 (max_lt (hlt a ha) (hlt b hb))
  rw [h] at h3; exact lt_irrefl _ h3

end
end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.UntiltPoint
