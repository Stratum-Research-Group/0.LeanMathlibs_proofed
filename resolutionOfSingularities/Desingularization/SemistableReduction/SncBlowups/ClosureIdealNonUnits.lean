import Desingularization.SemistableReduction.SncBlowups.JacobianCriterionDefs
namespace Desingularization.SemistableReduction.SingularLocusIdeals.ChartBlowupGeneratesClosureIdeal
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Submodule

section
variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

theorem smul_eq_mul_of_le_one (J : Submodule R S) (hJ : J ≤ 1) (M : Submodule R S) :
    (J.comap (Algebra.linearMap R S)) • M = J * M := by
  apply le_antisymm
  · rw [Submodule.smul_le]
    intro r hr m hm
    rw [Algebra.smul_def]
    exact Submodule.mul_mem_mul hr hm
  · rw [Submodule.mul_le]
    intro a ha m hm
    obtain ⟨r, rfl⟩ := Submodule.mem_one.1 (hJ ha)
    rw [← Algebra.smul_def]
    exact Submodule.smul_mem_smul ha hm

theorem pow_smul_eq_pow_mul_of_le_one (J : Submodule R S) (hJ : J ≤ 1) (M : Submodule R S) (n : ℕ) :
    (J.comap (Algebra.linearMap R S)) ^ n • M = J ^ n * M := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Submodule.mul_smul, ih, smul_eq_mul_of_le_one J hJ, pow_succ', mul_assoc]

theorem exists_pow_mul_inf_le_pow_sub_mul [IsNoetherianRing R] (J M N : Submodule R S) (hJ : J ≤ 1) (hM : M.FG) (hSubmoduleLe : N ≤ M) :
    ∃ s, ∀ n ≥ s, J ^ n * M ⊓ N ≤ J ^ (n - s) * N := by
  have : Module.Finite R M := Module.Finite.iff_fg.2 hM
  obtain ⟨s, hs⟩ := Ideal.exists_pow_inf_eq_pow_smul (J.comap (Algebra.linearMap R S)) (N.comap M.subtype)
  refine ⟨s, fun n hn => ?_⟩
  calc J ^ n * M ⊓ N = Submodule.map M.subtype ((J.comap (Algebra.linearMap R S)) ^ n • ⊤ ⊓ N.comap M.subtype) := by
        rw [Submodule.map_inf _ M.injective_subtype, Submodule.map_smul'', Submodule.map_subtype_top,
          Submodule.map_comap_subtype, inf_eq_right.2 hSubmoduleLe, pow_smul_eq_pow_mul_of_le_one J hJ]
    _ = Submodule.map M.subtype ((J.comap (Algebra.linearMap R S)) ^ (n - s) •
          ((J.comap (Algebra.linearMap R S)) ^ s • ⊤ ⊓ N.comap M.subtype)) := by rw [hs n hn]
    _ ≤ (J.comap (Algebra.linearMap R S)) ^ (n - s) • N := by
        rw [Submodule.map_smul'']
        refine Submodule.smul_mono le_rfl ((Submodule.map_mono inf_le_right).trans ?_)
        rw [Submodule.map_comap_subtype, inf_eq_right.2 hSubmoduleLe]
    _ = J ^ (n - s) * N := pow_smul_eq_pow_mul_of_le_one J hJ N _

theorem fg_of_le_one [IsNoetherianRing R] (N : Submodule R S) (h : N ≤ 1) : N.FG := by
  have : IsNoetherian R (1 : Submodule R S) := by
    rw [Submodule.one_eq_span]; exact isNoetherian_span_of_finite R (Set.finite_singleton 1)
  exact isNoetherian_submodule.1 this N h

end

universe u
section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem mul_mem_nonUnits {ξ : Subalgebra k K} {r x : K} (hr : r ∈ ξ) (hx : x ∈ Desingularization.LogRegularModels.nonUnits ξ) : r * x ∈ Desingularization.LogRegularModels.nonUnits ξ := by
  obtain ⟨hx1, hx2⟩ := hx
  refine ⟨ξ.mul_mem hr hx1, fun ⟨_, h0, hi⟩ => hx2 ⟨hx1, right_ne_zero_of_mul h0, ?_⟩⟩
  have : x⁻¹ = r * (r * x)⁻¹ := by rw [mul_inv, mul_inv_cancel_left₀ (left_ne_zero_of_mul h0)]
  rw [this]; exact ξ.mul_mem hr hi

theorem zero_mem_nonUnits (ξ : Subalgebra k K) : (0 : K) ∈ Desingularization.LogRegularModels.nonUnits ξ := ⟨ξ.zero_mem, fun h => h.2.1 rfl⟩

theorem add_mem_nonUnits {ξ : Subalgebra k K} (hξ : IsLocalSubalgebra ξ) {x y : K} (hx : x ∈ Desingularization.LogRegularModels.nonUnits ξ) (hy : y ∈ Desingularization.LogRegularModels.nonUnits ξ) :
    x + y ∈ Desingularization.LogRegularModels.nonUnits ξ := by
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  refine ⟨ξ.add_mem hx1 hy1, fun ⟨_, h0, hi⟩ => ?_⟩
  rcases hξ (x * (x + y)⁻¹) (ξ.mul_mem hx1 hi) with h | h
  · rw [mul_comm] at h; exact (mul_mem_nonUnits hi ⟨hx1, hx2⟩).2 h
  · have e : 1 - x * (x + y)⁻¹ = (x + y)⁻¹ * y := by field_simp; ring
    rw [e] at h; exact (mul_mem_nonUnits hi ⟨hy1, hy2⟩).2 h

theorem isUnitIn_mul {R : Subalgebra k K} {a b : K} (ha : Desingularization.LogRegularModels.IsUnitIn R a) (hb : Desingularization.LogRegularModels.IsUnitIn R b) : Desingularization.LogRegularModels.IsUnitIn R (a * b) :=
  ⟨R.mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, by rw [mul_inv]; exact R.mul_mem ha.2.2 hb.2.2⟩

theorem isUnitIn_of_le {B ξ : Subalgebra k K} (h : B ≤ ξ) {a : K} (ha : Desingularization.LogRegularModels.IsUnitIn B a) : Desingularization.LogRegularModels.IsUnitIn ξ a :=
  ⟨h ha.1, ha.2.1, h ha.2.2⟩

theorem isUnit_of_isUnitIn {B : Subalgebra k K} {a : K} (ha : Desingularization.LogRegularModels.IsUnitIn B a) : IsUnit (⟨a, ha.1⟩ : B) :=
  IsUnit.of_mul_eq_one ⟨a⁻¹, ha.2.2⟩ (Subtype.ext (by simp [ha.2.1]))

theorem isLocalRing_of_isLocalSubalgebra {B : Subalgebra k K} (hB : IsLocalSubalgebra B) : IsLocalRing B := by
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self (fun a => ?_)
  rcases hB a a.2 with h | h
  · exact Or.inl (isUnit_of_isUnitIn h)
  · exact Or.inr (isUnit_of_isUnitIn h)

theorem mem_maximalIdeal_of_mem_nonUnits {B ξ : Subalgebra k K} [IsLocalRing B] (hBξ : B ≤ ξ) {x : K} (hx : x ∈ Desingularization.LogRegularModels.nonUnits ξ) (hxB : x ∈ B) :
    (⟨x, hxB⟩ : B) ∈ IsLocalRing.maximalIdeal B := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro h
  obtain ⟨w, hw⟩ := isUnit_iff_exists_inv.1 h
  have hw' : x * (w : K) = 1 := by simpa using congrArg Subtype.val hw
  apply hx.2
  refine ⟨hx.1, left_ne_zero_of_mul_eq_one hw', ?_⟩
  rw [inv_eq_of_mul_eq_one_right hw']; exact hBξ w.2

theorem isUnitIn_sub_of_mem_nonUnits {B ξ : Subalgebra k K} (hB : IsLocalSubalgebra B) (hBξ : B ≤ ξ) {t p : K} (ht : Desingularization.LogRegularModels.IsUnitIn B t)
    (hp : p ∈ Desingularization.LogRegularModels.nonUnits ξ) (hpB : p ∈ B) : Desingularization.LogRegularModels.IsUnitIn B (t - p) := by
  rcases hB (p * t⁻¹) (B.mul_mem hpB ht.2.2) with h | h
  · rw [mul_comm] at h; exact absurd (isUnitIn_of_le hBξ h) (mul_mem_nonUnits (hBξ ht.2.2) hp).2
  · have e : t - p = (1 - p * t⁻¹) * t := by field_simp [ht.2.1]
    rw [e]; exact isUnitIn_mul h ht

theorem mem_closureIdeal_iff {ξ B : Subalgebra k K} (h : B ≤ ξ) {x : K} : x ∈ closureIdeal ξ B ↔ x ∈ B ∧ x ∈ Desingularization.LogRegularModels.nonUnits ξ :=
  ⟨fun ⟨a, b⟩ => ⟨a, b h⟩, fun ⟨a, b⟩ => ⟨a, fun _ => b⟩⟩

theorem mem_closureIdeal_of_mem_span {ξ B : Subalgebra k K} (hξ : IsLocalSubalgebra ξ) (h : B ≤ ξ) {S : Set K} (hS : S ⊆ closureIdeal ξ B) :
    ∀ x ∈ Submodule.span B S, x ∈ closureIdeal ξ B := by
  intro x hx
  rw [mem_closureIdeal_iff h]
  induction hx using Submodule.span_induction with
  | mem x hx => exact (mem_closureIdeal_iff h).1 (hS hx)
  | zero => exact ⟨B.zero_mem, zero_mem_nonUnits ξ⟩
  | add x y _ _ a b => exact ⟨B.add_mem a.1 b.1, add_mem_nonUnits hξ a.2 b.2⟩
  | smul r x _ hx =>
    rw [Subalgebra.smul_def]
    exact ⟨B.mul_mem r.2 hx.1, mul_mem_nonUnits (h r.2) hx.2⟩

end
end Desingularization.SemistableReduction.SingularLocusIdeals.ChartBlowupGeneratesClosureIdeal
