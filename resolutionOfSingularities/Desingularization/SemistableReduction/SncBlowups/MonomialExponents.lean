import Desingularization.SemistableReduction.SncBlowups.RestrictToClosure
open scoped BigOperators
namespace Desingularization.SemistableReduction.SingularLocusIdeals.ExistsSncLogCoordOfResidue
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem le_of_mem_spec {S ξ' : Subalgebra k K} (h : ξ' ∈ Desingularization.LogRegularModels.spec S) : S ≤ ξ' := by
  obtain ⟨p, _, rfl⟩ := h
  intro x hx
  exact Algebra.subset_adjoin (Or.inl hx)

theorem mul_mem_nonUnits {R : Subalgebra k K} {a b : K} (ha : a ∈ R) (hb : b ∈ Desingularization.LogRegularModels.nonUnits R) : a * b ∈ Desingularization.LogRegularModels.nonUnits R :=
  ⟨mul_mem ha hb.1, fun hu => hb.2 (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.IsUnitIn.of_mul_left (by rwa [mul_comm] at hu) hb.1 ha)⟩

theorem isUnitIn_pow {R : Subalgebra k K} {a : K} (ha : Desingularization.LogRegularModels.IsUnitIn R a) (n : ℕ) : Desingularization.LogRegularModels.IsUnitIn R (a ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    exact Desingularization.SemistableReduction.BirationalAlgebra.Localizations.IsUnitIn.mul ih ha

theorem isUnitIn_prod {R : Subalgebra k K} {ι : Type*} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, Desingularization.LogRegularModels.IsUnitIn R (f i)) :
    Desingularization.LogRegularModels.IsUnitIn R (∏ i ∈ s, f i) :=
  Finset.prod_induction f (Desingularization.LogRegularModels.IsUnitIn R) (fun _ _ => Desingularization.SemistableReduction.BirationalAlgebra.Localizations.IsUnitIn.mul) (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isUnitIn_one R) h

theorem prod_zpow_eq_prod_zpow_sub_single_mul {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) (i : Fin r) :
    ((∏ j, e j ^ a j : Kˣ) : K) = ((∏ j, e j ^ (a - Pi.single i 1 : Fin r → ℤ) j : Kˣ) : K) * (e i : K) := by
  rw [← prod_zpow_single_eq e i, ← Units.val_mul, ← Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  rw [← zpow_add]
  congr 1
  simp

theorem exponent_pos_of_radical_eq (hS : SncLogCoordProperties k) {S : Subalgebra k K} {π : Set K}
    (C : Desingularization.LogRegularModels.LogCoordinates S π) (hE : IsEssentiallyFiniteType S) (hC : IsSncLogCoord C) {m : K} (hm : m ∈ S)
    (hrad : Desingularization.LogRegularModels.radical S π = Desingularization.LogRegularModels.radical S {m}) (a : Fin C.r → ℕ) (hu : Desingularization.LogRegularModels.IsUnitIn S (m / ∏ i, (C.e i : K) ^ a i)) :
    ∀ i, 0 < a i := by
  intro i
  by_contra hi
  have hai : a i = 0 := by omega
  obtain ⟨ξ', hξ', hcl, hU, -, -⟩ := hS.face C hE hC {i} ∅
  have hle := le_of_mem_spec hξ'
  have hvi : (C.e i : K) ∈ Desingularization.LogRegularModels.nonUnits ξ' := by
    have : (C.e i : K) ∈ closureIdeal ξ' S := by
      rw [hcl]
      exact Submodule.subset_span (Or.inl ⟨i, by simp, rfl⟩)
    exact this.2 hle
  have hP : Desingularization.LogRegularModels.IsUnitIn ξ' (∏ j, (C.e j : K) ^ a j) := by
    apply isUnitIn_prod
    intro j _
    by_cases hj : j = i
    · subst hj
      rw [hai, pow_zero]
      exact Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isUnitIn_one _
    · exact isUnitIn_pow (hU j (by simpa using hj)) _
  have hmU : Desingularization.LogRegularModels.IsUnitIn ξ' m := by
    have e : m = (m / ∏ j, (C.e j : K) ^ a j) * ∏ j, (C.e j : K) ^ a j := by
      rw [div_mul_cancel₀ _ hP.2.1]
    rw [e]
    exact Desingularization.SemistableReduction.BirationalAlgebra.Localizations.IsUnitIn.mul (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.IsUnitIn.mono hle hu) hP
  obtain ⟨a0, ha0, hmax, hrad0⟩ := C.bdry
  have ha0i : 1 ≤ a0 i := by
    obtain ⟨n, hn⟩ := hmax (Pi.single i 1) ((hC _).2 (fun j => by
      by_cases hj : j = i
      · subst hj
        simp
      · simp [hj]))
    have h1 := (hC _).1 hn i
    have h2 := (hC _).1 ha0 i
    rw [Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same] at h1
    simp only [nsmul_eq_mul] at h1
    by_contra h3
    have : a0 i = 0 := by omega
    rw [this, mul_zero] at h1
    omega
  have hmr : m ∈ Desingularization.LogRegularModels.radical S {((∏ j, C.e j ^ a0 j : Kˣ) : K)} := by
    rw [← hrad0, hrad]
    exact ⟨hm, 1, by rw [pow_one]; exact Submodule.subset_span rfl⟩
  obtain ⟨-, n, hn⟩ := hmr
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.1 hn
  have hb : a0 - Pi.single i 1 ∈ C.Q := (hC _).2 (fun j => by
    by_cases hj : j = i
    · subst hj
      simp
      omega
    · simp [hj]
      exact (hC _).1 ha0 j)
  have hM := Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.EtaleLogCharts.laurentMonomial_mem C hb
  rw [Subalgebra.smul_def, prod_zpow_eq_prod_zpow_sub_single_mul _ _ i, smul_eq_mul, ← mul_assoc] at hs
  have : m ^ n ∈ Desingularization.LogRegularModels.nonUnits ξ' := by
    rw [← hs]
    exact mul_mem_nonUnits (hle (mul_mem s.2 hM)) hvi
  exact this.2 (isUnitIn_pow hmU n)

end Desingularization.SemistableReduction.SingularLocusIdeals.ExistsSncLogCoordOfResidue
