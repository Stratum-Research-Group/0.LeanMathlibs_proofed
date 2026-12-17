import Desingularization.SemistableReduction.LevelModels.SpreadingOut.SpreadingOut
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.FunctionFieldForm
import Desingularization.SemistableReduction.GlobalPresentations.StablePresentations
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EquivariantBlowups.PresentationFamilies
import Desingularization.SemistableReduction.LogChartAlgebra.SubalgebraSpectrumAxioms
import Desingularization.SemistableReduction.SncBlowups.StableSncModelDefs
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.BareResidueField
import Mathlib.RingTheory.Valuation.LocalSubring
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelSubrings

theorem exists_pow_valuation_eq_algebraMap_of_aeval_eq_zero {F A : Type u} [Field F] [Field A] [Algebra F A] {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation A Γ) (x : A) (h0 : x ≠ 0) (P : Polynomial F) (hP : P ≠ 0) (hPx : Polynomial.aeval x P = 0) :
    ∃ t : ℕ, 0 < t ∧ ∃ a : F, a ≠ 0 ∧ v x ^ t = v (algebraMap F A a) := by
  classical
  set f : ℕ → A := fun i => algebraMap F A (P.coeff i) * x ^ i with hf
  have hsum : ∑ i ∈ Finset.range (P.natDegree + 1), f i = 0 := by
    rw [← hPx, Polynomial.aeval_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ => (Algebra.smul_def _ _).symm
  have main : ∀ i j : ℕ, i < j → v (f i) = v (f j) → v (f j) ≠ 0 →
      ∃ t : ℕ, 0 < t ∧ ∃ a : F, a ≠ 0 ∧ v x ^ t = v (algebraMap F A a) := by
    intro i j hij he hne
    have hxv : v x ≠ 0 := (Valuation.ne_zero_iff _).mpr h0
    have hfj : f j ≠ 0 := (Valuation.ne_zero_iff _).mp hne
    have hfi : f i ≠ 0 := (Valuation.ne_zero_iff _).mp (he ▸ hne)
    have haj : P.coeff j ≠ 0 := fun h => hfj (by simp [hf, h])
    have hai : P.coeff i ≠ 0 := fun h => hfi (by simp [hf, h])
    have hval : v (algebraMap F A (P.coeff i / P.coeff j)) = v x ^ (j - i) := by
      have hj' : j = (j - i) + i := by omega
      simp only [hf, map_mul, map_pow] at he
      rw [map_div₀, map_div₀, div_eq_iff ((Valuation.ne_zero_iff _).mpr ((map_ne_zero _).mpr haj))]
      have h3 : v x ^ j = v x ^ (j - i) * v x ^ i := by rw [← pow_add, ← hj']
      rw [h3, ← mul_assoc] at he
      rw [mul_right_cancel₀ (pow_ne_zero i hxv) he, mul_comm]
    exact ⟨j - i, by omega, _, div_ne_zero hai haj, hval.symm⟩
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image (Finset.range (P.natDegree + 1)) (fun i => v (f i))
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
  have hlead : v (f P.natDegree) ≠ 0 := by
    refine (Valuation.ne_zero_iff _).mpr (mul_ne_zero ?_ (pow_ne_zero _ h0))
    exact (map_ne_zero _).mpr (Polynomial.leadingCoeff_ne_zero.mpr hP)
  have hjne : v (f j) ≠ 0 := by
    have h := hmax P.natDegree (Finset.mem_range.mpr (Nat.lt_succ_self _))
    exact fun h' => hlead (le_antisymm (h' ▸ h) zero_le')
  by_contra hcon
  have hlt : ∀ i ∈ Finset.range (P.natDegree + 1) \ {j}, v (f i) < v (f j) := by
    intro i hi
    obtain ⟨hi1, hi2⟩ := Finset.mem_sdiff.mp hi
    have hij : i ≠ j := fun h => hi2 (Finset.mem_singleton.mpr h)
    refine lt_of_le_of_ne (hmax i hi1) fun he => hcon ?_
    rcases lt_or_gt_of_ne hij with h | h
    · exact main i j h he hjne
    · exact main j i h he.symm (he ▸ hjne)
  have h := Valuation.map_sum_eq_of_lt v hj hlt
  rw [hsum, map_zero] at h
  exact hjne h.symm

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem isIntegral_fieldRange_embedding (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (x : K) : IsIntegral L.incl.fieldRange x := by
  set F := L.incl.fieldRange
  have hE₀ : ∀ e ∈ g.E₀, algebraMap g.Eb K e ∈ F := fun e he => by
    obtain ⟨y, hy⟩ := L.base e (L.le he); exact RingHom.mem_fieldRange.mpr ⟨y, hy⟩
  let φ : g.E₀ →+* F := ((algebraMap g.Eb K).comp (algebraMap g.E₀ g.Eb)).codRestrict F (fun x => hE₀ x x.2)
  have hc : ∀ c : g.Eb, IsIntegral F (algebraMap g.Eb K c) := by
    intro c
    obtain ⟨P, hPm, hP⟩ := (g.algc c).isIntegral
    refine ⟨P.map φ, hPm.map φ, ?_⟩
    rw [Polynomial.eval₂_map]
    have hcomp : (algebraMap F K).comp φ = (algebraMap g.Eb K).comp (algebraMap g.E₀ g.Eb) :=
      RingHom.ext fun _ => rfl
    rw [hcomp, ← Polynomial.hom_eval₂, hP, map_zero]
  obtain ⟨n, c, f, rfl⟩ := L.gen x
  have hf : ∀ i, IsIntegral F (L.incl (f i)) := fun i =>
    isIntegral_algebraMap (x := (⟨L.incl (f i), RingHom.mem_fieldRange.mpr ⟨f i, rfl⟩⟩ : F))
  exact Subalgebra.sum_mem (integralClosure F K) fun i _ => Subalgebra.mul_mem _ (hc (c i)) (hf i)

theorem exists_pow_valuation_eq_formField (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] (V : Valuation K Γ) (x : K)
    (hx : x ≠ 0) : ∃ t : ℕ, 0 < t ∧ ∃ y : L.formField, y ≠ 0 ∧ V x ^ t = V (L.incl y) := by
  obtain ⟨P, hPm, hP⟩ := Desingularization.SemistableReduction.LevelSubrings.isIntegral_fieldRange_embedding L x
  obtain ⟨t, ht, a, ha, hva⟩ := Desingularization.SemistableReduction.LevelSubrings.exists_pow_valuation_eq_algebraMap_of_aeval_eq_zero V x hx P hPm.ne_zero (by rw [Polynomial.aeval_def]; exact hP)
  obtain ⟨y, hy⟩ := RingHom.mem_fieldRange.mp a.2
  refine ⟨t, ht, y, fun h => ha (Subtype.ext (by rw [← hy, h, map_zero]; rfl)), ?_⟩
  rw [hva, hy]; rfl

theorem exists_pow_valuation_eq_functionField (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] (V : Valuation g.Eb Γ) (c : g.Eb)
    (hc : c ≠ 0) : ∃ t : ℕ, 0 < t ∧ ∃ a : g.E₀, a ≠ 0 ∧ V c ^ t = V (a : g.Eb) := by
  obtain ⟨P, hP0, hP⟩ := g.algc c
  exact Desingularization.SemistableReduction.LevelSubrings.exists_pow_valuation_eq_algebraMap_of_aeval_eq_zero V c hc P hP0 hP
end

end Desingularization.SemistableReduction.LevelSubrings
