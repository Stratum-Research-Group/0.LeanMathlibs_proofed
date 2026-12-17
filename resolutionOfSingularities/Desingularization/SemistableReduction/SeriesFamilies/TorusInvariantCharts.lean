import Desingularization.SemistableReduction.SeriesFamilies.MultiplicativeFormalGroupLaw
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.HasTorusPresentations
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {j : ℕ}

lemma coeff_character_mem (A : Subalgebra k K) {n : ℕ} (L : Fin n → ℤ) (d : Fin n →₀ ℕ) : coeff d (character K L) ∈ A := by
  rw [coeff_character]
  exact intCast_mem A _

lemma hasCoeffsIn_mul {σ : Type} (R : Subalgebra k K) {F G : MvPowerSeries σ K} (hF : HasCoeffsIn (R : Set K) F)
    (hG : HasCoeffsIn (R : Set K) G) : HasCoeffsIn (R : Set K) (F * G) := by
  classical
  intro d
  rw [coeff_mul]
  exact Subalgebra.sum_mem _ fun x _ => Subalgebra.mul_mem _ (hF _) (hG _)

theorem mapsToUnitMultiple_of_isHomogeneous {G : Desingularization.LogRegularModels.TorusGrading k K j} {p : LocalPresentation k K} (hp : IsTorusPresentation G p) (f : K) (hf : Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous G f) :
    BallFamilies.MapsToUnitMultiple ((⊥ : Subalgebra k K) : Set K) p.τ f := by
  obtain ⟨h, hτ⟩ := exists_expand_eq_of_isTorusPresentation hp
  obtain ⟨l, hl⟩ := hf
  exact ⟨character K _, fun d => coeff_character_mem ⊥ _ d, constantCoeff_character K _, hτ l f hl⟩

theorem hasCoeffsIn_expand_of_isInvariant (hG : BirationalAlgebra.GradingProperties k) {G : Desingularization.LogRegularModels.TorusGrading k K j} {p : LocalPresentation k K} (hp : IsTorusPresentation G p)
    {A : Subalgebra k K} (hA : G.IsInvariant A) : ∀ a ∈ A, HasCoeffsIn (A : Set K) (p.τ a) := by
  obtain ⟨h, hτ⟩ := exists_expand_eq_of_isTorusPresentation hp
  intro a ha d
  obtain ⟨s, c, hc, rfl⟩ := hG.decomp hA ha
  rw [map_sum, map_sum]
  refine Subalgebra.sum_mem _ fun l _ => ?_
  rw [hτ l _ (hc l).1, coeff_C_mul]
  exact Subalgebra.mul_mem _ (hc l).2 (coeff_character_mem A _ d)

theorem preservesCoeffs_of_isLocalizationOf (hG : BirationalAlgebra.GradingProperties k) (hS : CoeffSpanProperties k) {G : Desingularization.LogRegularModels.TorusGrading k K j} {p : LocalPresentation k K}
    (hp : IsTorusPresentation G p) {A R : Subalgebra k K} (hA : G.IsInvariant A) (hAR : IsLocalizationOf A R) :
    PreservesCoeffs p.τ (R : Set K) := by
  intro x hx
  obtain ⟨a, ha, b, hb, hbU, rfl⟩ := hAR.2 x hx
  have hτa : HasCoeffsIn (R : Set K) (p.τ a) := fun d => hAR.1 (hasCoeffsIn_expand_of_isInvariant hG hp hA a ha d)
  have hτb : HasCoeffsIn (R : Set K) (p.τ b) := fun d => hAR.1 (hasCoeffsIn_expand_of_isInvariant hG hp hA b hb d)
  have hcc : Desingularization.LogRegularModels.IsUnitIn R (constantCoeff (p.τ b)) := by
    rw [p.id0]
    exact hbU
  obtain ⟨hinv, hmul⟩ := hS.coefIn_inv hτb hcc
  have hb0 : b ≠ 0 := hbU.2.1
  have e : p.τ b⁻¹ = (p.τ b)⁻¹ := by
    have h1 : p.τ b⁻¹ * p.τ b = 1 := by rw [← map_mul, inv_mul_cancel₀ hb0, map_one]
    calc p.τ b⁻¹ = p.τ b⁻¹ * (p.τ b * (p.τ b)⁻¹) := by rw [hmul, mul_one]
      _ = (p.τ b)⁻¹ := by rw [← mul_assoc, h1, one_mul]
  rw [div_eq_mul_inv, map_mul, e]
  exact hasCoeffsIn_mul R hτa hinv

theorem preservesCoeffs_of_isCoveredByInvariantCharts (hB : BirationalAlgebra.SubalgebraSpectrumProperties k) (hG : BirationalAlgebra.GradingProperties k) (hS : CoeffSpanProperties k) {G : Desingularization.LogRegularModels.TorusGrading k K j}
    {p : LocalPresentation k K} {V : Desingularization.LogRegularModels.Model k K} (hp : IsTorusPresentation G p) (hV : G.IsCoveredByInvariantCharts V) :
    ∀ R ∈ V, PreservesCoeffs p.τ (R : Set K) := by
  intro R hR
  obtain ⟨A, -, hA, hRA, -⟩ := hV R hR
  exact preservesCoeffs_of_isLocalizationOf hG hS hp hA (hB.spec_iff.mp hRA).2

lemma spanIn_spanIn {A R : Subalgebra k K} (h : A ≤ R) (S : Set K) : Desingularization.LogRegularModels.spanIn R (Desingularization.LogRegularModels.spanIn A S) = Desingularization.LogRegularModels.spanIn R S := by
  unfold Desingularization.LogRegularModels.spanIn
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    intro x hx
    refine Submodule.span_induction (p := fun x _ => x ∈ (Submodule.span R S : Set K))
      (fun y hy => Submodule.subset_span hy) (by simp) (fun _ _ _ _ h1 h2 => add_mem h1 h2) ?_ hx
    intro a y _ hy
    have : a • y = (⟨a, h a.2⟩ : R) • y := rfl
    rw [this]
    exact Submodule.smul_mem _ _ hy
  · exact Submodule.span_mono Submodule.subset_span

end
end Desingularization.SemistableReduction.BallFamilies.HasTorusPresentations
