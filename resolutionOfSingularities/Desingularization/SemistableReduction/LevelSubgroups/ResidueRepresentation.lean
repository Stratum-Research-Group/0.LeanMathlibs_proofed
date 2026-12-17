import Desingularization.SemistableReduction.LevelSubgroups.InvariantApproximationBySums
open MvPolynomial

universe u
noncomputable section
namespace Desingularization.SemistableReduction.AnalyticFrames.InvariantSubringReduction
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames Desingularization.SemistableReduction.AnalyticFrames

lemma linearSubst_linearSubst {R : Type u} [CommRing R] {M : ℕ} (g g' : Matrix (Fin M) (Fin M) R) (G : MvPolynomial (Fin M) R) :
    linearSubst g (linearSubst g' G) = linearSubst (g' * g) G := by
  have : (linearSubst g).comp (linearSubst g') = linearSubst (g' * g) := by
    apply MvPolynomial.algHom_ext
    intro a
    simp only [AlgHom.comp_apply, linearSubst, aeval_X, map_sum, map_mul, aeval_C, Matrix.mul_apply,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun l _ => ?_
    simp only [algebraMap_eq, map_mul]; ring
  exact congrArg (fun f => f G) this

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : FrameSetting k p η j)

lemma eq_of_evalResidueFrame_linearSubst_X_eq (ρ ρ' : Matrix (Fin U.M) (Fin U.M) (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K'))
    (h : ∀ a, evalResidueFrame U (linearSubst ρ (X a)) = evalResidueFrame U (linearSubst ρ' (X a))) : ρ = ρ' := by
  refine Matrix.ext fun a b => ?_
  have h1 : ∑ l, C (ρ a l - ρ' a l) * X l ∈ U.I := by
    rw [mem_residueIdeal_iff]
    have e : ∑ l, C (ρ a l - ρ' a l) * (X l : MvPolynomial (Fin U.M) (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K')) =
        linearSubst ρ (X a) - linearSubst ρ' (X a) := by
      simp only [linearSubst, aeval_X, map_sub, sub_mul, Finset.sum_sub_distrib]
    rw [e, map_sub, h a, sub_self]
  have := congrFun (eq_zero_of_sum_C_mul_X_mem_residueIdeal U _ h1) b
  exact sub_eq_zero.1 this

variable (A : DeckGroupExhaustion U)

open Classical in
def residueFrameMatrix (δ : U.AA ≃+* U.AA) : Matrix (Fin U.M) (Fin U.M) (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K') :=
  if h : δ ∈ A.Γ then Classical.choose (exists_isUnitriangular_residueRingMap_eq_linearSubst U (A.grp.iso δ h) (A.grp.base δ h) (A.grp.apply_embedding δ h)) else 1

lemma residueFrameMatrix_isUnitriangular_and_linearSubst {δ : U.AA ≃+* U.AA} (h : δ ∈ A.Γ) : IsUnitriangular (residueFrameMatrix U A δ) ∧
    ∀ G, residueRingMap U δ (A.grp.iso δ h) (evalResidueFrame U G) = evalResidueFrame U (linearSubst (residueFrameMatrix U A δ) G) := by
  rw [residueFrameMatrix, dif_pos h]
  exact Classical.choose_spec (exists_isUnitriangular_residueRingMap_eq_linearSubst U (A.grp.iso δ h) (A.grp.base δ h) (A.grp.apply_embedding δ h))

lemma residueFrameMatrix_mul {δ ε : U.AA ≃+* U.AA} (hδ : δ ∈ A.Γ) (hε : ε ∈ A.Γ) :
    residueFrameMatrix U A (δ * ε) = residueFrameMatrix U A ε * residueFrameMatrix U A δ := by
  have hδε := A.Γ.mul_mem hδ hε
  apply eq_of_evalResidueFrame_linearSubst_X_eq U
  intro a
  rw [← (residueFrameMatrix_isUnitriangular_and_linearSubst U A hδε).2, ← linearSubst_linearSubst, ← (residueFrameMatrix_isUnitriangular_and_linearSubst U A hδ).2, ← (residueFrameMatrix_isUnitriangular_and_linearSubst U A hε).2]
  exact residueRingMap_mul U _ _ _ _

lemma residueFrameMatrix_one : residueFrameMatrix U A 1 = 1 := by
  apply eq_of_evalResidueFrame_linearSubst_X_eq U
  intro a
  rw [← (residueFrameMatrix_isUnitriangular_and_linearSubst U A A.Γ.one_mem).2, linearSubst_one]
  exact residueRingMap_one U _

lemma residueRingMap_eq_self_of_residueFrameMatrix_eq_one {θ : U.AA ≃+* U.AA} (hθ : θ ∈ A.Γ) (h : residueFrameMatrix U A θ = 1) (r : residueRing U) :
    residueRingMap U θ (A.grp.iso θ hθ) r = r := by
  obtain ⟨y, rfl⟩ := reduction_surjective U r
  obtain ⟨Gb, hGb⟩ := exists_evalResidueFrame_eq_reduction U y
  rw [← hGb, (residueFrameMatrix_isUnitriangular_and_linearSubst U A hθ).2, h, linearSubst_one]

lemma eq_one_of_residueFrameMatrix_eq_one {θ : U.AA ≃+* U.AA} (hθ : θ ∈ A.Γ) (h : residueFrameMatrix U A θ = 1) : θ = 1 := by
  by_contra hne
  have h1 := one_mem_span_residueRingMap_sub_of_isFree U (A.grp.iso θ hθ) (A.grp.free θ hθ hne)
  have h2 : Set.range (fun r : residueRing U => residueRingMap U θ (A.grp.iso θ hθ) r - r) = {0} := by
    ext r; simp [residueRingMap_eq_self_of_residueFrameMatrix_eq_one U A hθ h]
  rw [h2, Ideal.span_singleton_eq_bot.2 rfl, Ideal.mem_bot] at h1
  exact one_ne_zero h1

lemma eq_of_residueFrameMatrix_eq {δ ε : U.AA ≃+* U.AA} (hδ : δ ∈ A.Γ) (hε : ε ∈ A.Γ) (h : residueFrameMatrix U A δ = residueFrameMatrix U A ε) : δ = ε := by
  have hε' := A.Γ.inv_mem hε
  have : residueFrameMatrix U A (δ * ε⁻¹) = 1 := by
    rw [residueFrameMatrix_mul U A hδ hε', h, ← residueFrameMatrix_mul U A hε hε', mul_inv_cancel, residueFrameMatrix_one]
  have := eq_one_of_residueFrameMatrix_eq_one U A (A.Γ.mul_mem hδ hε') this
  exact mul_inv_eq_one.1 this

def residueRepresentation : A.Γ →* GL (Fin U.M) (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K') where
  toFun δ := ⟨residueFrameMatrix U A (δ⁻¹ : A.Γ), residueFrameMatrix U A δ, by
      rw [Subgroup.coe_inv, ← residueFrameMatrix_mul U A δ.2 (A.Γ.inv_mem δ.2), mul_inv_cancel, residueFrameMatrix_one],
    by rw [Subgroup.coe_inv, ← residueFrameMatrix_mul U A (A.Γ.inv_mem δ.2) δ.2, inv_mul_cancel, residueFrameMatrix_one]⟩
  map_one' := by ext1; simp [residueFrameMatrix_one]
  map_mul' δ ε := by
    ext1
    simp only [Units.val_mul, mul_inv_rev, Subgroup.coe_mul, Subgroup.coe_inv]
    exact residueFrameMatrix_mul U A (A.Γ.inv_mem ε.2) (A.Γ.inv_mem δ.2)

lemma val_residueRepresentation (δ : A.Γ) : Units.val (residueRepresentation U A δ) = residueFrameMatrix U A (δ⁻¹ : A.Γ) := rfl

lemma residueRepresentation_injective : Function.Injective (residueRepresentation U A) := by
  intro δ ε h
  have h1 := congrArg (fun g : GL (Fin U.M) (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K') => Units.val g) h
  simp only [val_residueRepresentation] at h1
  have := eq_of_residueFrameMatrix_eq U A (A.Γ.inv_mem δ.2) (A.Γ.inv_mem ε.2) h1
  exact Subtype.ext (inv_injective this)

end

end Desingularization.SemistableReduction.AnalyticFrames.InvariantSubringReduction
end
