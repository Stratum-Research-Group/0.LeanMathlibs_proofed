import Desingularization.LogResolution.AdditivePolynomials.InvariantApproximation
open MvPolynomial

universe u
noncomputable section
namespace Desingularization.LogResolution.AnalyticFrames.ReducedInvariants
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AnalyticFrames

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
  (U : FramedSeriesSetting k p η j)

lemma eq_of_evalReducedFrame_linearSubst_X_eq (ρ ρ' : Matrix (Fin U.M) (Fin U.M) (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K'))
    (h : ∀ a, evalReducedFrame U (linearSubst ρ (X a)) = evalReducedFrame U (linearSubst ρ' (X a))) : ρ = ρ' := by
  refine Matrix.ext fun a b => ?_
  have h1 : ∑ l, C (ρ a l - ρ' a l) * X l ∈ U.I := by
    rw [mem_residueIdeal_iff]
    have e : ∑ l, C (ρ a l - ρ' a l) * (X l : MvPolynomial (Fin U.M) (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K')) =
        linearSubst ρ (X a) - linearSubst ρ' (X a) := by
      simp only [linearSubst, aeval_X, map_sub, sub_mul, Finset.sum_sub_distrib]
    rw [e, map_sub, h a, sub_self]
  have := congrFun (eq_zero_of_sum_C_mul_X_mem_residueIdeal U _ h1) b
  exact sub_eq_zero.1 this

variable (A : InfiniteDeckTower U)

open Classical in
def reducedFrameMatrix (δ : U.AA ≃+* U.AA) : Matrix (Fin U.M) (Fin U.M) (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K') :=
  if h : δ ∈ A.Γ then Classical.choose (exists_isLowerUnitriangular_linearSubst_residueRingMap U (A.grp.iso δ h) (A.grp.base δ h) (A.grp.apply_embedding δ h)) else 1

lemma reducedFrameMatrix_isLowerUnitriangular_and_linearSubst {δ : U.AA ≃+* U.AA} (h : δ ∈ A.Γ) : IsLowerUnitriangular (reducedFrameMatrix U A δ) ∧
    ∀ G, residueRingMap U δ (A.grp.iso δ h) (evalReducedFrame U G) = evalReducedFrame U (linearSubst (reducedFrameMatrix U A δ) G) := by
  rw [reducedFrameMatrix, dif_pos h]
  exact Classical.choose_spec (exists_isLowerUnitriangular_linearSubst_residueRingMap U (A.grp.iso δ h) (A.grp.base δ h) (A.grp.apply_embedding δ h))

lemma reducedFrameMatrix_mul {δ ε : U.AA ≃+* U.AA} (hδ : δ ∈ A.Γ) (hε : ε ∈ A.Γ) :
    reducedFrameMatrix U A (δ * ε) = reducedFrameMatrix U A ε * reducedFrameMatrix U A δ := by
  have hδε := A.Γ.mul_mem hδ hε
  apply eq_of_evalReducedFrame_linearSubst_X_eq U
  intro a
  rw [← (reducedFrameMatrix_isLowerUnitriangular_and_linearSubst U A hδε).2, ← linearSubst_linearSubst, ← (reducedFrameMatrix_isLowerUnitriangular_and_linearSubst U A hδ).2, ← (reducedFrameMatrix_isLowerUnitriangular_and_linearSubst U A hε).2]
  exact residueRingMap_mul U _ _ _ _

lemma reducedFrameMatrix_one : reducedFrameMatrix U A 1 = 1 := by
  apply eq_of_evalReducedFrame_linearSubst_X_eq U
  intro a
  rw [← (reducedFrameMatrix_isLowerUnitriangular_and_linearSubst U A A.Γ.one_mem).2, linearSubst_one]
  exact residueRingMap_one U _

lemma residueRingMap_eq_self_of_reducedFrameMatrix_eq_one {θ : U.AA ≃+* U.AA} (hθ : θ ∈ A.Γ) (h : reducedFrameMatrix U A θ = 1) (r : residueRing U) :
    residueRingMap U θ (A.grp.iso θ hθ) r = r := by
  obtain ⟨y, rfl⟩ := reduction_surjective U r
  obtain ⟨Gb, hGb⟩ := exists_evalReducedFrame_eq_reduction U y
  rw [← hGb, (reducedFrameMatrix_isLowerUnitriangular_and_linearSubst U A hθ).2, h, linearSubst_one]

lemma eq_one_of_reducedFrameMatrix_eq_one {θ : U.AA ≃+* U.AA} (hθ : θ ∈ A.Γ) (h : reducedFrameMatrix U A θ = 1) : θ = 1 := by
  by_contra hne
  have h1 := one_mem_span_residueRingMap_sub_of_isResiduallyFree U (A.grp.iso θ hθ) (A.grp.free θ hθ hne)
  have h2 : Set.range (fun r : residueRing U => residueRingMap U θ (A.grp.iso θ hθ) r - r) = {0} := by
    ext r; simp [residueRingMap_eq_self_of_reducedFrameMatrix_eq_one U A hθ h]
  rw [h2, Ideal.span_singleton_eq_bot.2 rfl, Ideal.mem_bot] at h1
  exact one_ne_zero h1

lemma eq_of_reducedFrameMatrix_eq {δ ε : U.AA ≃+* U.AA} (hδ : δ ∈ A.Γ) (hε : ε ∈ A.Γ) (h : reducedFrameMatrix U A δ = reducedFrameMatrix U A ε) : δ = ε := by
  have hε' := A.Γ.inv_mem hε
  have : reducedFrameMatrix U A (δ * ε⁻¹) = 1 := by
    rw [reducedFrameMatrix_mul U A hδ hε', h, ← reducedFrameMatrix_mul U A hε hε', mul_inv_cancel, reducedFrameMatrix_one]
  have := eq_one_of_reducedFrameMatrix_eq_one U A (A.Γ.mul_mem hδ hε') this
  exact mul_inv_eq_one.1 this

def reducedFrameRepresentation : A.Γ →* GL (Fin U.M) (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K') where
  toFun δ := ⟨reducedFrameMatrix U A (δ⁻¹ : A.Γ), reducedFrameMatrix U A δ, by
      rw [Subgroup.coe_inv, ← reducedFrameMatrix_mul U A δ.2 (A.Γ.inv_mem δ.2), mul_inv_cancel, reducedFrameMatrix_one],
    by rw [Subgroup.coe_inv, ← reducedFrameMatrix_mul U A (A.Γ.inv_mem δ.2) δ.2, inv_mul_cancel, reducedFrameMatrix_one]⟩
  map_one' := by ext1; simp [reducedFrameMatrix_one]
  map_mul' δ ε := by
    ext1
    simp only [Units.val_mul, mul_inv_rev, Subgroup.coe_mul, Subgroup.coe_inv]
    exact reducedFrameMatrix_mul U A (A.Γ.inv_mem ε.2) (A.Γ.inv_mem δ.2)

lemma val_reducedFrameRepresentation (δ : A.Γ) : Units.val (reducedFrameRepresentation U A δ) = reducedFrameMatrix U A (δ⁻¹ : A.Γ) := rfl

lemma reducedFrameRepresentation_injective : Function.Injective (reducedFrameRepresentation U A) := by
  intro δ ε h
  have h1 := congrArg (fun g : GL (Fin U.M) (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K') => Units.val g) h
  simp only [val_reducedFrameRepresentation] at h1
  have := eq_of_reducedFrameMatrix_eq U A (A.Γ.inv_mem δ.2) (A.Γ.inv_mem ε.2) h1
  exact Subtype.ext (inv_injective this)

end

end Desingularization.LogResolution.AnalyticFrames.ReducedInvariants
end
