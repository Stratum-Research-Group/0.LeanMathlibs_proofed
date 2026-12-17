import Desingularization.FunctorialResolution.JetTubes.JetSetup.FrameMatrices
import Desingularization.FunctorialResolution.JetTubes.JetSetup.FiberConditionTransport
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
universe u

namespace Desingularization.FunctorialResolution.JetTubes

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees
open scoped Matrix

noncomputable section

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)

variable {Λ : Type u} [CommRing Λ]

def weightDiagonal (u : Λˣ) : GL (Fin S.jetData.rank) Λ :=
  ⟨Matrix.diagonal fun i => (u : Λ) ^ (S.jetData.degree i).2, Matrix.diagonal fun i => ((u⁻¹ : Λˣ) : Λ) ^ (S.jetData.degree i).2,
    by rw [Matrix.diagonal_mul_diagonal]; simp [← mul_pow],
    by rw [Matrix.diagonal_mul_diagonal]; simp [← mul_pow]⟩

theorem mulVec_const_mul' {L : ℕ} (M : Matrix (Fin L) (Fin L) Λ) (a : Λ) (w : Fin L → Λ) :
    M *ᵥ (fun i => a * w i) = fun i => a * (M *ᵥ w) i := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem smul_mulVec' {L : ℕ} (M : Matrix (Fin L) (Fin L) Λ) (a : Λ) (w : Fin L → Λ) :
    (a • M) *ᵥ w = fun i => a * (M *ᵥ w) i := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

variable [Algebra k Λ]

theorem fiberCondition_of_frame_change [IsLocalRing Λ] (ξ₁ ξ₂ : S.ParameterRing →ₐ[k] Λ) (g₀ : GL (Fin S.jetData.rank) Λ) (u v : Λˣ)
    (ht : S.tValue ξ₂ = u * S.tValue ξ₁)
    (hc : S.coefficientMapValues ξ₂ = (representationEval S.ρ g₀ u v).mulVec (S.coefficientMapValues ξ₁))
    (hx : S.xValues ξ₂ = Matrix.vecMul (S.xValues ξ₁) ((g₀⁻¹ : GL (Fin S.jetData.rank) Λ) : Matrix (Fin S.jetData.rank) (Fin S.jetData.rank) Λ))
    (h : S.InFormalFiber (S.uValues ξ₁) (S.baseMap ξ₁).toRingHom (S.tValue ξ₁)) :
    S.InFormalFiber (S.uValues ξ₂) (S.baseMap ξ₂).toRingHom (S.tValue ξ₂) := by
  obtain ⟨-, -, hrep, -, -, -, -, -, -, hsep, -, hright, hweight⟩ := S.quotient
  obtain ⟨hmul, hone, -⟩ := hrep Λ
  have hf₁ : IsUnit ((S.baseMap ξ₁) S.f) := S.isUnit_sigma_eval_f ξ₁
  have hf₂ : IsUnit ((S.baseMap ξ₂) S.f) := S.isUnit_sigma_eval_f ξ₂
  have hW := hweight Λ (S.baseMap ξ₁) (S.frameMatrix ξ₁) (S.weightDiagonal u * S.frameMatrix ξ₁) u hf₁
    (by rw [Units.val_mul]; rfl)
  have hsplit : representationEval S.ρ g₀ u v =
      (v : Λ) • (representationEval S.ρ g₀ 1 1 * representationEval S.ρ 1 u 1) := by
    have e1 := hmul g₀ 1 1 u 1 v
    have e2 := hmul 1 1 u 1 1 v
    simp only [mul_one, one_mul] at e1 e2
    rw [e1, e2, hone v, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul]
  have hinv : (fun i => ((S.frameUnit ξ₁ * v * (u ^ S.n₀)⁻¹ : Λˣ) : Λ) *
        invariantEval S.κ S.N (S.baseMap ξ₁) (S.weightDiagonal u * S.frameMatrix ξ₁ * g₀⁻¹) i) =
      fun i => ((S.frameUnit ξ₂ : Λˣ) : Λ) *
        invariantEval S.κ S.N (S.baseMap ξ₂) (S.frameMatrix ξ₂) i := by
    refine Eq.trans ?_ (S.coordinateValues_eq ξ₂)
    rw [hc, S.coordinateValues_eq ξ₁, hright Λ _ _ g₀ hf₁, hW, hsplit, smul_mulVec',
      mulVec_const_mul', mulVec_const_mul', Matrix.mulVec_mulVec]
    funext i
    simp only [Units.val_mul]
    have key : (((u ^ S.n₀)⁻¹ : Λˣ) : Λ) * ((u ^ S.n₀ : Λˣ) : Λ) = 1 := Units.inv_mul _
    linear_combination ((S.frameUnit ξ₁ : Λ) * (v : Λ) *
      ((representationEval S.ρ g₀ 1 1 * representationEval S.ρ 1 u 1) *ᵥ
        invariantEval S.κ S.N (S.baseMap ξ₁) (S.frameMatrix ξ₁)) i) * key
  obtain ⟨x, hxp, hxs, hxt, hxm⟩ := hsep Λ (S.baseMap ξ₁) (S.baseMap ξ₂)
    (S.weightDiagonal u * S.frameMatrix ξ₁ * g₀⁻¹) (S.frameMatrix ξ₂)
    (S.frameUnit ξ₁ * v * (u ^ S.n₀)⁻¹) (S.frameUnit ξ₂) hf₁ hf₂ hinv
  obtain ⟨ε, hεs, hεt, hεm⟩ := S.exists_groupoid_point Λ x.toRingHom hxp
  have h₁ := S.fiberCondition_rescale (S.uValues ξ₁) (S.baseMap ξ₁).toRingHom (S.tValue ξ₁) u h
  rw [← hxs, ← hεs] at h₁
  have h₂ := S.fiberCondition_transport ε _ _ h₁
  rw [hεt, hxt, ← ht] at h₂
  have hμ : (fun l => S.uValues ξ₁ l * ((u⁻¹ : Λˣ) : Λ) ^ (S.jetData.degree l).2) =
      Matrix.vecMul (S.uValues ξ₁) (((S.weightDiagonal u)⁻¹ : GL (Fin S.jetData.rank) Λ) :
        Matrix (Fin S.jetData.rank) (Fin S.jetData.rank) Λ) := by
    rw [show (((S.weightDiagonal u)⁻¹ : GL (Fin S.jetData.rank) Λ) :
        Matrix (Fin S.jetData.rank) (Fin S.jetData.rank) Λ) =
        Matrix.diagonal fun l => ((u⁻¹ : Λˣ) : Λ) ^ (S.jetData.degree l).2 from rfl]
    funext l
    rw [Matrix.vecMul_diagonal]
  have hvec : Matrix.vecMul (fun l => S.uValues ξ₁ l * ((u⁻¹ : Λˣ) : Λ) ^ (S.jetData.degree l).2)
      ε.matrix⁻¹ = S.uValues ξ₂ := by
    rw [hμ, hεm, hxm, ← Matrix.coe_units_inv, S.frameCoordinates_eq ξ₁, S.frameCoordinates_eq ξ₂, hx]
    simp only [Matrix.vecMul_vecMul, ← Units.val_mul]
    congr 2
    group
  rwa [hvec] at h₂

theorem fiberCondition_frame_invariant : S.FormalFiberInvariance := by
  intro Λ _ _ _ ξ₁ ξ₂ g₀ u v _ ht hc hx
  refine ⟨S.fiberCondition_of_frame_change ξ₁ ξ₂ g₀ u v ht hc hx, ?_⟩
  obtain ⟨-, -, hrep, -⟩ := S.quotient
  obtain ⟨hmul, hone, -⟩ := hrep Λ
  refine S.fiberCondition_of_frame_change ξ₂ ξ₁ g₀⁻¹ u⁻¹ v⁻¹ ?_ ?_ ?_
  · rw [ht, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  · rw [hc, Matrix.mulVec_mulVec, ← hmul, inv_mul_cancel, inv_mul_cancel, inv_mul_cancel, hone,
      Units.val_one, one_smul, Matrix.one_mulVec]
  · rw [hx, Matrix.vecMul_vecMul, inv_inv, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Matrix.vecMul_one]

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
