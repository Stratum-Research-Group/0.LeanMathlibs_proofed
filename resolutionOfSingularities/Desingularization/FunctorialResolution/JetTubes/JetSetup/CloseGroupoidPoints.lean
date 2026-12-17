import Desingularization.FunctorialResolution.JetTubes.JetSetup.FrameLifts
import Desingularization.FunctorialResolution.JetTubes.JetSetup.RepresentationOnJets
import Desingularization.FunctorialResolution.JetTubes.GroupoidPoints.MatrixCongruences
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution.JetTubes

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution.FormalTubes.HahnNorm Desingularization.FunctorialResolution.JetTubes.GroupoidPoints

noncomputable section

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)

variable {κ : Type u} [Field κ] [Algebra k κ]

def valuedWeightDiagonal (u : (HahnRing κ)ˣ) : GL (Fin S.jetData.rank) (HahnRing κ) :=
  ⟨Matrix.diagonal fun i => (u : HahnRing κ) ^ (S.jetData.degree i).2,
    Matrix.diagonal fun i => ((u⁻¹ : (HahnRing κ)ˣ) : HahnRing κ) ^ (S.jetData.degree i).2,
    by rw [Matrix.diagonal_mul_diagonal]; simp only [← mul_pow, Units.mul_inv, one_pow]; exact Matrix.diagonal_one,
    by rw [Matrix.diagonal_mul_diagonal]; simp only [← mul_pow, Units.inv_mul, one_pow]; exact Matrix.diagonal_one⟩

private theorem closeGroupoid_eval₂_sub_mem {R D ι : Type*} [CommRing R] [CommRing D] (σ₁ σ₂ : R →+* D)
    (I : Ideal D) (hσ : ∀ c, σ₁ c - σ₂ c ∈ I) (x : ι → D) (p : MvPolynomial ι R) :
    MvPolynomial.eval₂ σ₁ x p - MvPolynomial.eval₂ σ₂ x p ∈ I := by
  rw [← Ideal.Quotient.eq, MvPolynomial.eval₂_comp_left, MvPolynomial.eval₂_comp_left]
  congr 1
  ext c
  exact Ideal.Quotient.eq.mpr (hσ c)

theorem coordinateValues_congr (ξ₁ ξ₂ : S.ParameterRing →ₐ[k] HahnRing κ) (g₀ : GL (Fin S.jetData.rank) (HahnRing κ)) (u v : (HahnRing κ)ˣ) (t₁ : Fin S.L → HahnRing κ)
    (hT2 : S.tValue ξ₂ = u * S.tValue ξ₁)
    (hvv : S.constantValues ξ₂ = (representationEval S.ρ g₀ u v).mulVec (S.constantValues ξ₁) + ((u : HahnRing κ) * S.tValue ξ₁) ^ S.M • t₁)
    (lam : HahnRing κ) (hTm : S.tValue ξ₁ ^ S.M ∈ Ideal.span {lam}) (σ' : powerSubalgebra k Q.baseIdeal q →ₐ[k] HahnRing κ)
    (hsig : ∀ c, S.baseMap ξ₁ c - σ' c ∈ Ideal.span {lam}) (i : Fin S.L) :
    S.coefficientMapValues ξ₂ i - ((representationEval S.ρ g₀ u v).mulVec
      (fun j => (S.frameUnit ξ₁ : HahnRing κ) * invariantEval S.κ S.N σ' (S.frameMatrix ξ₁) j)) i ∈ Ideal.span {lam} := by
  classical
  have hc1w : ∀ j, S.coefficientMapValues ξ₁ j -
      (S.frameUnit ξ₁ : HahnRing κ) * invariantEval S.κ S.N σ' (S.frameMatrix ξ₁) j ∈ Ideal.span {lam} := by
    intro j
    rw [S.coordinateValues_eq ξ₁]
    have h := closeGroupoid_eval₂_sub_mem (S.baseMap ξ₁).toRingHom σ'.toRingHom (Ideal.span {lam}) hsig
      (fun ij => ((S.frameMatrix ξ₁ : GL (Fin S.jetData.rank) (HahnRing κ)) : Matrix _ _ (HahnRing κ)) ij.1 ij.2) (S.κ j)
    have h' := Ideal.mul_mem_left (Ideal.span {lam})
      ((S.frameUnit ξ₁ : HahnRing κ) * ((Matrix.GeneralLinearGroup.det (S.frameMatrix ξ₁))⁻¹ : (HahnRing κ)ˣ) ^ S.N) h
    convert h' using 1
    simp only [invariantEval]
    ring
  have hc2 : ∀ i, S.coefficientMapValues ξ₂ i -
      (representationEval S.ρ g₀ u v).mulVec (S.coefficientMapValues ξ₁) i ∈ Ideal.span {lam} := by
    intro i
    have e : S.coefficientMapValues ξ₂ i + S.tValue ξ₂ ^ S.M * S.aValues ξ₂ i =
        (representationEval S.ρ g₀ u v).mulVec
          (S.coefficientMapValues ξ₁ + S.tValue ξ₁ ^ S.M • S.aValues ξ₁) i +
          ((u : HahnRing κ) * S.tValue ξ₁) ^ S.M * t₁ i := congr_fun hvv i
    rw [hT2] at e
    rw [Matrix.mulVec_add, Matrix.mulVec_smul] at e
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_pow] at e
    have h := Ideal.mul_mem_right
      ((representationEval S.ρ g₀ u v).mulVec (S.aValues ξ₁) i + (u : HahnRing κ) ^ S.M * t₁ i -
        (u : HahnRing κ) ^ S.M * S.aValues ξ₂ i) _ hTm
    convert h using 1
    linear_combination e
  have hRw : (representationEval S.ρ g₀ u v).mulVec (S.coefficientMapValues ξ₁) i -
      (representationEval S.ρ g₀ u v).mulVec
        (fun j => (S.frameUnit ξ₁ : HahnRing κ) * invariantEval S.κ S.N σ' (S.frameMatrix ξ₁) j) i ∈
      Ideal.span {lam} := by
    rw [← Pi.sub_apply, ← Matrix.mulVec_sub]
    simp only [Matrix.mulVec, dotProduct]
    exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (hc1w j)
  have h := Ideal.add_mem _ (hc2 i) hRw
  convert h using 1
  ring

theorem exists_close_groupoid_point : S.ExistsCloseGroupoidPoint := by
  classical
  intro κ _ _ ξ₁ ξ₂ g₀ u v t₁ tx htpos hT2 hvv hxx P lam hPk hlam hd
  have hl0 : lam ≠ 0 := by
    rintro rfl
    rw [hahnNorm_zero] at hlam
    exact absurd hlam (not_le.mpr (pow_pos htpos _))
  have hTm : S.tValue ξ₁ ^ S.M ∈ Ideal.span {lam} :=
    GroupoidPoints.mem_span_of_norm_le hl0 (by rw [GroupoidPoints.norm_pow]; exact hlam)
  have hfP : IsUnit (S.pointAlgHom P hPk S.f) := by
    show IsUnit (P.eval (algebraMap A Q.bigradedAlgebra (S.jetLift S.f)))
    exact (S.isUnit_jetLift_f.map (algebraMap A Q.bigradedAlgebra)).map P.eval
  by_cases hl : hahnNorm lam < 1
  swap
  · have htop := GroupoidPoints.span_eq_top_of_one_le_norm hl
    obtain ⟨x, hx, hxs, -, -⟩ := S.quotient.2.2.2.2.2.2.2.2.2.1 (HahnRing κ) (S.pointAlgHom P hPk)
      (S.pointAlgHom P hPk) 1 1 1 1 hfP hfP rfl
    refine ⟨x.toRingHom, hx, fun c => x.commutes c, hxs, fun c => ?_, fun l => ?_⟩ <;>
      rw [htop] <;> exact Submodule.mem_top
  have hσ1 : ∀ c, S.baseMap ξ₁ c - S.pointAlgHom P hPk c ∈ Ideal.span {lam} :=
    S.sigma_close_of_jetDistance_le ξ₁ P hPk lam hl0 hl hd
  have hcong := S.coordinateValues_congr ξ₁ ξ₂ g₀ u v t₁ hT2 hvv lam hTm (S.pointAlgHom P hPk) hσ1
  have hrep := S.representation_mulVec_jetEval (S.pointAlgHom P hPk) hfP g₀ (S.frameMatrix ξ₁)
    (S.valuedWeightDiagonal u) u v (S.frameUnit ξ₁) rfl
  rw [hrep] at hcong
  have hb := S.quotient.2.2.2.2.2.2.1 (HahnRing κ) (S.pointAlgHom P hPk)
    (S.valuedWeightDiagonal u * (S.frameMatrix ξ₁ * g₀⁻¹)) (S.frameUnit ξ₁ * v * (u ^ S.n₀)⁻¹) hfP
  obtain ⟨F, hFb, hFclose⟩ := S.exists_frame_lift ξ₂ lam hl0 hl _ hb hcong
  have heq : (fun i => ((S.frameUnit ξ₁ * v * (u ^ S.n₀)⁻¹ : (HahnRing κ)ˣ) : HahnRing κ) *
        invariantEval S.κ S.N (S.pointAlgHom P hPk) (S.valuedWeightDiagonal u * (S.frameMatrix ξ₁ * g₀⁻¹)) i) =
      fun i => (S.frameUnit F : HahnRing κ) * invariantEval S.κ S.N (S.baseMap F) (S.frameMatrix F) i := by
    rw [← S.coordinateValues_eq F, hFb]
  obtain ⟨x, hx, hxs, hxt, hxm⟩ := S.quotient.2.2.2.2.2.2.2.2.2.1 (HahnRing κ) (S.pointAlgHom P hPk)
    (S.baseMap F) _ (S.frameMatrix F) _ (S.frameUnit F) hfP (S.isUnit_sigma_eval_f F) heq
  refine ⟨x.toRingHom, hx, fun c => x.commutes c, hxs, fun c => ?_, fun l => ?_⟩
  · rw [hxt]
    exact hFclose _
  · rw [hxm]
    refine GroupoidPoints.vecMul_congr_mod (Ideal.span {lam}) (S.xValues ξ₁) (S.xValues ξ₂) (S.jetVectorAt P)
      (S.uValues ξ₂) (fun l => ((u⁻¹ : (HahnRing κ)ˣ) : HahnRing κ) ^ (S.jetData.degree l).2) g₀
      (S.frameMatrix ξ₁) (S.frameMatrix ξ₂) (S.frameMatrix F) (S.valuedWeightDiagonal u)
      (S.frameCoordinates_eq ξ₂) rfl ?_ ?_ ?_ l
    · intro j
      rw [← S.frameCoordinates_eq ξ₁]
      exact S.coordinates_close_of_jetDistance_le ξ₁ P lam hl0 hl hd j
    · intro j
      have h := Ideal.mul_mem_left (Ideal.span {lam}) ((u : HahnRing κ) ^ S.M * tx j) hTm
      convert h using 1
      rw [hxx]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_pow]
      ring
    · intro i j
      rw [S.frameMatrix_val F, S.frameMatrix_val ξ₂]
      exact hFclose _

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
