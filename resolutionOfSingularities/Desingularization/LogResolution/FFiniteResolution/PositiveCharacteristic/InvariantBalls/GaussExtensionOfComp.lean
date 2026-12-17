import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.EvalSplitUnitFactor
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussExtensionProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k K K' K'' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Field K''] [Algebra k K'']

section
variable {ι ι' ι'' : Type} (e : ι ⊕ ι' ≃ ι'') {i : K →ₐ[k] K'} {i' : K' →ₐ[k] K''} {v : ι → K'} {v' : ι' → K''}
  {v'' : ι'' → K''} {c : ι'' → ℝ} {η : SeminormPoint k K} {η' : SeminormPoint k K'} {η'' : SeminormPoint k K''}

theorem isGaussExtension_of_comp (hc : ∀ b, 0 ≤ c b) (hV' : IsPureTranscendentalBy i' v') (hv1 : ∀ a, v'' (e (Sum.inl a)) = i' (v a))
    (hv2 : ∀ a, v'' (e (Sum.inr a)) = v' a)
    (G1 : IsGaussExtension i v (fun a => c (e (Sum.inl a))) η η') (G3 : IsGaussExtension (i'.comp i) v'' c η η'') :
    IsGaussExtension i' v' (fun a => c (e (Sum.inr a))) η' η'' := by
  have hA1 : ∀ y ∈ Algebra.adjoin k (i '' (η.R : Set K) ∪ Set.range v), i' y ∈ η''.R ∧ η''.v (i' y) = η'.v y := by
    intro y hy
    obtain ⟨Q, hQ, rfl⟩ := exists_coeffsIn_eval₂_eq_of_mem_adjoin i v hy
    have hQr := coeffsIn_rename_inl e hQ
    have e1 : i' (MvPolynomial.eval₂ (i : K →+* K') v Q) = MvPolynomial.eval₂ ((i'.comp i : K →ₐ[k] K'') : K →+* K'') v''
        (MvPolynomial.rename (e ∘ Sum.inl) Q) := by
      rw [eval₂_comp_eq_eval₂_evalSplitRingHom e i v hv1 hv2, evalSplitRingHom_rename_inl, MvPolynomial.eval₂_C] <;> rfl
    have hGN := coeffsIn_evalSplitRingHom_and_gaussNorm_eq e i v hc G1 hQr
    rw [e1]
    refine ⟨(toFun_eval₂_eq_gaussNorm_of_isGaussExtension G3 hQr).1, ?_⟩
    rw [(toFun_eval₂_eq_gaussNorm_of_isGaussExtension G3 hQr).2, ← hGN.2, evalSplitRingHom_rename_inl, gaussNorm_C] <;> rfl
  have hR : η'.R = η''.R.comap i' := by
    ext y; rw [Subalgebra.mem_comap]; constructor
    · intro hy
      obtain ⟨α, hα, β, hβ, hu, rfl⟩ := G1.2.1.2 y hy
      have h1 := hA1 α hα
      have h2 := hA1 β hβ
      have hu2 : IsUnitIn η''.R (i' β) := isUnitIn_of_toFun_ne_zero η'' h2.1 (by rw [h2.2]; exact toFun_ne_zero_of_isUnitIn η' hu)
      rw [map_div₀, div_eq_mul_inv]; exact η''.R.mul_mem h1.1 hu2.2.2
    · intro hy
      obtain ⟨a, ha, b, hb, hu, hab⟩ := G3.2.1.2 _ hy
      obtain ⟨Pa, hPa, rfl⟩ := exists_coeffsIn_eval₂_eq_of_mem_adjoin (i'.comp i) v'' ha
      obtain ⟨Pb, hPb, rfl⟩ := exists_coeffsIn_eval₂_eq_of_mem_adjoin (i'.comp i) v'' hb
      have hbne : MvPolynomial.eval₂ (i' : K' →+* K'') v' (evalSplitRingHom e i v Pb) ≠ 0 := by
        rw [← eval₂_comp_eq_eval₂_evalSplitRingHom e i v hv1 hv2]; exact hu.2.1
      rw [eval₂_comp_eq_eval₂_evalSplitRingHom e i v hv1 hv2, eval₂_comp_eq_eval₂_evalSplitRingHom e i v hv1 hv2] at hab
      have h1 : MvPolynomial.eval₂Hom (i' : K' →+* K'') v' (MvPolynomial.C y * evalSplitRingHom e i v Pb) =
          MvPolynomial.eval₂Hom (i' : K' →+* K'') v' (evalSplitRingHom e i v Pa) := by
        rw [map_mul, MvPolynomial.eval₂Hom_C]
        show i' y * MvPolynomial.eval₂ (i' : K' →+* K'') v' (evalSplitRingHom e i v Pb) = MvPolynomial.eval₂ (i' : K' →+* K'') v' (evalSplitRingHom e i v Pa)
        rw [hab, div_mul_cancel₀ _ hbne]
      have h2 := eval₂Hom_injective_of_isPureTranscendentalBy i' v' hV' h1
      have hGNb := coeffsIn_evalSplitRingHom_and_gaussNorm_eq e i v hc G1 hPb
      have hGNa := coeffsIn_evalSplitRingHom_and_gaussNorm_eq e i v hc G1 hPa
      have hgb : gaussNorm (fun a => c (e (Sum.inr a))) η' (evalSplitRingHom e i v Pb) ≠ 0 := by
        rw [hGNb.2, ← (toFun_eval₂_eq_gaussNorm_of_isGaussExtension G3 hPb).2]; exact toFun_ne_zero_of_isUnitIn η'' hu
      obtain ⟨d', hd'⟩ := exists_gaussNorm_eq_coeff _ η' (fun a => hc _) (evalSplitRingHom e i v Pb)
      have hqd : η'.v (MvPolynomial.coeff d' (evalSplitRingHom e i v Pb)) ≠ 0 := by
        intro h0; apply hgb; rw [hd', h0, zero_mul]
      have hq := isUnitIn_of_toFun_ne_zero η' (hGNb.1 d') hqd
      have h3 : y * MvPolynomial.coeff d' (evalSplitRingHom e i v Pb) = MvPolynomial.coeff d' (evalSplitRingHom e i v Pa) := by
        rw [← h2, MvPolynomial.coeff_C_mul]
      have : y = MvPolynomial.coeff d' (evalSplitRingHom e i v Pa) * (MvPolynomial.coeff d' (evalSplitRingHom e i v Pb))⁻¹ := by
        rw [← h3, mul_inv_cancel_right₀ hq.2.1]
      rw [this]; exact η'.R.mul_mem (hGNa.1 d') hq.2.2
  have hv : ∀ y, η'.v y = η''.v (i' y) := by
    intro y
    by_cases hy : y ∈ η'.R
    · have hy2 : i' y ∈ η''.R := by rw [hR] at hy; exact hy
      obtain ⟨α, hα, β, hβ, hu, rfl⟩ := G1.2.1.2 y hy
      have h1 := hA1 α hα
      have h2 := hA1 β hβ
      have e1 : η'.v (α / β) * η'.v β = η'.v α := by rw [← η'.mul _ hy _ hu.1, div_mul_cancel₀ _ hu.2.1]
      have e2 : η''.v (i' (α / β)) * η''.v (i' β) = η''.v (i' α) := by
        rw [← η''.mul _ hy2 _ h2.1, ← map_mul, div_mul_cancel₀ _ hu.2.1]
      rw [h2.2, h1.2] at e2
      exact mul_right_cancel₀ (toFun_ne_zero_of_isUnitIn η' hu) (e1.trans e2.symm)
    · have hy2 : i' y ∉ η''.R := fun h => hy (by rw [hR]; exact h)
      rw [η'.junk y hy, η''.junk _ hy2]
  have hA2 : Algebra.adjoin k (i' '' (η'.R : Set K') ∪ Set.range v') ≤ η''.R := by
    refine Algebra.adjoin_le ?_
    rintro _ (⟨y, hy, rfl⟩ | ⟨a, rfl⟩)
    · have hy' : y ∈ η'.R := hy
      rw [hR] at hy'; exact hy'
    · rw [← hv2]; exact G3.2.1.1 (Algebra.subset_adjoin (Or.inr ⟨_, rfl⟩))
  have hA32 : Algebra.adjoin k ((i'.comp i) '' (η.R : Set K) ∪ Set.range v'') ≤
      Algebra.adjoin k (i' '' (η'.R : Set K') ∪ Set.range v') := by
    refine Algebra.adjoin_le ?_
    rintro _ (⟨f, hf, rfl⟩ | ⟨b, rfl⟩)
    · have : i f ∈ η'.R := by rw [G1.1.1] at hf; exact hf
      exact Algebra.subset_adjoin (Or.inl ⟨i f, this, rfl⟩)
    · obtain ⟨s, rfl⟩ := e.surjective b
      cases s with
      | inl a =>
        rw [hv1]
        exact Algebra.subset_adjoin (Or.inl ⟨v a, G1.2.1.1 (Algebra.subset_adjoin (Or.inr ⟨a, rfl⟩)), rfl⟩)
      | inr a => rw [hv2]; exact Algebra.subset_adjoin (Or.inr ⟨a, rfl⟩)
  refine ⟨⟨hR, hv⟩, ⟨hA2, fun x hx => ?_⟩, fun a => ?_, fun R hRc d' => ?_⟩
  · obtain ⟨a, ha, b, hb, hu, rfl⟩ := G3.2.1.2 x hx
    exact ⟨a, hA32 ha, b, hA32 hb, hu, rfl⟩
  · show η''.v (v' a) = c (e (Sum.inr a)); rw [← hv2]; exact G3.2.2.1 _
  · obtain ⟨Qb, hQb, hub, P, hP, hPe⟩ := exists_evalSplitRingHom_eq_mul_unit e G1 R hRc
    have hGN := coeffsIn_evalSplitRingHom_and_gaussNorm_eq e i v hc G1 hP
    have hβ := hA1 (evalAt i v Qb) (eval₂_mem_adjoin_of_coeffsIn i v hQb)
    have hRm : MvPolynomial.eval₂ (i' : K' →+* K'') v' R ∈ η''.R := hA2 (eval₂_mem_adjoin_of_coeffsIn i' v' hRc)
    have key : η''.v (MvPolynomial.eval₂ (i' : K' →+* K'') v' R) * η'.v (evalAt i v Qb) =
        gaussNorm (fun a => c (e (Sum.inr a))) η' (R * MvPolynomial.C (evalAt i v Qb)) := by
      calc η''.v (MvPolynomial.eval₂ (i' : K' →+* K'') v' R) * η'.v (evalAt i v Qb)
          = η''.v (MvPolynomial.eval₂ (i' : K' →+* K'') v' R) * η''.v (i' (evalAt i v Qb)) := by rw [hβ.2]
        _ = η''.v (MvPolynomial.eval₂ (i' : K' →+* K'') v' R * i' (evalAt i v Qb)) := (η''.mul _ hRm _ hβ.1).symm
        _ = η''.v (MvPolynomial.eval₂ (i' : K' →+* K'') v' (R * MvPolynomial.C (evalAt i v Qb))) := by
          rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C] <;> rfl
        _ = η''.v (MvPolynomial.eval₂ (i' : K' →+* K'') v' (evalSplitRingHom e i v P)) := by rw [hPe]
        _ = η''.v (MvPolynomial.eval₂ ((i'.comp i : K →ₐ[k] K'') : K →+* K'') v'' P) := by
          rw [eval₂_comp_eq_eval₂_evalSplitRingHom e i v hv1 hv2 P]
        _ = gaussNorm c η P := (toFun_eval₂_eq_gaussNorm_of_isGaussExtension G3 hP).2
        _ = gaussNorm (fun a => c (e (Sum.inr a))) η' (evalSplitRingHom e i v P) := hGN.2.symm
        _ = gaussNorm (fun a => c (e (Sum.inr a))) η' (R * MvPolynomial.C (evalAt i v Qb)) := by rw [hPe]
    have hle := le_gaussNorm (fun a => c (e (Sum.inr a))) η' (R * MvPolynomial.C (evalAt i v Qb)) d'
    rw [← key, mul_comm R, MvPolynomial.coeff_C_mul, mul_comm (evalAt i v Qb), η'.mul _ (hRc d') _ hub.1,
      mul_right_comm] at hle
    have hpos : 0 < η'.v (evalAt i v Qb) := lt_of_le_of_ne (η'.nonneg _) (Ne.symm (toFun_ne_zero_of_isUnitIn η' hub))
    exact le_of_mul_le_mul_right hle hpos

theorem isPureTranscendentalBy_comp_and_isGaussExtension_comp_iff (hV : IsPureTranscendentalBy i v) (hV' : IsPureTranscendentalBy i' v') (hv1 : ∀ a, v'' (e (Sum.inl a)) = i' (v a))
    (hv2 : ∀ a, v'' (e (Sum.inr a)) = v' a) (hc : ∀ a, 0 < c a) : IsPureTranscendentalBy (i'.comp i) v'' ∧
    (IsGaussExtension i v (fun a => c (e (.inl a))) η η' →
      (IsGaussExtension i' v' (fun a => c (e (.inr a))) η' η'' ↔ IsGaussExtension (i'.comp i) v'' c η η'')) :=
  ⟨isPureTranscendentalBy_comp e i v hV hV' hv1 hv2, fun G1 => ⟨fun G2 => isGaussExtension_comp e (fun b => (hc b).le) hv1 hv2 G1 G2,
    fun G3 => isGaussExtension_of_comp e (fun b => (hc b).le) hV' hv1 hv2 G1 G3⟩⟩

end
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussExtensionProperties
