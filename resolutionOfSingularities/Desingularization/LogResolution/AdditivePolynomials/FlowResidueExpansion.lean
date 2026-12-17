import Desingularization.LogResolution.AdditivePolynomials.ConstantCoefficientCompatibility
open scoped NNReal
open MvPolynomial

universe u
namespace Desingularization.LogResolution.AnalyticFrames.ResidueEvaluation
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  {U : FramedSeriesSetting k p η j} {E : Type u} [Field E] {red : U.O → E} {φ₂ : Desingularization.NonarchimedeanAnalysis.NormResidueField U.K' →+* E}

theorem residue_eq_sum_eval₂_of_isFlowResidue (G : CurveData U) (F : WeightEchelonBasis U.I G.Cb) (γ : Matrix (Fin F.m) (Fin F.m) (Polynomial (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K')))
    (a₀ l₀ : Fin F.m) (H : ActionLiftConditions U.K' U.x U.I G.subring G.Cb F γ)
    (hred : IsReductionHomOnIntegral U red) (φ₁ : Desingularization.NonarchimedeanAnalysis.NormResidueField U.K' →+* E)
    (hφ₁ : ∀ a : coeffValuationSubring U.K', φ₁ (IsLocalRing.residue _ a) = red (U.taylor (a : U.K'))) (hL : EvalSmallIffMemMapIdeal U red φ₁)
    (ub : Fin j → Desingularization.NonarchimedeanAnalysis.NormResidueField U.K') (hub₁ : Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames.IsPBasis p fun i => φ₁ (ub i)) (hub₂ : Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames.IsPBasis p fun i => φ₂ (ub i))
    (hCanonE : ∀ (T₁ T₂ : Desingularization.NonarchimedeanAnalysis.NormResidueField U.K' →+* E) (A : Matrix (Fin F.m) (Fin F.m) E),
      (Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames.IsPBasis p fun i => T₁ (ub i)) → (Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames.IsPBasis p fun i => T₂ (ub i)) → IsLowerTriangular A → (∀ a, A a a ≠ 0) →
      (∀ G ∈ spanMap T₂ F.boundedDegreeRelations, linearSubst A G ∈ spanMap T₁ F.boundedDegreeRelations) → ∀ i : ℕ,
      γ.map (fun f => T₂ (f.coeff i)) * A = (A l₀ l₀ / A a₀ a₀) ^ i • (A * γ.map fun f => T₁ (f.coeff i)))
    (l : Fin F.m → (Fin U.M →₀ ℕ) →₀ Desingularization.NonarchimedeanAnalysis.NormResidueField U.K')
    (hRepE : ∀ (φ₁ φ₂ : Desingularization.NonarchimedeanAnalysis.NormResidueField U.K' →+* E) (g : Matrix (Fin U.M) (Fin U.M) E), IsLowerTriangular g →
      (∀ G ∈ U.I, linearSubst g (map φ₂ G) ∈ U.I.map (map φ₁)) →
      (∀ i, linearSubst g (map φ₂ (F.y i)) ∈ Submodule.span E (map φ₁ '' (G.Cb : Set _))) →
      let Θ : Matrix (Fin F.m) (Fin F.m) E := Matrix.of fun i i' => coeffPairing φ₁ (l i') (linearSubst g (map φ₂ (F.y i)))
      IsLowerTriangular Θ ∧ (∀ i, Θ i i = ∏ a, g a a ^ F.α i a) ∧
      (∀ i, linearSubst g (map φ₂ (F.y i)) - ∑ i', C (Θ i i') * map φ₁ (F.y i') ∈ U.I.map (map φ₁)) ∧
      ∀ Q ∈ spanMap φ₂ F.boundedDegreeRelations, linearSubst Θ Q ∈ spanMap φ₁ F.boundedDegreeRelations)
    (Dh : IsometricAutomorphismData U E red φ₂) (htriΘ : ∀ a l, a < l → Dh.Θ a l = 0)
    (h : P ≃ₐ[k] P) (hiso : ∀ z, ‖h z‖ = ‖z‖) (hU1 : IsCompatibleWithConstantCoeff U h Dh.H) (hstab : U.StabilizesSubringUnitBall G.subring Dh.H)
    (w : Fin U.M → P) (hw : ∀ a, ‖w a‖ = 1) (hΘd : ∀ a, ((Dh.Θ a a : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = MvPowerSeries.C (w a))
    (yt : Fin F.m → G.subring) (hyt : ∀ i, IsCongrLiftModIdeal U.K' U.x U.I (yt i : P) (F.y i))
    (Yx : Fin F.m → MvPolynomial (Fin U.M) (coeffValuationSubring U.K')) (hYx : ∀ i, reduceCoeffs U.K' (Yx i) = F.y i)
    (x : G.subring →+* P) (hxle : ∀ z : G.subring, ‖x z‖ ≤ ‖(z : P)‖) {t : P} (ht : ‖t‖ ≤ 1) (hxt : IsFlowResidue H.liftedActionCoeff t x)
    (xt xt' : U.AA →+* P) (hxt_ext : ∀ z : G.subring, xt ⟨z, G.le z.2⟩ = x z)
    (hxt'le : ∀ z : U.AA, ‖xt' z‖ ≤ ‖(z : P)‖)
    (hU2 : ∀ (y : U.AA) (s : ℕ) (c : Fin s → U.O) (m : Fin s → U.AA), (∀ i, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (c i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ∧ ‖(m i : P)‖ ≤ 1) →
        ‖Dh.H (U.jA y) - ∑ i, U.jO (c i) * U.jA (m i)‖ < 1 →
        ‖h (xt y) - ∑ i, MvPowerSeries.constantCoeff (c i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) * xt' (m i)‖ < 1) :
    ∀ i, residueOfNormLeOne (xt' ⟨yt i, G.le (yt i).2⟩) = ∑ i', (γ i i').eval₂ (residueFieldMapOfSubfield U.K')
      ((residueOfNormLeOne (∏ a, w a ^ F.α l₀ a) / residueOfNormLeOne (∏ a, w a ^ F.α a₀ a)) * residueAutomorphism h hiso (residueOfNormLeOne t)) * residueOfNormLeOne (yt i' : P) := by
  have hI : IsReductionKernelIdeal U.K' U.x U.I := H.hI
  have hCbI : ∀ Gb ∈ U.I, Gb ∈ G.Cb := fun Gb hGb => by
    obtain ⟨G', hR, hlt⟩ := (hI.2 Gb).1 hGb
    exact (G.Cb_eq Gb).2 ⟨G', hR, 0, G.subring.zero_mem, by rwa [sub_zero]⟩
  have hCbL : ∀ Gb ∈ G.Cb, ∃ Y : MvPolynomial (Fin U.M) (coeffValuationSubring U.K'), reduceCoeffs U.K' Y = Gb ∧ ∃ y ∈ G.subring,
      ‖evalIntegral U.K' U.x Y - y‖ < 1 := fun Gb hGb => by
    obtain ⟨G', hR, y, hy, hlt⟩ := (G.Cb_eq Gb).1 hGb
    obtain ⟨Y, rfl, hY⟩ := exists_reduceCoeffs_eq_of_isReduction U.K' hR
    exact ⟨Y, hY, y, hy, by rwa [evalIntegral_eq_evalCoeffField]⟩
  have hg : IsLowerTriangular Dh.residueMatrix := fun a l hal => by
    simp only [IsometricAutomorphismData.residueMatrix, Matrix.of_apply, htriΘ a l hal, ZeroMemClass.coe_zero]; exact reduction_zero hred
  have hyp1 := Dh.linearSubst_map_mem_map_ideal hred φ₁ hL hI
  have hyp2 := fun i => Dh.linearSubst_map_mem_span_image hred φ₁ hL hφ₁ G.le hCbI hCbL H.cl hstab hI (F.y i) (F.mem i)
  obtain ⟨hT', hD', h3, hext⟩ := hRepE φ₁ φ₂ Dh.residueMatrix hg hyp1 hyp2
  set Θ' : Matrix (Fin F.m) (Fin F.m) E :=
    Matrix.of fun i i' => coeffPairing φ₁ (l i') (linearSubst Dh.residueMatrix (map φ₂ (F.y i))) with hΘ'
  set θt := liftedMatrixEntry Dh F l Yx with hθt
  have hredθ : ∀ i i', reductionHom hred (θt i i') = Θ' i i' := fun i i' =>
    reductionHom_liftedMatrixEntry Dh hred φ₁ hL hφ₁ F l Yx hYx i i'
  set Ω : Matrix (Fin F.m) (Fin F.m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P) := Matrix.of fun i i' => constantCoeffResidueHom U (θt i i') with hΩ
  have hΩd : ∀ i, Ω i i = residueOfNormLeOne (∏ a, w a ^ F.α i a) ∧ residueOfNormLeOne (∏ a, w a ^ F.α i a) ≠ 0 := fun i =>
    constantCoeffResidueHom_eq_prod_pow_and_ne_zero Dh hred w hw hΘd (F.α i) (θt i i) (by rw [hredθ]; exact hD' i)
  have hΩtri : ∀ i i', i < i' → Ω i i' = 0 := fun i i' hii => by
    have : reductionHom hred (θt i i') = reductionHom hred 0 := by rw [hredθ, map_zero]; exact hT' i i' hii
    simp only [hΩ, Matrix.of_apply]; rw [constantCoeffResidueHom_eq_of_reductionHom_eq hred this, map_zero]
  have hΩne : ∀ i, Ω i i ≠ 0 := fun i => by rw [(hΩd i).1]; exact (hΩd i).2
  have hΘ'd : ∀ i, Θ' i i ≠ 0 := fun i h0 => by
    have : reductionHom hred (θt i i) = reductionHom hred 0 := by rw [hredθ, map_zero]; exact h0
    apply hΩne i; simp only [hΩ, Matrix.of_apply]; rw [constantCoeffResidueHom_eq_of_reductionHom_eq hred this, map_zero]
  have hcan := hCanonE φ₁ φ₂ Θ' hub₁ hub₂ hT' hΘ'd hext
  have hentry : ∀ n i i', ∑ l, reductionHom hred (Dh.cc (residueLift ((γ i l).coeff n))) * reductionHom hred (θt l i') =
      (reductionHom hred (θt l₀ l₀) / reductionHom hred (θt a₀ a₀)) ^ n *
        ∑ l, reductionHom hred (θt i l) * reductionHom hred (integralTaylorHom U (residueLift ((γ l i').coeff n))) := by
    intro n i i'
    have := congrFun (congrFun (hcan n) i) i'
    simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at this
    simp only [hredθ, reductionHom_apply, Dh.hcc_red, coe_integralTaylorHom, ← hφ₁, residue_residueLift]
    exact this
  have hvne : reductionHom hred (θt a₀ a₀) ≠ 0 := by rw [hredθ]; exact hΘ'd a₀
  have hωne : constantCoeffResidueHom U (θt a₀ a₀) ≠ 0 := hΩne a₀
  have htr := fun n => sum_mul_eq_div_pow_mul_of_factor_through (reductionHom hred) (constantCoeffResidueHom U) (fun a b hab => constantCoeffResidueHom_eq_of_reductionHom_eq hred hab)
    (fun i l => Dh.cc (residueLift ((γ i l).coeff n))) θt θt (fun i l => integralTaylorHom U (residueLift ((γ i l).coeff n)))
    (θt l₀ l₀) (θt a₀ a₀) hvne hωne n (hentry n)
  have hcc' : ∀ q, constantCoeffResidueHom U (Dh.cc (residueLift q)) = (residueAutomorphism h hiso).comp (residueFieldMapOfSubfield U.K') q := fun q => by
    rw [constantCoeffResidueHom_coeffLift Dh h hiso hU1, RingHom.comp_apply, ← residueFieldMapOfSubfield_residue, residue_residueLift]
  have htay' : ∀ q, constantCoeffResidueHom U (integralTaylorHom U (residueLift q)) = residueFieldMapOfSubfield U.K' q := fun q => by
    rw [constantCoeffResidueHom_integralTaylorHom, ← residueFieldMapOfSubfield_residue, residue_residueLift]
  have hcanon : ∀ n i i', ∑ l, (residueAutomorphism h hiso).comp (residueFieldMapOfSubfield U.K') ((γ i l).coeff n) * Ω l i' =
      (Ω l₀ l₀ / Ω a₀ a₀) ^ n * ∑ l, Ω i l * residueFieldMapOfSubfield U.K' ((γ l i').coeff n) := fun n i i' => by
    have := htr n i i'
    simp only [hcc', htay'] at this
    exact this
  let ytA : Fin F.m → U.AA := fun i => ⟨yt i, G.le (yt i).2⟩
  have hst : ∀ i, ‖Dh.H (U.jA (ytA i)) - ∑ i', U.jO (θt i i') * U.jA (ytA i')‖ < 1 := fun i =>
    norm_equiv_sub_liftedMatrixEntry_lt_one Dh hred φ₁ hL hφ₁ F l Yx hI hYx Θ' (fun _ _ => rfl) h3 ytA hyt i
  have hb_r : ∀ l, residueAutomorphism h hiso (residueOfNormLeOne (yt l : P)) = ∑ i', Ω l i' * residueOfNormLeOne (yt i' : P) := fun l =>
    residueAutomorphism_eq_sum_of_norm_sub_lt_one Dh h hiso hU1 (ytA l) (hyt l).1 (θt l) ytA (fun i => (hyt i).1) (hst l)
  have hX : ∀ i, ∑ i', Ω i i' * residueOfNormLeOne (xt' (ytA i')) =
      ∑ l, (γ i l).eval₂ ((residueAutomorphism h hiso).comp (residueFieldMapOfSubfield U.K')) (residueAutomorphism h hiso (residueOfNormLeOne t)) * ∑ i', Ω l i' * residueOfNormLeOne (yt i' : P) := by
    intro i
    have h1 := hU2 (ytA i) F.m (fun i' => θt i i') ytA (fun i' => ⟨(θt i i').2, (hyt i').1⟩) (hst i)
    have hm : ∀ i', ‖xt' (ytA i')‖ ≤ 1 := fun i' => (hxt'le _).trans (hyt i').1
    have hxi : ‖xt (ytA i)‖ ≤ 1 := by rw [hxt_ext]; exact (hxle _).trans (hyt i).1
    have h2 : residueOfNormLeOne (h (xt (ytA i))) = ∑ i', constantCoeffResidueHom U (θt i i') * residueOfNormLeOne (xt' (ytA i')) := by
      rw [← residueOfNormLeOne_sum_constantCoeff_mul (fun i' => θt i i') (fun i' => xt' (ytA i')) hm]
      exact residueOfNormLeOne_eq_of_norm_sub_lt_one (by rw [hiso]; exact hxi)
        (norm_sum_le_one _ _ fun i' _ => norm_mul_le_one (norm_constantCoeff_integralSubring_le_one U _) (hm i')) h1
    have h4 : residueOfNormLeOne (h (xt (ytA i))) = residueAutomorphism h hiso (residueOfNormLeOne (x (yt i))) := by
      rw [residueAutomorphism_residueOfNormLeOne h hiso (by rw [← hxt_ext]; exact hxi), hxt_ext]
    rw [H.residue_basis_of_isFlowResidue yt hyt x hxle ht hxt i, map_sum] at h4
    simp only [map_mul, Polynomial.hom_eval₂, hb_r] at h4
    rw [← h4]
    exact h2.symm
  have key := eq_sum_eval₂_mul_of_isLowerTriangular Ω hΩtri hΩne γ (residueFieldMapOfSubfield U.K') ((residueAutomorphism h hiso).comp (residueFieldMapOfSubfield U.K')) (Ω l₀ l₀ / Ω a₀ a₀)
    (residueAutomorphism h hiso (residueOfNormLeOne t)) hcanon (fun i => residueOfNormLeOne (yt i : P)) (fun i => residueOfNormLeOne (xt' (ytA i))) hX
  intro i
  rw [key i, ← (hΩd l₀).1, ← (hΩd a₀).1]
end
end Desingularization.LogResolution.AnalyticFrames.ResidueEvaluation
