import Desingularization.SemistableReduction.LevelSubgroups.ConstantCoeffCompatibility
open scoped NNReal
open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.ReductionLiftModIdeal
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  {U : FrameSetting k p η j} {E : Type u} [Field E] {red : U.O → E} {φ₂ : Desingularization.NonarchimedeanAnalysis.NormResidueField U.K' →+* E}

theorem residue_lift_eq_sum_eval₂_scaled (G : ApproxSubringWithCurve U) (F : WeightEchelonBasis U.I G.Cb) (γ : Matrix (Fin F.m) (Fin F.m) (Polynomial (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K')))
    (a₀ l₀ : Fin F.m) (H : ActionLiftHypotheses U.K' U.x U.I G.subring G.Cb F γ)
    (hred : IsReductionHom U red) (φ₁ : Desingularization.NonarchimedeanAnalysis.NormResidueField U.K' →+* E)
    (hφ₁ : ∀ a : valuationSubring U.K', φ₁ (IsLocalRing.residue _ a) = red (U.taylor (a : U.K'))) (hL : ReductionDetectsIdeal U red φ₁)
    (ub : Fin j → Desingularization.NonarchimedeanAnalysis.NormResidueField U.K') (hub₁ : IsPBasis p fun i => φ₁ (ub i)) (hub₂ : IsPBasis p fun i => φ₂ (ub i))
    (hCanonE : ∀ (T₁ T₂ : Desingularization.NonarchimedeanAnalysis.NormResidueField U.K' →+* E) (A : Matrix (Fin F.m) (Fin F.m) E),
      (IsPBasis p fun i => T₁ (ub i)) → (IsPBasis p fun i => T₂ (ub i)) → IsLowerTriangular A → (∀ a, A a a ≠ 0) →
      (∀ G ∈ spanMap T₂ F.boundedRelations, linearSubst A G ∈ spanMap T₁ F.boundedRelations) → ∀ i : ℕ,
      γ.map (fun f => T₂ (f.coeff i)) * A = (A l₀ l₀ / A a₀ a₀) ^ i • (A * γ.map fun f => T₁ (f.coeff i)))
    (l : Fin F.m → (Fin U.M →₀ ℕ) →₀ Desingularization.NonarchimedeanAnalysis.NormResidueField U.K')
    (hRepE : ∀ (φ₁ φ₂ : Desingularization.NonarchimedeanAnalysis.NormResidueField U.K' →+* E) (g : Matrix (Fin U.M) (Fin U.M) E), IsLowerTriangular g →
      (∀ G ∈ U.I, linearSubst g (map φ₂ G) ∈ U.I.map (map φ₁)) →
      (∀ i, linearSubst g (map φ₂ (F.y i)) ∈ Submodule.span E (map φ₁ '' (G.Cb : Set _))) →
      let Θ : Matrix (Fin F.m) (Fin F.m) E := Matrix.of fun i i' => coeffPairing φ₁ (l i') (linearSubst g (map φ₂ (F.y i)))
      IsLowerTriangular Θ ∧ (∀ i, Θ i i = ∏ a, g a a ^ F.α i a) ∧
      (∀ i, linearSubst g (map φ₂ (F.y i)) - ∑ i', C (Θ i i') * map φ₁ (F.y i') ∈ U.I.map (map φ₁)) ∧
      ∀ Q ∈ spanMap φ₂ F.boundedRelations, linearSubst Θ Q ∈ spanMap φ₁ F.boundedRelations)
    (Dh : AutomorphismLiftData U E red φ₂) (htriΘ : ∀ a l, a < l → Dh.Θ a l = 0)
    (h : P ≃ₐ[k] P) (hiso : ∀ z, ‖h z‖ = ‖z‖) (hU1 : ConstantCoeffCompatible U h Dh.H) (hstab : U.MapsUnitBallIntoBoundedSpan G.subring Dh.H)
    (w : Fin U.M → P) (hw : ∀ a, ‖w a‖ = 1) (hΘd : ∀ a, ((Dh.Θ a a : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = MvPowerSeries.C (w a))
    (yt : Fin F.m → G.subring) (hyt : ∀ i, IsLiftModIdeal U.K' U.x U.I (yt i : P) (F.y i))
    (Yx : Fin F.m → MvPolynomial (Fin U.M) (valuationSubring U.K')) (hYx : ∀ i, reduceIntegral U.K' (Yx i) = F.y i)
    (x : G.subring →+* P) (hxle : ∀ z : G.subring, ‖x z‖ ≤ ‖(z : P)‖) {t : P} (ht : ‖t‖ ≤ 1) (hxt : HasResidueFlowAt H.liftedCoeff t x)
    (xt xt' : U.AA →+* P) (hxt_ext : ∀ z : G.subring, xt ⟨z, G.le z.2⟩ = x z)
    (hxt'le : ∀ z : U.AA, ‖xt' z‖ ≤ ‖(z : P)‖)
    (hU2 : ∀ (y : U.AA) (s : ℕ) (c : Fin s → U.O) (m : Fin s → U.AA), (∀ i, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (c i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ∧ ‖(m i : P)‖ ≤ 1) →
        ‖Dh.H (U.jA y) - ∑ i, U.jO (c i) * U.jA (m i)‖ < 1 →
        ‖h (xt y) - ∑ i, MvPowerSeries.constantCoeff (c i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) * xt' (m i)‖ < 1) :
    ∀ i, residue (xt' ⟨yt i, G.le (yt i).2⟩) = ∑ i', (γ i i').eval₂ (residueFieldMap U.K')
      ((residue (∏ a, w a ^ F.α l₀ a) / residue (∏ a, w a ^ F.α a₀ a)) * residueFieldAut h hiso (residue t)) * residue (yt i' : P) := by
  have hI : DescribesIdeal U.K' U.x U.I := H.hI
  have hCbI : ∀ Gb ∈ U.I, Gb ∈ G.Cb := fun Gb hGb => by
    obtain ⟨G', hR, hlt⟩ := (hI.2 Gb).1 hGb
    exact (G.Cb_eq Gb).2 ⟨G', hR, 0, G.subring.zero_mem, by rwa [sub_zero]⟩
  have hCbL : ∀ Gb ∈ G.Cb, ∃ Y : MvPolynomial (Fin U.M) (valuationSubring U.K'), reduceIntegral U.K' Y = Gb ∧ ∃ y ∈ G.subring,
      ‖evalIntegral U.K' U.x Y - y‖ < 1 := fun Gb hGb => by
    obtain ⟨G', hR, y, hy, hlt⟩ := (G.Cb_eq Gb).1 hGb
    obtain ⟨Y, rfl, hY⟩ := exists_integral_of_reduction U.K' hR
    exact ⟨Y, hY, y, hy, by rwa [evalIntegral_eq_evalCoeffField]⟩
  have hg : IsLowerTriangular Dh.residueMatrix := fun a l hal => by
    simp only [AutomorphismLiftData.residueMatrix, Matrix.of_apply, htriΘ a l hal, ZeroMemClass.coe_zero]; exact reduction_zero hred
  have hyp1 := Dh.linearSubst_map_mem_map_residueIdeal hred φ₁ hL hI
  have hyp2 := fun i => Dh.linearSubst_map_mem_span_reduction hred φ₁ hL hφ₁ G.le hCbI hCbL H.cl hstab hI (F.y i) (F.mem i)
  obtain ⟨hT', hD', h3, hext⟩ := hRepE φ₁ φ₂ Dh.residueMatrix hg hyp1 hyp2
  set Θ' : Matrix (Fin F.m) (Fin F.m) E :=
    Matrix.of fun i i' => coeffPairing φ₁ (l i') (linearSubst Dh.residueMatrix (map φ₂ (F.y i))) with hΘ'
  set θt := liftedRepMatrix Dh F l Yx with hθt
  have hredθ : ∀ i i', reductionHom hred (θt i i') = Θ' i i' := fun i i' =>
    reductionHom_liftedRepMatrix Dh hred φ₁ hL hφ₁ F l Yx hYx i i'
  set Ω : Matrix (Fin F.m) (Fin F.m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P) := Matrix.of fun i i' => constantCoeffResidue U (θt i i') with hΩ
  have hΩd : ∀ i, Ω i i = residue (∏ a, w a ^ F.α i a) ∧ residue (∏ a, w a ^ F.α i a) ≠ 0 := fun i =>
    constantCoeffResidue_eq_residue_prod_of_diag Dh hred w hw hΘd (F.α i) (θt i i) (by rw [hredθ]; exact hD' i)
  have hΩtri : ∀ i i', i < i' → Ω i i' = 0 := fun i i' hii => by
    have : reductionHom hred (θt i i') = reductionHom hred 0 := by rw [hredθ, map_zero]; exact hT' i i' hii
    simp only [hΩ, Matrix.of_apply]; rw [constantCoeffResidue_eq_of_reductionHom_eq hred this, map_zero]
  have hΩne : ∀ i, Ω i i ≠ 0 := fun i => by rw [(hΩd i).1]; exact (hΩd i).2
  have hΘ'd : ∀ i, Θ' i i ≠ 0 := fun i h0 => by
    have : reductionHom hred (θt i i) = reductionHom hred 0 := by rw [hredθ, map_zero]; exact h0
    apply hΩne i; simp only [hΩ, Matrix.of_apply]; rw [constantCoeffResidue_eq_of_reductionHom_eq hred this, map_zero]
  have hcan := hCanonE φ₁ φ₂ Θ' hub₁ hub₂ hT' hΘ'd hext
  have hentry : ∀ n i i', ∑ l, reductionHom hred (Dh.cc (residueLift ((γ i l).coeff n))) * reductionHom hred (θt l i') =
      (reductionHom hred (θt l₀ l₀) / reductionHom hred (θt a₀ a₀)) ^ n *
        ∑ l, reductionHom hred (θt i l) * reductionHom hred (taylorHom U (residueLift ((γ l i').coeff n))) := by
    intro n i i'
    have := congrFun (congrFun (hcan n) i) i'
    simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at this
    simp only [hredθ, reductionHom_apply, Dh.hcc_red, coe_taylorHom, ← hφ₁, residue_residueLift]
    exact this
  have hvne : reductionHom hred (θt a₀ a₀) ≠ 0 := by rw [hredθ]; exact hΘ'd a₀
  have hωne : constantCoeffResidue U (θt a₀ a₀) ≠ 0 := hΩne a₀
  have htr := fun n => sum_mul_eq_div_pow_mul_sum_of_factors_through (reductionHom hred) (constantCoeffResidue U) (fun a b hab => constantCoeffResidue_eq_of_reductionHom_eq hred hab)
    (fun i l => Dh.cc (residueLift ((γ i l).coeff n))) θt θt (fun i l => taylorHom U (residueLift ((γ i l).coeff n)))
    (θt l₀ l₀) (θt a₀ a₀) hvne hωne n (hentry n)
  have hcc' : ∀ q, constantCoeffResidue U (Dh.cc (residueLift q)) = (residueFieldAut h hiso).comp (residueFieldMap U.K') q := fun q => by
    rw [constantCoeffResidue_coeffLift Dh h hiso hU1, RingHom.comp_apply, ← residueFieldMap_residue, residue_residueLift]
  have htay' : ∀ q, constantCoeffResidue U (taylorHom U (residueLift q)) = residueFieldMap U.K' q := fun q => by
    rw [constantCoeffResidue_taylorHom, ← residueFieldMap_residue, residue_residueLift]
  have hcanon : ∀ n i i', ∑ l, (residueFieldAut h hiso).comp (residueFieldMap U.K') ((γ i l).coeff n) * Ω l i' =
      (Ω l₀ l₀ / Ω a₀ a₀) ^ n * ∑ l, Ω i l * residueFieldMap U.K' ((γ l i').coeff n) := fun n i i' => by
    have := htr n i i'
    simp only [hcc', htay'] at this
    exact this
  let ytA : Fin F.m → U.AA := fun i => ⟨yt i, G.le (yt i).2⟩
  have hst : ∀ i, ‖Dh.H (U.jA (ytA i)) - ∑ i', U.jO (θt i i') * U.jA (ytA i')‖ < 1 := fun i =>
    norm_ringEquiv_sub_liftedRepMatrix_sum_lt_one Dh hred φ₁ hL hφ₁ F l Yx hI hYx Θ' (fun _ _ => rfl) h3 ytA hyt i
  have hb_r : ∀ l, residueFieldAut h hiso (residue (yt l : P)) = ∑ i', Ω l i' * residue (yt i' : P) := fun l =>
    residueFieldAut_residue_eq_sum_of_norm_lt_one Dh h hiso hU1 (ytA l) (hyt l).1 (θt l) ytA (fun i => (hyt i).1) (hst l)
  have hX : ∀ i, ∑ i', Ω i i' * residue (xt' (ytA i')) =
      ∑ l, (γ i l).eval₂ ((residueFieldAut h hiso).comp (residueFieldMap U.K')) (residueFieldAut h hiso (residue t)) * ∑ i', Ω l i' * residue (yt i' : P) := by
    intro i
    have h1 := hU2 (ytA i) F.m (fun i' => θt i i') ytA (fun i' => ⟨(θt i i').2, (hyt i').1⟩) (hst i)
    have hm : ∀ i', ‖xt' (ytA i')‖ ≤ 1 := fun i' => (hxt'le _).trans (hyt i').1
    have hxi : ‖xt (ytA i)‖ ≤ 1 := by rw [hxt_ext]; exact (hxle _).trans (hyt i).1
    have h2 : residue (h (xt (ytA i))) = ∑ i', constantCoeffResidue U (θt i i') * residue (xt' (ytA i')) := by
      rw [← residue_sum_constantCoeff_mul (fun i' => θt i i') (fun i' => xt' (ytA i')) hm]
      exact residue_eq_of_norm_sub_lt_one (by rw [hiso]; exact hxi)
        (norm_sum_le_one _ _ fun i' _ => norm_mul_le_one (norm_constantCoeff_le_one U _) (hm i')) h1
    have h4 : residue (h (xt (ytA i))) = residueFieldAut h hiso (residue (x (yt i))) := by
      rw [residueFieldAut_residue h hiso (by rw [← hxt_ext]; exact hxi), hxt_ext]
    rw [H.residue_apply_basis_of_hasResidueFlowAt yt hyt x hxle ht hxt i, map_sum] at h4
    simp only [map_mul, Polynomial.hom_eval₂, hb_r] at h4
    rw [← h4]
    exact h2.symm
  have key := eq_sum_eval₂_smul_of_isLowerTriangular Ω hΩtri hΩne γ (residueFieldMap U.K') ((residueFieldAut h hiso).comp (residueFieldMap U.K')) (Ω l₀ l₀ / Ω a₀ a₀)
    (residueFieldAut h hiso (residue t)) hcanon (fun i => residue (yt i : P)) (fun i => residue (xt' (ytA i))) hX
  intro i
  rw [key i, ← (hΩd l₀).1, ← (hΩd a₀).1]
end
end Desingularization.SemistableReduction.AnalyticFrames.ReductionLiftModIdeal
