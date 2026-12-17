import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.TaylorPolydiscs.GaussPointPowerExpansion
import Desingularization.SemistableReduction.TaylorPolydiscs.JacobianRecentering
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.UniversalPolydiscs.BoundedAtRadius

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs

theorem almostOrthonormalPBasisOverGaussPoint_of_integralInverseFunction {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hPF : GraphPointsFiniteSeparated k p) (hPB : AlmostOrthonormalPBasisOfTaylorBound.{u} p) (hTay : ExistsUniqueTaylorMap.{u} p) (hN : IntegralInverseFunction.{u}) : AlmostOrthonormalPBasisOverGaussPoint k p := by
  intro j P _ _ _ G β hHomogeneousPolydisc Kh γ l L hKh hP hβ hl0 hlγ hγ0 hγ1 z R H₀ H₁ ι e T hι hPt hH₀ hH₁
  classical
  have hp := (Fact.out : p.Prime)
  have hPp : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have hEp : CharP G.E p :=
    charP_of_injective_ringHom (G.ψ.comp (algebraMap P G.O)).injective p
  have hHp : CharP R.H p := charP_of_injective_ringHom ι.injective p
  have hιi : ∀ a, ‖ι a‖ = ‖a‖ := by rcases hι with rfl | rfl; exacts [R.iso.1, R.iso.2]
  have hιO : ∀ a, ι a ∈ R.baseSubfield := by
    rcases hι with rfl | rfl; exacts [fun a => (R.mem a).1, fun a => (R.mem a).2]
  have hl1 : l < 1 := hlγ.trans (by nlinarith)
  obtain ⟨a₀, ha₀⟩ := hHomogeneousPolydisc.big.onto l hl0.le
  set lam : R.H := ι (G.ψ (algebraMap P G.O a₀)) with hlam
  have hlamO : lam ∈ R.baseSubfield := hιO _
  have hlaml : ‖lam‖ = l := by
    rw [hlam, hιi, G.iso]
    show Desingularization.NonarchimedeanAnalysis.supNorm (algebraMap P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) a₀) = l
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.algebraMap_mvPowerSeries_eq_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_C, ha₀]
  have hroot : ∀ n : ℕ, 0 < n → ∀ c : R.baseSubfield, ∃ d : R.baseSubfield, d ^ n = c := fun n hn c => by
    haveI := R.isAlgClosed_baseSubfield
    exact IsAlgClosed.exists_pow_nat_eq c hn
  have hOmH₀ : ∀ c ∈ R.baseSubfield, c ∈ H₀ := fun c hc => by
    rw [← SetLike.mem_coe, hH₀]; exact subset_closure (le_sup_left (a := R.baseSubfield) hc)
  have hxH₀ : ∀ m, R.x m ∈ H₀ := fun m => by
    rw [← SetLike.mem_coe, hH₀]
    exact subset_closure (le_sup_right (a := R.baseSubfield) (Subfield.subset_closure ⟨m, rfl⟩))
  have hH₀c : IsClosed (H₀ : Set R.H) := by rw [hH₀]; exact isClosed_closure
  have hK1 : ∃ c ∈ H₀, 0 < ‖c‖ ∧ ‖c‖ < 1 :=
    ⟨lam, hOmH₀ _ hlamO, by rw [hlaml]; exact hl0, by rw [hlaml]; exact hl1⟩
  obtain ⟨ρ, s₀, -, -, hPF'⟩ := hPF j P G β hHomogeneousPolydisc Kh γ l L hKh hP hβ hl0 hlγ hγ0 hγ1
  have hxl : ‖R.x‖ ≤ l := (pi_norm_le_iff_of_nonneg hl0.le).2 fun m => (R.gauss.1 m).le
  obtain ⟨hptf, -⟩ := hPF' R.H ι R.x hιi hxl
  obtain ⟨-, -, -, -, -, hEvalEq, -⟩ := hptf e T hPt
  obtain ⟨he, hPtW, hPtT⟩ := hPt
  set Wt : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j G.E := fun m => G.taylor (G.ψ (L.w m)) - C (G.ψ (L.w m)) with hWt
  have hzH₀ : ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum e (map ι (Wt m)) ∈ H₀ := fun m => by
    rw [hPtW m]
    refine evalAt_mem_of_coeffsMem H₀ hH₀c (fun I => ?_) hxH₀
    rw [coeff_map]; exact hOmH₀ _ (hιO _)
  obtain ⟨F, hFfin, hFsep, -, heF⟩ := exists_separable_extension_of_tower_eval_mem (p := p) ι hιi H₀ hH₀c hK1
    (fun a => hOmH₀ _ (hιO a)) L.r Wt L.towT e he hzH₀
  have hint : ∀ c : G.E, ‖c‖ ≤ 1 → Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (G.taylor c - C c) ∧ constantCoeff (G.taylor c - C c) = 0 := by
    intro c hc
    refine ⟨fun I => ?_, by rw [map_sub, G.constantCoeff_taylor, constantCoeff_C, sub_self]⟩
    by_cases hI : I = 0
    · rw [hI, coeff_zero_eq_constantCoeff_apply, map_sub, G.constantCoeff_taylor, constantCoeff_C, sub_self,
        norm_zero]; exact zero_le_one
    · rw [map_sub, coeff_C, if_neg hI, sub_zero]; exact (G.norm_coeff_taylor_le c I).trans hc
  have hUn : ∀ m, ‖G.ψ (L.U m)‖ ≤ 1 := fun m => by
    rw [G.iso]; exact ArtinSchreierTower.IsIntegral.supNorm_le_one (L.U_int m)
  set bU : Fin j → G.E := fun m => L.σ (G.ψ (L.U m)) with hbU
  have hbn : ∀ m, ‖bU m‖ ≤ 1 := fun m => by rw [hbU, L.sig.1]; exact hUn m
  set U : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j R.H := fun m => map ι (G.taylor (bU m) - C (bU m)) with hU
  have hUO : ∀ m, CoeffsMem R.baseSubfield (U m) := fun m I => by rw [hU, coeff_map]; exact hιO _
  have hUi : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (U m) := fun m I => by
    rw [hU, coeff_map, hιi]; exact (hint _ (hbn m)).1 I
  have hTb : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (map ι (G.taylor (bU m))) := fun m =>
    ⟨1, fun I => by rw [coeff_map, hιi]; exact (G.norm_coeff_taylor_le _ I).trans (hbn m)⟩
  have hUx : ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum e (U m) = R.x m := fun m => by
    show Desingularization.NonarchimedeanAnalysis.evalTsum e (map ι (G.taylor (bU m) - C (bU m))) = R.x m
    rw [map_sub, map_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_sub he (hTb m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C, ← hPtT, hEvalEq m]
    ring
  have hW0 : ∀ m, constantCoeff (Wt m) = 0 := fun m => by
    rw [hWt]; simp only; rw [map_sub, G.constantCoeff_taylor, constantCoeff_C, sub_self]
  have hsW : HasSubst Wt := hasSubst_of_constantCoeff_zero hW0
  set V : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j G.E := fun m => map L.σ (G.taylor (G.ψ (L.U m)) - C (G.ψ (L.U m))) with hV
  have hUV : ∀ m, map ι (subst Wt (V m)) = U m := fun m => by
    show map ι (subst Wt (map L.σ (G.taylor (G.ψ (L.U m)) - C (G.ψ (L.U m))))) =
      map ι (G.taylor (bU m) - C (bU m))
    congr 1
    rw [map_sub, subst_sub hsW, map_C, subst_C, ← L.sig.2.2 (G.ψ (L.U m))]
  have hVi : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (V m) ∧ constantCoeff (V m) = 0 := fun m => by
    obtain ⟨h1, h2⟩ := hint _ (hUn m)
    refine ⟨fun I => ?_, ?_⟩
    · show ‖coeff I (map L.σ (G.taylor (G.ψ (L.U m)) - C (G.ψ (L.U m))))‖ ≤ 1
      rw [coeff_map, L.sig.1]; exact h1 I
    · show constantCoeff (map L.σ (G.taylor (G.ψ (L.U m)) - C (G.ψ (L.U m)))) = 0
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, h2,
        map_zero]
  have hlinV : γ ≤ ‖jacobianAtOrigin V‖ := by
    have h1 : jacobianAtOrigin V = L.σ (jacobianAtOrigin fun m => G.taylor (G.ψ (L.U m))) := by
      rw [← jacobianAtOrigin_sub_C (fun m => G.taylor (G.ψ (L.U m))) (fun m => G.ψ (L.U m))]
      simp only [jacobianAtOrigin, hV, coeff_map]
      rw [RingHom.map_det]; rfl
    rw [h1, L.sig.1]; exact L.big
  have hq : l / γ ^ 2 < 1 := (div_lt_one (by positivity)).2 hlγ
  have hsmall : ∀ m, ‖Desingularization.NonarchimedeanAnalysis.evalTsum e (map ι (Wt m))‖ < γ := fun m => by
    rw [hPtW m]
    have hlγ' : l / γ < γ := by rw [div_lt_iff₀ hγ0]; nlinarith
    refine lt_of_le_of_lt (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le (by positivity) fun I => ?_) hlγ'
    rw [coeff_map, norm_mul, RingHom.comp_apply, hιi, L.sig.1, norm_monomial_eval_eq_pow_degree R.gauss.1]
    by_cases hI : I = 0
    · rw [hI, coeff_zero_eq_constantCoeff_apply, (L.s_inv m).1, norm_zero, zero_mul]; positivity
    · have hdeg : 1 ≤ I.degree := by
        rw [Nat.one_le_iff_ne_zero]; intro h; exact hI ((Finsupp.degree_eq_zero_iff I).1 h)
      have hs := L.s_le m I
      have hlI : l ^ I.degree = (l / γ ^ 2) ^ I.degree * γ ^ (2 * I.degree) := by
        rw [div_pow, pow_mul, div_mul_cancel₀ _ (pow_pos (pow_pos hγ0 2) _).ne']
      rw [hlI, ← mul_assoc, mul_comm _ ((l / γ ^ 2) ^ I.degree), mul_assoc]
      calc (l / γ ^ 2) ^ I.degree * (‖coeff I (L.s m)‖ * γ ^ (2 * I.degree))
          ≤ (l / γ ^ 2) ^ 1 * γ := mul_le_mul (pow_le_pow_of_le_one (by positivity) hq.le hdeg) hs
            (by positivity) (by positivity)
        _ = l / γ := by field_simp
  have hlin : jacobianAtOrigin (fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst e) (U m)) ≠ 0 := by
    have := jacobianAtOrigin_comp_recenter_ne_zero (p := p) ι hιi L.r Wt L.towT V hVi γ hγ0 hlinV e he hsmall
    simpa only [hUV] using this
  set a : Fin j → R.H := fun m => ι (G.ψ (G.u m)) with ha
  have haO : ∀ m, a m ∈ R.baseSubfield := fun m => hιO _
  have hun : ∀ m, ‖G.ψ (G.u m)‖ ≤ 1 := fun m =>
    (G.opb.2 (fun _ => 0) (fun _ => ⟨0, hp.pos⟩)).2 m
  have hfa : ∀ m, ‖a m + e m‖ ≤ 1 := fun m =>
    (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (by rw [ha]; simp only; rw [hιi]; exact hun m) (he m).le)
  have hTu : ∀ m, T (G.ψ (G.u m)) = a m + e m := fun m => by
    rw [hPtT, G.taylor_coordinate, map_add, map_C, map_X, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add he (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C,
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X]
  haveI := hFfin
  haveI := hFsep
  obtain ⟨h1, h2, h4⟩ := isSeparable_and_unique_pow_expansion_of_isGaussPoint hPB hTay hN hroot R.gauss hl0 hl1 hlamO hlaml H₀ hH₀ e he F heF U hUO
    hUi hUx hlin a haO hfa H₁ hH₁
  have hH₀H₁ : ∀ c ∈ H₀, c ∈ H₁ := fun c hc => by rw [hH₁]; exact le_sup_left (a := H₀) hc
  have heH₁ : ∀ m, e m ∈ H₁ := fun m => by
    rw [hH₁]; exact le_sup_right (a := H₀) (Subfield.subset_closure ⟨m, rfl⟩)
  refine ⟨h1, h2, fun c => ?_, fun ν b hν hνl y hy => ?_⟩
  · rw [hPtT]
    refine evalAt_mem_of_coeffsMem H₁ h2 (fun I => ?_) heH₁
    rw [coeff_map]; exact hH₀H₁ _ (hOmH₀ _ (hιO _))
  · simp only [hTu]
    exact h4 ν b hν hνl y hy

end Desingularization.SemistableReduction.UniversalPolydiscs
