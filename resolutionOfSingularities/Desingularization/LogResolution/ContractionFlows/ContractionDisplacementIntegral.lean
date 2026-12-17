import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.ContractionFlows.ContractingPolydiscSubstitution
import Desingularization.LogResolution.ContractionFlows.SmallResidueFieldRange
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.ArtinSchreierFlows.ScaledLine Desingularization.LogResolution.FiberSystems.VirtualCoordinateFiberSystem

theorem contractionDisplacementIntegral_of_tangentSystemIsFiberSystem {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hAR : OverconvergentFlowOfUnitArc k p) (hFI : FlatLevelEtaleInjective k p) (hBaseMapHomogeneous : BaseMapHomogeneous k p) (hExistsSeparatingBasis : IntermediateFieldHasRelativePBasis k p)
    (hVC : FiberSystems.VirtualCoordinatesIsFiberSystem k p) : ContractionDisplacementIntegral k p := by
  intro K P _ _ _ _ _ v G η n t s0 e' j hj hv fr _ Y _ _ _ W E σ _ Ψ s hs hctr
  classical
  have hSm : Desingularization.LogResolution.DeckTransformations.CardLtResidueField (Set.range η) := Desingularization.LogResolution.ArtinSchreierFlows.ResidueFieldCardBound.cardLtResidueField_range Y.T.toUltrametricSetting
  have hsep : IsSeparatingBasis k t := by
    have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
    show Desingularization.LogResolution.ThickLocalUniformization.IsPBasis (ringExpChar K) t
    rw [ringExpChar.eq K p]; exact fr.sep
  set lam' : E.Q := E.i (W.lam : P) with hlam'
  have hlam0 : lam' ≠ 0 := by
    intro h0
    have := E.iso (W.lam : P)
    rw [← hlam', h0, norm_zero] at this
    exact W.lam_mem.2 (by exact_mod_cast norm_eq_zero.1 this.symm)
  have hbig : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P := Y.T.big
  obtain ⟨-, hBc, -⟩ := hBaseMapHomogeneous K P v G η fr.vff fr.thick hv hSm n t (j + 1) hj Y.S hbig hsep
  obtain ⟨hjac, hinj⟩ :=
    hFI K P v G η fr.vff fr.thick hv hSm n t (j + 1) hj Y.S Y.w Y.β' hbig hBc Y.st
  obtain ⟨τ, hτ, hΨτ⟩ := exists_subst_eq_of_isContractingPolydisc Y.S hVC hExistsSeparatingBasis hsep hSm E Ψ _ hctr
  set a : Fin (j + 1) → MvPowerSeries σ E.Q := τ ∘ Fin.castLE hj with ha
  have ha0 : ∀ l, constantCoeff (a l) = 0 := fun l => (hτ _).2
  have hw := Y.st.quot.1
  set a' : Fin (j + 1) → MvPowerSeries σ E.Q :=
    fun l => subst a (map (E.i : P →+* E.Q) (Y.w l)) with ha'
  have ha'0 : ∀ l, constantCoeff (a' l) = 0 := fun l => by
    simp only [a']; rw [constantCoeff_subst_of_constantCoeff_eq_zero ha0, constantCoeff_map, (hw l).2, map_zero]
  have ha'I : ∀ l, CoeffNormLeOne (a' l) := fun l =>
    coeffNormLeOne_subst (fun i => hasOrderAtLeast_one_iff.2 (ha0 i)) (fun i => (hτ _).1) (coeffNormLeOne_map _ E.iso (hw l).1)
  have hbase : ∀ m : Fin (j + 1),
      Ψ ⟨t (Fin.castLE hj m), Y.S.base_mem ⟨Fin.castLE hj m, m.2⟩⟩ =
        subst a' (map (E.i : P →+* E.Q) (Y.β' m)) := by
    intro m
    rw [hΨτ, subst_map_eq_subst_castLE_fiberCoeff hj _ (fun l => (hτ l).2) _ (Y.S.base ⟨Fin.castLE hj m, m.2⟩)]
    change subst a (map _ (baseMap Y.S hj m)) = _
    rw [(Y.st.fac m).2, map_subst (hasSubst_of_constantCoeff_zero fun l => (hw l).2),
      subst_comp_subst_apply
        (hasSubst_of_constantCoeff_zero fun l => by rw [constantCoeff_map, (hw l).2, map_zero])
        (hasSubst_of_constantCoeff_zero ha0)]
  have hcc : ∀ m : Fin (j + 1), constantCoeff (map (E.i : P →+* E.Q) (Y.β' m)) =
      constantCoeff (Ψ ⟨t (Fin.castLE hj m), Y.S.base_mem ⟨Fin.castLE hj m, m.2⟩⟩) :=
    fun m => by rw [hbase, constantCoeff_subst_of_constantCoeff_eq_zero ha'0]
  have hsm : (⟨t (Fin.castLE hj (Fin.last j)),
      Y.S.base_mem ⟨Fin.castLE hj (Fin.last j), (Fin.last j).2⟩⟩ : Y.S.M) = s :=
    Subtype.ext hs.symm
  set f : MvPowerSeries σ E.Q := normalizedDisplacement Ψ s lam' with hfdef
  have hf0 : constantCoeff f = 0 := by simp [f, normalizedDisplacement]
  have hΨs : Ψ s = C (constantCoeff (Ψ s)) + C lam' * f := by
    simp only [f, normalizedDisplacement]
    rw [smul_eq_C_mul, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hlam0, map_one, one_mul]
    ring
  have hfB : ∀ I, ‖coeff I f‖ ≤ ‖lam'‖⁻¹ * ‖((E.i.comp η).comp Y.S.M.val) s‖ := by
    intro I
    simp only [f, normalizedDisplacement, map_smul, smul_eq_mul, norm_mul, norm_inv]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [map_sub, coeff_C]
    refine (norm_sub_le_max _ _).trans (max_le (hctr.contr s I) ?_)
    split_ifs
    · rw [← coeff_zero_eq_constantCoeff_apply]; exact hctr.contr s 0
    · rw [norm_zero]; exact norm_nonneg _
  by_contra hneg
  obtain ⟨I₀, hI₀⟩ : ∃ I, 1 < ‖coeff I f‖ := by
    unfold CoeffNormLeOne at hneg; push Not at hneg; exact hneg
  have hI₀0 : I₀ ≠ 0 := by
    rintro rfl
    rw [coeff_zero_eq_constantCoeff_apply, hf0, norm_zero] at hI₀
    linarith
  set d := I₀.degree with hd
  have hd0 : d ≠ 0 := fun h => hI₀0 ((Finsupp.degree_eq_zero_iff I₀).1 h)
  set x : ℝ := ‖coeff I₀ f‖⁻¹ with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x < 1 := inv_lt_one_of_one_lt₀ hI₀
  set r : ℝ := x ^ ((d : ℝ)⁻¹) with hr
  have hr0 : 0 ≤ r := Real.rpow_nonneg hx0 _
  have hr1 : r < 1 := Real.rpow_lt_one hx0 hx1 (by positivity)
  have hrd : r ^ d = x := Real.rpow_inv_natCast_pow hx0 hd0
  obtain ⟨π, hπ⟩ := E.big.onto r hr0
  have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.infinite_residueField_of_isLargeValuedField E.big
  obtain ⟨z, hz, hpick⟩ := exists_norm_coeff_subst_scaledLine_ge f I₀ π
  set c : σ → E.Q := fun l => π * z l with hcdef
  have hc : ∀ l, ‖c l‖ ≤ r := fun l => by
    simp only [c]; rw [norm_mul, hπ]; exact mul_le_of_le_one_right hr0 (hz l)
  have hlin : HasSubst (scaledLine c) := hasSubst_of_constantCoeff_zero (constantCoeff_scaledLine c)
  set u : Fin (j + 1) → PowerSeries E.Q := fun l => subst (scaledLine c) (a' l) with hudef
  set fT : PowerSeries E.Q := subst (scaledLine c) f with hfT
  have hu : ∀ m, PowerSeries.constantCoeff (u m) = 0 ∧ (∀ e, ‖PowerSeries.coeff e (u m)‖ ≤ r) ∧
      Filter.Tendsto (fun e => ‖PowerSeries.coeff e (u m)‖) Filter.atTop (nhds 0) := by
    intro m
    have h0 : constantCoeff (u m) = 0 := by
      simp only [u]; rw [constantCoeff_subst_of_constantCoeff_eq_zero (constantCoeff_scaledLine c), ha'0]
    have hb : ∀ e, ‖PowerSeries.coeff e (u m)‖ ≤ 1 * r ^ e :=
      norm_coeff_subst_scaledLine_le c hr0 zero_le_one hc (a' m) (ha'I m)
    refine ⟨h0, fun e => ?_, ?_⟩
    · rcases Nat.eq_zero_or_pos e with rfl | he
      · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
          show PowerSeries.constantCoeff (u m) = 0 from h0, norm_zero]
        exact hr0
      · exact (hb e).trans (by rw [one_mul]; exact pow_le_of_le_one hr0 hr1.le he.ne')
    · exact squeeze_zero (fun _ => norm_nonneg _) (fun e => (hb e).trans_eq (one_mul _))
        (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1)
  have hfT0 : PowerSeries.constantCoeff fT = 0 := by
    show constantCoeff (subst (scaledLine c) f) = 0
    rw [constantCoeff_subst_of_constantCoeff_eq_zero (constantCoeff_scaledLine c), hf0]
  set B : ℝ := ‖lam'‖⁻¹ * ‖((E.i.comp η).comp Y.S.M.val) s‖ with hB
  have hB0 : 0 ≤ B := by positivity
  have hfTb : ∀ e, ‖PowerSeries.coeff e fT‖ ≤ B * r ^ e :=
    norm_coeff_subst_scaledLine_le c hr0 hB0 hc f hfB
  have hfTt : Filter.Tendsto (fun e => ‖PowerSeries.coeff e fT‖) Filter.atTop (nhds 0) := by
    refine squeeze_zero (fun _ => norm_nonneg _) hfTb ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul B
  have hge : 1 ≤ ‖PowerSeries.coeff d fT‖ := by
    refine le_trans (le_of_eq ?_) hpick
    rw [hπ, hrd, hx, inv_mul_cancel₀ (by positivity)]
  have hsub : ∀ m, (subst u (map (E.i : P →+* E.Q) (Y.β' m)) : PowerSeries E.Q) =
      PowerSeries.C (constantCoeff (map (E.i : P →+* E.Q) (Y.β' m))) +
        if m = Fin.last j then PowerSeries.C lam' * fT else 0 := by
    intro m
    rw [show (subst u (map (E.i : P →+* E.Q) (Y.β' m)) : PowerSeries E.Q) =
        subst (scaledLine c) (subst a' (map (E.i : P →+* E.Q) (Y.β' m))) from
      (subst_comp_subst_apply (hasSubst_of_constantCoeff_zero ha'0) hlin _).symm, ← hbase m,
      hcc m]
    by_cases hm : m = Fin.last j
    · subst hm
      rw [if_pos rfl, hsm]
      conv_lhs => rw [hΨs]
      rw [← coe_substAlgHom hlin, map_add, map_mul, coe_substAlgHom, subst_C, subst_C]
      rfl
    · rw [if_neg hm, add_zero]
      have hmj : (m : ℕ) < j := lt_of_le_of_ne (Nat.lt_succ_iff.1 m.2) (fun h => hm (Fin.ext h))
      have hmem : (⟨t (Fin.castLE hj m), Y.S.base_mem ⟨Fin.castLE hj m, m.2⟩⟩ : Y.S.M) ∈
          (baseSubfield k t j).comap Y.S.M.val :=
        IntermediateField.subset_adjoin k _ ⟨Fin.castLE hj m, hmj, rfl⟩
      rw [hctr.cst _ hmem, subst_C, constantCoeff_C]
      rfl
  have hchar : CharP E.Q p := charP_of_injective_algebraMap (algebraMap k E.Q).injective p
  obtain ⟨R, ρ', hR, hρ', hbnd⟩ := hAR E.Q E.big hchar (Fin (j + 1))
    (fun m => map (E.i : P →+* E.Q) (Y.β' m)) (Fin.last j) lam'
    (fun m => map (E.i : P →+* E.Q) (W.φ m)) hlam0
    (fun m => hasBoundedCoeffs_map _ E.iso (Y.st.fac m).1) (constantCoeffDominates_det_jacobian_map _ E.iso hjac)
    (fun a a' ha ha' h => hinj E a a' ha ha' h) (isFlow_map _ E.iso W.flow) u fT r hr1 hu hfT0
    hfTt hsub ⟨d, hge⟩
  refine W.max ⟨R, ρ', hR, hρ', fun i m hm => ?_⟩
  have h1 := hbnd i m
  simp only [coeff_map, AlgHom.coe_toRingHom, E.iso] at h1
  have h2 := W.φ_eq i m 0 hm
  rw [Finsupp.mapDomain_zero, add_zero, coeff_zero_eq_constantCoeff_apply, Y.tay'_c] at h2
  rw [h2] at h1
  exact h1

end Desingularization.LogResolution.ArtinSchreierFlows
