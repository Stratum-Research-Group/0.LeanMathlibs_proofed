import Desingularization.SemistableReduction.TaylorPolydiscs.TateExpansion
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.RestrictedExpansion

variable {k L P : Type u} [Field k] [Field L] [Algebra k L] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {m : ℕ}

theorem exists_tateExpansionHull_coords_eq {p : ℕ} [CharP k p] (hS : AlgebraicImmediateMemClosureOfMaximal.{u} p) (hP3 : MemClosurePolynomialsOfLeadingForms.{u}) (hGaussField : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussFieldExists.{u} k p)
    (B : IntermediateField k L) (y : Fin m → L) (η : L →ₐ[k] P)
    (Ψ : L →ₐ[k] MvPowerSeries (Fin m) P) (hbig : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) (hsep : IsSeparatingTranscendenceBasisOver B y) (hfib : IsUniversalPolydiscFiber B y η Ψ)
    (hcc : NormCoeffLtNormBase η Ψ) (hatt : SupNormAttained Ψ) (hv : Fin m → MvPowerSeries (Fin m) P) (hgen : IsDenseGeneratingFamily Ψ hv) :
    ∃ H : TateExpansionHull η Ψ, H.hv = hv := by
  classical
  have _ : CompleteSpace P := completeSpace_of_sphericallyComplete hbig.sph
  obtain ⟨G⟩ := hGaussField m P hbig
  have hs : IsIntegralVanishingAtZero hv := ⟨fun l => hgen.2.1.1 l, fun l => (hgen.1 l).2⟩
  have hc : ReductionsAlgIndependent hv := hgen.2.1
  have hctr := hfib.ctr
  have hex : ∀ h, ∃ f : MvPowerSeries (Fin m) P, Desingularization.NonarchimedeanAnalysis.IsRestricted f ∧ subst hv f = Ψ h := fun h =>
    exists_isRestricted_subst_eq_of_approx hs hc ⟨_, hctr.contr h⟩
      (fun ε hε => exists_supNorm_sub_aeval_lt hS hP3 B y η Ψ hbig hsep hctr G hv hgen (Ψ h) (apply_mem_tensorSpan Ψ h) ε hε)
  set ex := expansionAlgHom hs hc hex
  have hspec : ∀ h, Desingularization.NonarchimedeanAnalysis.IsRestricted (ex h) ∧ subst hv (ex h) = Ψ h := isRestricted_expansion_and_subst_eq hex
  have hη0 : ∀ h : L, h ≠ 0 → η h ≠ 0 := fun h hh => by
    intro e; exact hh ((map_eq_zero_iff η (η : L →+* P).injective).1 e)
  have hcls : ∀ h : L, h ≠ 0 → ∀ I, I ≠ 0 → ‖coeff I (ex h)‖ < ‖η h‖ := by
    intro h hh I hI
    have hd : Desingularization.NonarchimedeanAnalysis.IsRestricted (ex h - C (η h)) := isRestricted_sub (hspec h).1 (isRestricted_C _)
    have hsd : subst hv (ex h - C (η h)) = Ψ h - C (η h) := by
      rw [subst_sub hs.hasSubst, (hspec h).2, subst_C hs]
    have hmem : Ψ h - C (η h) ∈ tensorSpan Ψ := by
      refine sub_mem (apply_mem_tensorSpan Ψ h) ?_
      have : (C (η h) : MvPowerSeries (Fin m) P) = η h • (1 : MvPowerSeries (Fin m) P) := by
        rw [smul_eq_C_mul, mul_one]
      rw [this]; exact Submodule.smul_mem _ _ (one_mem_tensorSpan Ψ)
    obtain ⟨I0, hI0⟩ := hatt _ hmem
    have hlt : Desingularization.NonarchimedeanAnalysis.supNorm (Ψ h - C (η h)) < ‖η h‖ := by
      rw [← hI0]
      rcases eq_or_ne I0 0 with rfl | hI0'
      · rw [coeff_zero_eq_constantCoeff_apply, map_sub, hctr.const h, constantCoeff_C, sub_self,
          norm_zero]
        exact norm_pos_iff.2 (hη0 h hh)
      · rw [map_sub, coeff_C, if_neg hI0', sub_zero]; exact hcc h hh I0 hI0'
    have e1 : coeff I (ex h) = coeff I (ex h - C (η h)) := by
      rw [map_sub, coeff_C, if_neg hI, sub_zero]
    rw [e1]
    refine (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (isBdd_of_isRestricted hd) I).trans_lt ?_
    rw [← supNorm_subst_eq hs hc hd, hsd]; exact hlt
  have hctr' : IsContractivePolydiscMap B η ex := by
    refine ⟨fun h => ?_, fun h I => ?_, fun b hb => ?_⟩
    · rw [← constantCoeff_subst_of_constantCoeff_eq_zero hs.zero, (hspec h).2, hctr.const h]
    · refine (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (isBdd_of_isRestricted (hspec h).1) I).trans ?_
      rw [← supNorm_subst_eq hs hc (hspec h).1, (hspec h).2]
      exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (norm_nonneg _) (hctr.contr h)
    · exact expansion_eq_of_subst_eq hs hc hex (isRestricted_C _) (by rw [subst_C hs, hctr.cst b hb])
  have hjac : ‖jacobianAtOrigin hv‖ = 1 := by
    have hid : IsContractivePolydiscMap B ((AlgHom.id k P).comp η) ex := by rw [AlgHom.id_comp]; exact hctr'
    obtain ⟨τ, hτ, hτe⟩ := hfib.univ P (AlgHom.id k P) (fun x => rfl) (Fin m) ex hid
    have hmap : ∀ f : MvPowerSeries (Fin m) P, map ((AlgHom.id k P : P →+* P)) f = f := fun f => by
      ext I; simp [coeff_map]
    have hτ0 : ∀ l, constantCoeff (τ l) = 0 := fun l => (hτ l).2
    have hσ0 : ∀ l, constantCoeff (subst hv (τ l)) = 0 := fun l => by
      rw [constantCoeff_subst_of_constantCoeff_eq_zero hs.zero, hτ0]
    have hΨ : ∀ a, Ψ (y a) = subst (fun l => subst hv (τ l)) (Ψ (y a)) := fun a => by
      rw [← subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hτ0) hs.hasSubst, ← hmap (Ψ (y a)),
        ← hτe, (hspec _).2, hmap]
    have e1 : jacobianAtOrigin (fun a => Ψ (y a)) = jacobianAtOrigin (fun a => Ψ (y a)) * (jacobianAtOrigin τ * jacobianAtOrigin hv) := by
      conv_lhs => rw [show (fun a => Ψ (y a)) = fun a => subst (fun l => subst hv (τ l)) (Ψ (y a))
        from funext hΨ]
      rw [jacobianAtOrigin_subst hσ0, jacobianAtOrigin_subst hs.zero]
    have e2 : jacobianAtOrigin τ * jacobianAtOrigin hv = 1 := by
      have := hfib.et
      have e3 : jacobianAtOrigin (fun a => Ψ (y a)) * (jacobianAtOrigin τ * jacobianAtOrigin hv - 1) = 0 := by
        rw [mul_sub, mul_one, ← e1, sub_self]
      exact sub_eq_zero.1 ((mul_eq_zero.1 e3).resolve_left this)
    have n1 := norm_jacobianAtOrigin_le_one (fun l => (hτ l).1)
    have n2 := norm_jacobianAtOrigin_le_one hs.int
    have n3 : ‖jacobianAtOrigin τ‖ * ‖jacobianAtOrigin hv‖ = 1 := by rw [← norm_mul, e2, norm_one]
    nlinarith [norm_nonneg (jacobianAtOrigin τ), norm_nonneg (jacobianAtOrigin hv)]
  exact ⟨⟨hv, fun l => (hgen.1 l).1, fun l => (hgen.1 l).2, hgen.2.1.1, hjac, ex,
    fun h => (hspec h).1, fun h => (hspec h).2, hcls⟩, rfl⟩

end Desingularization.SemistableReduction.UniversalPolydiscs.RestrictedExpansion
