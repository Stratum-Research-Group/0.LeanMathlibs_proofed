import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.ExtensionField
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.HullEndomorphisms

variable {k L P : Type u} [Field k] [Field L] [Algebra k L] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {m : ℕ}

theorem mem_hull_of {p : ℕ} [CharP k p] (hS : stabilizer.{u} p) (hP3 : cubicPolynomial.{u}) (hGlobalFrame : GlobalFrames.ExistsGlobalFrame.{u} k p)
    (B : IntermediateField k L) (y : Fin m → L) (η : L →ₐ[k] P)
    (Ψ : L →ₐ[k] MvPowerSeries (Fin m) P) (hbig : LargeAction k P) (hsep : IsRelativelySeparating B y) (hfib : IsFibration B y η Ψ)
    (hcc : ConnectedComponents η Ψ) (hatt : IsAttracting Ψ) (hv : Fin m → MvPowerSeries (Fin m) P) (hgen : GeneratesAlgebra Ψ hv) :
    ∃ H : Hull η Ψ, H.hv = hv := by
  classical
  have _ : CompleteSpace P := isComplete_of_sphericallyComplete hbig.sph
  obtain ⟨G⟩ := hGlobalFrame m P hbig
  have hs : NormalizedData hv := ⟨fun l => hgen.2.1.1 l, fun l => (hgen.1 l).2⟩
  have hc : cellwiseInduction hv := hgen.2.1
  have hctr := hfib.ctr
  have hex : ∀ h, ∃ f : MvPowerSeries (Fin m) P, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted f ∧ subst hv f = Ψ h := fun h =>
    exists_restrict_of_approximation hs hc ⟨_, hctr.contr h⟩
      (fun ε hε => exists_approximation hS hP3 B y η Ψ hbig hsep hctr G hv hgen (Ψ h) (specialization_mem Ψ h) ε hε)
  set ex := extensionAlgebra hs hc hex
  have hspec : ∀ h, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (ex h) ∧ subst hv (ex h) = Ψ h := extension_spec hex
  have hη0 : ∀ h : L, h ≠ 0 → η h ≠ 0 := fun h hh => by
    intro e; exact hh ((map_eq_zero_iff η (η : L →+* P).injective).1 e)
  have hcls : ∀ h : L, h ≠ 0 → ∀ I, I ≠ 0 → ‖coeff I (ex h)‖ < ‖η h‖ := by
    intro h hh I hI
    have hd : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (ex h - C (η h)) := restrict_sub (hspec h).1 (restrict_C _)
    have hsd : subst hv (ex h - C (η h)) = Ψ h - C (η h) := by
      rw [subst_sub hs.isStandard, (hspec h).2, subst_C hs]
    have hmem : Ψ h - C (η h) ∈ specialization Ψ := by
      refine sub_mem (specialization_mem Ψ h) ?_
      have : (C (η h) : MvPowerSeries (Fin m) P) = η h • (1 : MvPowerSeries (Fin m) P) := by
        rw [smul_eq_C_mul, mul_one]
      rw [this]; exact Submodule.smul_mem _ _ (specialization_one Ψ)
    obtain ⟨I0, hI0⟩ := hatt _ hmem
    have hlt : supNorm (Ψ h - C (η h)) < ‖η h‖ := by
      rw [← hI0]
      rcases eq_or_ne I0 0 with rfl | hI0'
      · rw [coeff_zero_eq_constantCoeff_apply, map_sub, hctr.const h, constantCoeff_C, sub_self,
          norm_zero]
        exact norm_pos_iff.2 (hη0 h hh)
      · rw [map_sub, coeff_C, if_neg hI0', sub_zero]; exact hcc h hh I0 hI0'
    have e1 : coeff I (ex h) = coeff I (ex h - C (η h)) := by
      rw [map_sub, coeff_C, if_neg hI, sub_zero]
    rw [e1]
    refine (norm_coeff_le_supNorm (isBounded_of_restrict hd) I).trans_lt ?_
    rw [← supNorm_subst_eq hs hc hd, hsd]; exact hlt
  have hctr' : IsContraction B η ex := by
    refine ⟨fun h => ?_, fun h I => ?_, fun b hb => ?_⟩
    · rw [← constantCoeff_subst hs.zero, (hspec h).2, hctr.const h]
    · refine (norm_coeff_le_supNorm (isBounded_of_restrict (hspec h).1) I).trans ?_
      rw [← supNorm_subst_eq hs hc (hspec h).1, (hspec h).2]
      exact supNorm_le (norm_nonneg _) (hctr.contr h)
    · exact extension_eq hs hc hex (restrict_C _) (by rw [subst_C hs, hctr.cst b hb])
  have hjac : ‖linearPart hv‖ = 1 := by
    have hid : IsContraction B ((AlgHom.id k P).comp η) ex := by rw [AlgHom.id_comp]; exact hctr'
    obtain ⟨τ, hτ, hτe⟩ := hfib.univ P (AlgHom.id k P) (fun x => rfl) (Fin m) ex hid
    have hmap : ∀ f : MvPowerSeries (Fin m) P, map ((AlgHom.id k P : P →+* P)) f = f := fun f => by
      ext I; simp [coeff_map]
    have hτ0 : ∀ l, constantCoeff (τ l) = 0 := fun l => (hτ l).2
    have hσ0 : ∀ l, constantCoeff (subst hv (τ l)) = 0 := fun l => by
      rw [constantCoeff_subst hs.zero, hτ0]
    have hΨ : ∀ a, Ψ (y a) = subst (fun l => subst hv (τ l)) (Ψ (y a)) := fun a => by
      rw [← subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hτ0) hs.isStandard, ← hmap (Ψ (y a)),
        ← hτe, (hspec _).2, hmap]
    have e1 : linearPart (fun a => Ψ (y a)) = linearPart (fun a => Ψ (y a)) * (linearPart τ * linearPart hv) := by
      conv_lhs => rw [show (fun a => Ψ (y a)) = fun a => subst (fun l => subst hv (τ l)) (Ψ (y a))
        from funext hΨ]
      rw [subst_linear hσ0, subst_linear hs.zero]
    have e2 : linearPart τ * linearPart hv = 1 := by
      have := hfib.et
      have e3 : linearPart (fun a => Ψ (y a)) * (linearPart τ * linearPart hv - 1) = 0 := by
        rw [mul_sub, mul_one, ← e1, sub_self]
      exact sub_eq_zero.1 ((mul_eq_zero.1 e3).resolve_left this)
    have n1 := norm_linear_le (fun l => (hτ l).1)
    have n2 := norm_linear_le hs.int
    have n3 : ‖linearPart τ‖ * ‖linearPart hv‖ = 1 := by rw [← norm_mul, e2, norm_one]
    nlinarith [norm_nonneg (linearPart τ), norm_nonneg (linearPart hv)]
  exact ⟨⟨hv, fun l => (hgen.1 l).1, fun l => (hgen.1 l).2, hgen.2.1.1, hjac, ex,
    fun h => (hspec h).1, fun h => (hspec h).2, hcls⟩, rfl⟩

end Desingularization.SemistableReduction.RegularModels.HullDynamics.HullEndomorphisms
