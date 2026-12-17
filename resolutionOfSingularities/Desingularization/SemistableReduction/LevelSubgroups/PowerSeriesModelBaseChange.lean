import Desingularization.SemistableReduction.LevelSubgroups.AnalyticFrames
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.PointwiseOrthonormalFrame
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.AffinoidFrames

theorem exists_baseChange_powerSeriesModel {k K P Q : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
    [Algebra k P] [NormedField Q] [IsUltrametricDist Q] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K}
    (S : PowerSeriesModel p η t j) (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) (hac : IsAlgClosed Q) (hsph : Desingularization.AbsorbingWords.SphericallyComplete Q)
    (honto : ∀ r : ℝ, 0 ≤ r → ∃ a : Q, ‖a‖ = r) (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖) :
    ∃ (A : Algebra k Q) (η' : @AlgHom k K Q _ _ _ _ A) (S' : @PowerSeriesModel k K Q _ _ _ _ A p η' n t j),
      @IsLargeValuedField k Q _ _ A ∧ (∀ g, η' g = i (η g)) ∧ (∀ c : k, @algebraMap k Q _ _ A c = i (algebraMap k P c)) ∧
      S'.M = S.M ∧ ∀ (h : S.M) (h' : S'.M), (h' : K) = h → S'.Φ h' = map i (S.Φ h) := by
  classical
  let A : Algebra k Q := (i.comp (algebraMap k P)).toAlgebra
  have hA : ∀ c : k, algebraMap k Q c = i (algebraMap k P c) := fun c => rfl
  let iA : P →ₐ[k] Q := { i with commutes' := fun c => rfl }
  have hiA : ∀ x, iA x = i x := fun x => rfl
  let η' : K →ₐ[k] Q := iA.comp η
  have hcomm : ∀ c : k, MvPowerSeries.map i (algebraMap k (MvPowerSeries (Fin n) P) c) =
      algebraMap k (MvPowerSeries (Fin n) Q) c := by
    intro c
    rw [MvPowerSeries.algebraMap_apply, MvPowerSeries.algebraMap_apply, MvPowerSeries.map_C]
    rfl
  let Φ' : S.M →ₐ[k] MvPowerSeries (Fin n) Q :=
    { (MvPowerSeries.map i).comp S.Φ.toRingHom with
      commutes' := fun c => by
        show MvPowerSeries.map i (S.Φ (algebraMap k S.M c)) = _
        rw [S.Φ.commutes]
        exact hcomm c }
  have hΦ' : ∀ h, Φ' h = MvPowerSeries.map i (S.Φ h) := fun h => rfl
  have hinj : Function.Injective i := i.injective
  have hvc : Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p (η'.comp S.M.val) Φ' := by
    refine ⟨fun h => ?_, fun h I => ?_, fun N m c hc => ?_⟩
    · rw [hΦ', MvPowerSeries.constantCoeff_map, S.vc.const h]
      rfl
    · rw [hΦ', MvPowerSeries.coeff_map, hi]
      have := S.vc.contr h I
      simpa [η', hiA, hi] using this
    · obtain ⟨r, h, a, ha, hco⟩ := S.vc.gen N m c hc
      refine ⟨r, h, fun s => i (a s), fun s => ?_, fun I hI => ?_⟩
      · have := ha s
        simpa [η', hiA, hi] using this
      · have e1 := hco I hI
        have e2 : coeff I (∑ s, i (a s) • Φ' (h s)) = i (coeff I (∑ s, a s • S.Φ (h s))) := by
          simp [hΦ', map_sum, MvPowerSeries.coeff_map]
        rw [e2, e1, ← MvPowerSeries.map_X (f := i), MvPowerSeries.coeff_map]
  let S' : PowerSeriesModel p η' t j :=
    { M := S.M, a := S.a, pow_mem := S.pow_mem, base_mem := S.base_mem, Φ := Φ', vc := hvc
      base := fun m I hI => by
        rw [hΦ', MvPowerSeries.coeff_map] at hI
        exact S.base m I (fun h0 => hI (by rw [h0, map_zero])) }
  refine ⟨A, η', S', ?_, fun g => rfl, hA, rfl, ?_⟩
  · refine ⟨hac, hsph, honto, fun c hc => ?_, ?_⟩
    · rw [hA, hi]; exact hP.triv c hc
    · obtain ⟨SP, hSP, hG⟩ := hP.unc
      refine ⟨i '' SP, fun hc => hSP (Set.countable_of_injective_of_countable_image hinj.injOn hc),
        fun G hG0 => ?_⟩
      let e : SP ≃ (i '' SP) := Equiv.Set.image i SP hinj
      set G' := MvPolynomial.rename e.symm G with hG'
      have hGG : G = MvPolynomial.rename e G' := by
        rw [hG', MvPolynomial.rename_rename, Equiv.self_comp_symm, MvPolynomial.rename_id_apply]
      have hG'0 : G' ≠ 0 := by
        intro h0; apply hG0; rw [hGG, h0, map_zero]
      have hval : ((Subtype.val : (i '' SP) → Q) ∘ e) = fun x : SP => iA (x : P) := by
        funext x; rfl
      rw [hGG, MvPolynomial.aeval_rename, hval, ← MvPolynomial.comp_aeval_apply, hiA, hi]
      exact hG G' hG'0
  · intro h h' hh
    have : h' = h := Subtype.ext hh
    subst this
    rfl

end Desingularization.SemistableReduction.AnalyticFrames.PointwiseOrthonormalFrame
