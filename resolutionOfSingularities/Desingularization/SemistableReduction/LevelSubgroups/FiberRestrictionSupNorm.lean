import Desingularization.SemistableReduction.LevelSubgroups.TaylorIsometry
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.AnalyticFrameExtension
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.AffinoidFrames

section
variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] {K P : Type u} [Field K] [Algebra k K]
  [NormedField P] [IsUltrametricDist P] [Algebra k P] {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ}
  {hj : j ≤ n} {κ : DiscQuotientKind} (Y : LevelData p η t j hj κ)

lemma supNorm_eq_of_coeff_mapDomain {σ τ : Type} (e : σ ≃ τ) {F : MvPowerSeries σ P} {G : MvPowerSeries τ P}
    (h : ∀ I, coeff I F = coeff (Finsupp.mapDomain e I) G) : Desingularization.NonarchimedeanAnalysis.supNorm F = Desingularization.NonarchimedeanAnalysis.supNorm G := by
  unfold Desingularization.NonarchimedeanAnalysis.supNorm
  calc (⨆ I, ‖coeff I F‖) = ⨆ I, ‖coeff ((Finsupp.domCongr e (M := ℕ)).toEquiv I) G‖ :=
        iSup_congr fun I => by
          rw [h, show (Finsupp.domCongr e (M := ℕ)).toEquiv I = Finsupp.mapDomain e I from by
            simp [Finsupp.equivMapDomain_eq_mapDomain]]
    _ = ⨆ J, ‖coeff J G‖ := Equiv.iSup_comp (g := fun J => ‖coeff J G‖) _

theorem norm_le_supNorm_restrictFiber_frame {d : ℕ} (h' : Fin d → Y.S.M) (A : Matrix (Fin d) (Fin d) Y.Kj)
    (horth : ∀ (y : Fin d → Y.Kj) a, ‖y a‖ ≤ ‖∑ b, (y b : P) * ∑ l, (A b l : P) * η (h' l)‖)
    (y : Fin d → P) (a : Fin d) :
    ‖y a‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (∑ b, y b • ∑ l, (A b l : P) • restrictToFrameVariables (j := j) (Y.S.Φ (h' l))) := by
  have : CompleteSpace P := Desingularization.AbsorbingWords.HahnSeriesApproximation.completeSpace_of_sphericallyComplete Y.T.big.sph
  have hc := Y.hull_cartesian d h' A horth y a
  obtain ⟨e, Ψ, ⟨c, hcA, hc0, hcΨ⟩, hΨ⟩ := Y.Hj_over
  set G := ∑ b, y b • ∑ l, (A b l : P) • Y.Hj.ex (h' l) with hG
  have hGb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs G := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun b _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_smul _ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _
    fun l _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_smul _ (isBoundedCoeff_of_isRestricted (Y.Hj.restr _)))
  have hs : HasSubst c := hasSubst_of_constantCoeff_zero hc0
  have hsub : subst c G = ∑ b, y b • ∑ l, (A b l : P) • Ψ (h' l) := by
    rw [← substAlgHom_apply hs, hG, map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_smul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_smul, substAlgHom_apply, hcΨ]
  refine hc.trans ((supNorm_le_supNorm_subst_of_isAutomorphism hcA hc0 hGb).trans (le_of_eq ?_))
  rw [hsub]
  apply supNorm_eq_of_coeff_mapDomain e
  intro I
  simp only [map_sum, MvPowerSeries.coeff_smul, hΨ]

omit [IsUltrametricDist P] [Algebra k P] in
lemma coeff_restrictFiber (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) (J : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) :
    coeff J (restrictToFrameVariables (j := j) F) = coeff (Finsupp.mapDomain Subtype.val J) F := rfl

lemma norm_coeff_sum_smul_restrictFiber_le (hT1 : ∀ (h : Y.S.M) (x : Y.KKj), (x : P) = η h → Y.tayj x = Y.S.Φ h)
    (hT2 : ∀ h : Y.S.M, η h ∈ Y.KKj)
    (hT3 : ∀ x : Y.KKj, (x : P) ∈ Y.Kj → Desingularization.NonarchimedeanAnalysis.VarsSubset {m : Fin n | (m : ℕ) < j} (Y.tayj x))
    {d : ℕ} (h' : Fin d → Y.S.M) (A : Fin d → Y.Kj) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) :
    ‖coeff I (∑ l, (A l : P) • restrictToFrameVariables (j := j) (Y.S.Φ (h' l)))‖ ≤ ‖∑ l, (A l : P) * η (h' l)‖ := by
  let incl : Y.Kj →+* Y.KKj := Subfield.inclusion Y.Kj_le
  let yK : Fin d → Y.KKj := fun l => ⟨η (h' l), hT2 (h' l)⟩
  set x : Y.KKj := ∑ l, incl (A l) * yK l with hx
  have hxP : (x : P) = ∑ l, (A l : P) * η (h' l) := by
    rw [hx, AddSubmonoidClass.coe_finsetSum]; rfl
  have hfib : restrictToFrameVariables (j := j) (Y.tayj x) = ∑ l, (A l : P) • restrictToFrameVariables (j := j) (Y.S.Φ (h' l)) := by
    rw [hx, map_sum]
    simp only [map_mul]
    rw [show (∑ l, Y.tayj (incl (A l)) * Y.tayj (yK l)) = ∑ l, Y.tayj (incl (A l)) * Y.S.Φ (h' l) from
      Finset.sum_congr rfl fun l _ => by rw [hT1 (h' l) (yK l) rfl]]
    ext J
    rw [coeff_restrictFiber]
    simp only [map_sum, MvPowerSeries.coeff_smul]
    refine Finset.sum_congr rfl fun l _ => ?_
    have := congrArg (coeff (R := P) J) (restrictFiber_mul_of_varsSubset (j := j) (hT3 (incl (A l)) (A l).2) (Y.S.Φ (h' l)))
    rw [MvPowerSeries.coeff_smul, Y.tayj_c] at this
    exact this
  rw [← hfib, ← hxP]
  exact Y.tayj_le x _

end
end Desingularization.SemistableReduction.AnalyticFrames.AnalyticFrameExtension
