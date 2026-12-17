import Desingularization.LogResolution.IsometricExtensions.RadicialSubstitution
open scoped NNReal Topology
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Filter

universe u
namespace Desingularization.LogResolution.FiberSystems.ArtinSchreierTower

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {p : ℕ}
  [hp : Fact p.Prime] [CharP P p]

lemma subst_eq_comp {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hw : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 w) (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : subst w g = Desingularization.NonarchimedeanAnalysis.Polydisc.comp w g :=
  (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst (constantCoeff_eq_zero_of_isAdmissibleSubst hw) g).symm

variable (p) in
structure TowerProperties (w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Prop where
  adm : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 w
  jac : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian w)
  bas : ∃ (ι : Type) (_ : Fintype ι) (b : ι → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P), IsPullbackOrthonormalBasis w b
  rad : ∃ e c, IsRadicial p w e c
  iso : IsPullbackIsometry w

lemma subst_subst_artinSchreierSubst_eq_comp {w v : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hw : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 w) (a : Fin j) {π : P} (hπ : ‖π‖ ≤ 1) :
    (fun m => (subst w (subst (artinSchreierSubst p a π) (v m) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) =
      fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp w (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (artinSchreierSubst p a π) (v m)) := by
  funext m
  rw [subst_eq_comp (isAdmissibleSubst_artinSchreierSubst p hp.out.one_lt.le a hπ), subst_eq_comp hw]

theorem towerProperties_of_isArtinSchreierTower {r : ℕ} {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (h : IsArtinSchreierTower p r w) : TowerProperties p w := by
  induction h with
  | base v hv =>
    exact ⟨isAdmissibleSubst_of_isAutFixingOrigin hv, hasConstantNorm_jacobian_of_isPolydiscAutomorphism hv.1, ⟨Unit, inferInstance, _, isPullbackOrthonormalBasis_one_of_isAutFixingOrigin hv⟩,
      ⟨0, 0, isRadicial_of_isAutFixingOrigin hv⟩, isPullbackIsometry_of_isAutFixingOrigin hv⟩
  | step r w a π v hw hπ0 hπ1 hv ih =>
    have hA := isAdmissibleSubst_artinSchreierSubst p hp.out.one_lt.le a hπ1.le
    have hV := isAdmissibleSubst_of_isAutFixingOrigin hv
    have hu : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp (artinSchreierSubst p a π) (v m) := isAdmissibleSubst_comp hA hV
    rw [subst_subst_artinSchreierSubst_eq_comp ih.adm a hπ1.le]
    refine ⟨isAdmissibleSubst_comp ih.adm hu, ?_, ?_, ?_,
      isPullbackIsometry_comp ih.adm hu ih.iso (isPullbackIsometry_comp hA hV (isPullbackIsometry_artinSchreierSubst hπ1) (isPullbackIsometry_of_isAutFixingOrigin hv))⟩
    · rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.jacobian_comp ih.adm hu le_rfl zero_lt_one]
      refine hasConstantNorm_mul (hasConstantNorm_comp ih.adm ?_) ih.jac
      rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.jacobian_comp hA hV le_rfl zero_lt_one]
      exact hasConstantNorm_mul (hasConstantNorm_comp hA (hasConstantNorm_jacobian_of_isPolydiscAutomorphism hv.1)) (hasConstantNorm_jacobian_artinSchreierSubst p a hπ0)
    · obtain ⟨ι, _, b, hb⟩ := ih.bas
      exact ⟨ι × (Fin p × Unit), inferInstance, _,
        isPullbackOrthonormalBasis_comp ih.adm hu hb (isPullbackOrthonormalBasis_comp hA hV (isPullbackOrthonormalBasis_artinSchreierSubst hπ1) (isPullbackOrthonormalBasis_one_of_isAutFixingOrigin hv))⟩
    · obtain ⟨e, c, hr⟩ := ih.rad
      exact ⟨_, _, isRadicial_comp ih.adm hu hr (isRadicial_comp hA hV (isRadicial_artinSchreierSubst hπ1) (isRadicial_of_isAutFixingOrigin hv))⟩

theorem isQuotientPolydisc_of_towerProperties {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (h : TowerProperties p w) : Desingularization.NonarchimedeanAnalysis.Polydisc.IsQuotientPolydisc p w := by
  have hs : ∀ g, subst w g = Desingularization.NonarchimedeanAnalysis.Polydisc.comp w g := subst_eq_comp h.adm
  refine ⟨fun m => isAdmissibleSubst_zero_iff.1 h.adm m, h.jac, ?_, ?_⟩
  · obtain ⟨ι, _, b, hb⟩ := h.bas
    have hb' := isPullbackOrthonormalBasis_reindex (Fintype.equivFin ι) hb
    refine ⟨_, _, hb'.1, fun f hf => ?_, fun c hc i => ?_⟩
    · simp only [hs]; exact hb'.2.1 f hf
    · simp only [hs]; exact hb'.2.2 c hc i
  · obtain ⟨e, c, hr⟩ := h.rad
    refine ⟨e, c, hr.2.1, fun f hf => ?_⟩
    simp only [hs]; exact hr.2.2 f hf

theorem supNorm_subst_eq_of_towerProperties {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (h : TowerProperties p w) (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) :
    Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (subst w g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ∧ Desingularization.NonarchimedeanAnalysis.supNorm (subst w g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = Desingularization.NonarchimedeanAnalysis.supNorm g := by
  rw [subst_eq_comp h.adm]
  exact ⟨Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp h.adm le_rfl zero_le_one hg, h.iso g hg⟩

end

end Desingularization.LogResolution.FiberSystems.ArtinSchreierTower
