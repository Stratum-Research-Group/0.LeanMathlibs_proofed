import Desingularization.LogResolution.IsometricExtensions.PolydiscAutomorphismEvaluation
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.FiberSystems.ArtinSchreierTower Desingularization.LogResolution.FiberSystems.TranslateCoordinate

universe u
namespace Desingularization.LogResolution.FiberSystems

theorem invariantsBaseChange_of_towerProperties {p : ℕ} [Fact p.Prime] (hT : TowerProperties.{u} p) : InvariantsBaseChange.{u} p := by
  intro j P _ _ _ hP Δ ρ r w hρ hΔ hw hcard hinv Q _ _ i hQ hi
  haveI : CompleteSpace P := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete hP.sph
  haveI : CompleteSpace Q := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete hQ.sph
  haveI : CharP Q p := charP_of_injective_ringHom i.injective p
  have hwA : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 w := isAdmissibleSubst_of_isArtinSchreierTower hw
  have hwδ : ∀ δ ∈ Δ, ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (w m) = w m := fun δ hδ m =>
    ((hinv (w m) (hwA m).1.hasBoundedCoeffs).2 ⟨X m, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m, by rw [subst_eq_comp hwA, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X]⟩) δ hδ
  have hTP := hT j P hP r w hw
  have hw' : IsArtinSchreierTower p r (fun m => map i (w m)) := (hTP.2.2.2 Q i hi).1
  have hfibQ := (hTP.2.2.2 Q i hi).2.1
  have hTQ := hT j Q hQ r _ hw'
  have hD : ∀ δ' ∈ (fun δ m => map i (δ m)) '' Δ,
      Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ' ∧ ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ' (map i (w m)) = map i (w m) := by
    rintro _ ⟨δ, hδ, rfl⟩
    have hA := (hΔ.aut δ hδ).1
    obtain ⟨ρ1, h10, h11, hAd⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism hA
    refine ⟨QuotientPolydiscHomogeneity.isPolydiscAutomorphism_map i hi hA, fun m => ?_⟩
    rw [← QuotientPolydiscHomogeneity.map_comp i hi hAd h10 h11 (hwA m).1.hasBoundedCoeffs, hwδ δ hδ m]
  have hinj : Set.InjOn (fun δ (m : Fin j) => map i (δ m)) Δ := by
    intro δ _ δ' _ h
    funext m
    ext I
    have := congrArg (coeff I) (congrFun h m)
    simp only [coeff_map] at this
    exact i.injective this
  have hDenc : ((fun δ (m : Fin j) => map i (δ m)) '' Δ).encard = ((p ^ r : ℕ) : ℕ∞) := by
    rw [hinj.encard_image, hcard]
  have hF := fun a a' (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) (ha' : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a') =>
    evalTsum_eq_iff_exists_evalPoint_eq (fun m => (hTQ.1.1 m).1) (fun m => (hTQ.1.1 m).2) hTQ.1.2.1 hD hDenc hfibQ ha ha'
  refine ⟨fun f hf => ⟨fun hinvf => ?_, ?_⟩, fun a a' ha ha' => ?_⟩
  · obtain ⟨g, hg, rfl⟩ := exists_eq_comp_of_isArtinSchreierTower hT hQ hw' f hf fun x y hx hy hxy => by
      obtain ⟨δ, hδ, rfl⟩ := (hF x y hx hy).1 (fun m => congrFun hxy m)
      rw [← evalTsum_comp_of_isPolydiscAutomorphism (hD δ hδ).1 hx hf, hinvf δ hδ]
    exact ⟨g, hg, (subst_eq_comp (isAdmissibleSubst_of_isArtinSchreierTower hw') g).symm⟩
  · rintro ⟨g, hg, rfl⟩ δ hδ
    rw [subst_eq_comp (isAdmissibleSubst_of_isArtinSchreierTower hw')]
    obtain ⟨ρ1, h10, h11, hAd⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism (hD δ hδ).1
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_comp hAd (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_of_le (isAdmissibleSubst_of_isArtinSchreierTower hw') h10) h10 h11 hg]
    congr 1
    funext m
    exact (hD δ hδ).2 m
  · rw [hF a a' ha ha']
    constructor
    · rintro ⟨_, ⟨δ, hδ, rfl⟩, e⟩
      exact ⟨δ, hδ, fun m => congrFun e m⟩
    · rintro ⟨δ, hδ, e⟩
      exact ⟨_, ⟨δ, hδ, rfl⟩, funext e⟩

end Desingularization.LogResolution.FiberSystems
