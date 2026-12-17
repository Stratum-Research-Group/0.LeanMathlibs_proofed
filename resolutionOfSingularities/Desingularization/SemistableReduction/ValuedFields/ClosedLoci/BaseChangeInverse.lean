import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.FiberAlgEquiv
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.HullDynamics.TowerData Desingularization.SemistableReduction.RegularModels.HullDynamics.TranslationInvariance

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics

theorem exists_inverse_baseChange {p : ℕ} [Fact p.Prime] (hT : towerOfExtensions.{u} p) : invariantBaseChange.{u} p := by
  intro j P _ _ _ hP Δ ρ r w hρ hΔ hw hcard hinv Q _ _ i hQ hi
  haveI : CompleteSpace P := completeSpace_of_sphericallyComplete hP.sph
  haveI : CompleteSpace Q := completeSpace_of_sphericallyComplete hQ.sph
  haveI : CharP Q p := charP_of_injective_ringHom i.injective p
  have hwA : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.IsAdmissible 0 w := isAdmissible_of_tower hw
  have hwδ : ∀ δ ∈ Δ, ∀ m, comparison δ (w m) = w m := fun δ hδ m =>
    ((hinv (w m) (hwA m).1.isBounded).2 ⟨X m, hasBoundedCoeffs_X m, by rw [subst_eq_compose hwA, comp_X]⟩) δ hδ
  have hTP := hT j P hP r w hw
  have hw' : IsTower p r (fun m => map i (w m)) := (hTP.2.2.2 Q i hi).1
  have hfibQ := (hTP.2.2.2 Q i hi).2.1
  have hTQ := hT j Q hQ r _ hw'
  have hD : ∀ δ' ∈ (fun δ m => map i (δ m)) '' Δ,
      IsAutomorphism δ' ∧ ∀ m, comparison δ' (map i (w m)) = map i (w m) := by
    rintro _ ⟨δ, hδ, rfl⟩
    have hA := (hΔ.aut δ hδ).1
    obtain ⟨ρ1, h10, h11, hAd⟩ := isAdmissible_of_isAutomorphism hA
    refine ⟨QuotientAdmissibility.isAutomorphism_map i hi hA, fun m => ?_⟩
    rw [← QuotientAdmissibility.map_comp i hi hAd h10 h11 (hwA m).1.isBounded, hwδ δ hδ m]
  have hinj : Set.InjOn (fun δ (m : Fin j) => map i (δ m)) Δ := by
    intro δ _ δ' _ h
    funext m
    ext I
    have := congrArg (coeff I) (congrFun h m)
    simp only [coeff_map] at this
    exact i.injective this
  have hDenc : ((fun δ (m : Fin j) => map i (δ m)) '' Δ).encard = ((p ^ r : ℕ) : ℕ∞) := by
    rw [hinj.encard_image, hcard]
  have hF := fun a a' (ha : IsInDomain a) (ha' : IsInDomain a') =>
    mem_fiber_iff (fun m => (hTQ.1.1 m).1) (fun m => (hTQ.1.1 m).2) hTQ.1.2.1 hD hDenc hfibQ ha ha'
  refine ⟨fun f hf => ⟨fun hinvf => ?_, ?_⟩, fun a a' ha ha' => ?_⟩
  · obtain ⟨g, hg, rfl⟩ := isUnit_of_tower hT hQ hw' f hf fun x y hx hy hxy => by
      obtain ⟨δ, hδ, rfl⟩ := (hF x y hx hy).1 (fun m => congrFun hxy m)
      rw [← eval_comp_algEquiv (hD δ hδ).1 hx hf, hinvf δ hδ]
    exact ⟨g, hg, (subst_eq_compose (isAdmissible_of_tower hw') g).symm⟩
  · rintro ⟨g, hg, rfl⟩ δ hδ
    rw [subst_eq_compose (isAdmissible_of_tower hw')]
    obtain ⟨ρ1, h10, h11, hAd⟩ := isAdmissible_of_isAutomorphism (hD δ hδ).1
    rw [comp_comp hAd (isAdmissible_mono (isAdmissible_of_tower hw') h10) h10 h11 hg]
    congr 1; funext m; exact (hD δ hδ).2 m
  · rw [hF a a' ha ha']
    constructor
    · rintro ⟨_, ⟨δ, hδ, rfl⟩, e⟩; exact ⟨δ, hδ, fun m => congrFun e m⟩
    · rintro ⟨δ, hδ, e⟩; exact ⟨_, ⟨δ, hδ, rfl⟩, funext e⟩

end Desingularization.SemistableReduction.RegularModels.HullDynamics
