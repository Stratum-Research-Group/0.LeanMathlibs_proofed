import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.ResidueComparison
open MvPowerSeries Filter Topology
universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.FrobeniusDecomposition
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [hp : Fact p.Prime] [CharP k p] {η : K →ₐ[k] P} {n j : ℕ}
  {t : Fin n → K} {hj : j ≤ n} (Y : ChartDatum p η t j hj .top)

lemma extendedSupNorm_nonneg {Q : Type u} [NormedField Q] (δ : Fin j → series j Q) : 0 ≤ Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.supNorm δ :=
  Real.iSup_nonneg fun _ => SeriesComposition.supNorm_nonneg _

lemma supNorm_le_extendedSupNorm {Q : Type u} [NormedField Q] (δ : Fin j → series j Q) (m : Fin j) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (δ m - X m) ≤ Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.supNorm δ := by
  unfold Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.supNorm
  exact le_ciSup (f := fun m => Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (δ m - X m)) (Set.finite_range _).bddAbove m

theorem exists_degree (hUU : HullDynamics.unitSubgroup.{u} p) (hTay : HullDynamics.taylorExpansion.{u} p) (δ₀ : Fin j → series j Y.P₀) (hδ : IsAutomorphism δ₀)
    (hd1 : Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.supNorm δ₀ < 1) :
    ∃ d : Y.Kj ≃+* Y.Kj, (∀ (g : series j Y.P₀) (hg : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded g) (hg' : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded (comparison δ₀ g)),
      d (inclusion Y ⟨g, hg⟩) = inclusion Y ⟨comparison δ₀ g, hg'⟩) ∧ (∀ x, ‖d x - x‖ ≤ Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.supNorm δ₀ * ‖x‖) := by
  haveI : CompleteSpace Y.P₀ := SeriesComposition.completeSpace_of_sphericallyComplete Y.big₀.sph
  haveI : CompleteSpace Y.Kj := SeriesComposition.completeSpace_of_sphericallyComplete Y.Kj_sph
  haveI : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  haveI : CharP Y.P₀ p := charP_of_injective_algebraMap (algebraMap k Y.P₀).injective p
  haveI : IsAlgClosed Y.P₀ := Y.big₀.ac
  have root : ∀ a : Y.P₀, ∃ b : Y.P₀, b ^ p = a :=
    fun a => IsAlgClosed.exists_pow_nat_eq a hp.out.pos
  set c := Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.supNorm δ₀ with hcdef
  have hc0 : 0 ≤ c := extendedSupNorm_nonneg δ₀
  have hbz : ∀ m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded (δ₀ m - X m) :=
    fun m => SeriesComposition.hasBoundedCoeffs_sub ⟨1, (hδ.1 m).1⟩ (SeriesComposition.hasBoundedCoeffs_X m)
  set z : Fin j → Y.Kj := fun m => inclusion Y ⟨δ₀ m - X m, hbz m⟩ with hz
  have hzc : ∀ m, ‖z m‖ ≤ c := fun m => by
    rw [hz, norm_embedding]
    exact supNorm_le_extendedSupNorm δ₀ m
  obtain ⟨T, hT, -⟩ := hTay Y.Kj (Fin j) Y.uj Y.opbj
  obtain ⟨φ, hφu, hφc, -⟩ := (hUU Y.Kj (Fin j) Y.uj Y.opbj Y.Kj (RingHom.id _) (fun x => le_rfl)).2
    inferInstance T hT z c hc0 hd1 hzc
  simp only [RingHom.id_apply] at hφu hφc
  have hsurj := surjective_of_dist_lt φ hc0 hd1 hφc
  refine ⟨RingEquiv.ofBijective φ ⟨φ.injective, hsurj⟩, ?_, fun x => hφc x⟩
  obtain ⟨ρ, hρ0, hρ1, hA⟩ := SeriesComposition.isAdmissible_of_isAutomorphism hδ
  have hiu : ∀ m, inclusion Y (residueElement m) = Y.uj m := fun m => by
    apply Subtype.ext
    rw [embedding_val]
    exact (Y.uj_eq m (liftIntegers Y (residueElement m)) (lift_X hj m)).symm
  have key := defect_le root (φ.comp (inclusion Y)) ((inclusion Y).comp (comparisonResidue hA hρ0 hρ1))
    (fun m => by
      simp only [RingHom.comp_apply, hiu, hφu]
      rw [← hiu, hz, ← RingHom.map_add]
      congr 1
      apply Subtype.ext
      show X m + (δ₀ m - X m) = comparison δ₀ (X m)
      rw [SeriesComposition.comp_X]; ring)
    (fun m => by
      simp only [RingHom.comp_apply]
      rw [norm_eq_of_dist_lt hd1 (hφc _), norm_embedding]
      exact (SeriesComposition.supNorm_X m).le)
    hc0 hd1
    (fun g => by
      simp only [RingHom.comp_apply]
      have e : φ (inclusion Y g) - inclusion Y (comparisonResidue hA hρ0 hρ1 g) =
          (φ (inclusion Y g) - inclusion Y g) + -(inclusion Y (comparisonResidue hA hρ0 hρ1 g - g)) := by
        rw [map_sub]; ring
      rw [e]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · rw [← norm_embedding]; exact hφc _
      · rw [norm_neg, norm_embedding]
        exact supNorm_comp_sub_le hρ0 hρ1 hc0 hA (supNorm_le_extendedSupNorm δ₀) g.2)
  intro g hg hg'
  have := congrArg (fun f => f ⟨g, hg⟩) key
  simp only [RingHom.comp_apply] at this
  exact this

end
end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.FrobeniusDecomposition
