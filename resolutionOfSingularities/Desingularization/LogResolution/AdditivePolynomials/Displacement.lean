import Desingularization.LogResolution.AdditivePolynomials.BoundedSeriesComposition
open MvPowerSeries Filter Topology
universe u
namespace Desingularization.LogResolution.AnalyticFrames.FrobeniusDecomposition
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [hp : Fact p.Prime] [CharP k p] {η : K →ₐ[k] P} {n j : ℕ}
  {t : Fin n → K} {hj : j ≤ n} (Y : DescentLevel p η t j hj .top)

lemma displacement_nonneg {Q : Type u} [NormedField Q] (δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) : 0 ≤ displacement δ :=
  Real.iSup_nonneg fun _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _

lemma supNorm_sub_X_le_displacement {Q : Type u} [NormedField Q] (δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) (m : Fin j) :
    Desingularization.NonarchimedeanAnalysis.supNorm (δ m - X m) ≤ displacement δ := by
  unfold displacement
  exact le_ciSup (f := fun m => Desingularization.NonarchimedeanAnalysis.supNorm (δ m - X m)) (Set.finite_range _).bddAbove m

theorem exists_ringEquiv_ofBoundedBaseSeries_comp (hUU : FiberSystems.RingHomUniqueAndDisplaced.{u} p) (hTay : FiberSystems.ExistsUniqueTaylorMap.{u} p) (δ₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀) (hδ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ₀)
    (hd1 : displacement δ₀ < 1) :
    ∃ d : Y.Kj ≃+* Y.Kj, (∀ (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀) (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) (hg' : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ₀ g)),
      d (ofBoundedBaseSeries Y ⟨g, hg⟩) = ofBoundedBaseSeries Y ⟨Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ₀ g, hg'⟩) ∧ (∀ x, ‖d x - x‖ ≤ displacement δ₀ * ‖x‖) := by
  haveI : CompleteSpace Y.P₀ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete Y.big₀.sph
  haveI : CompleteSpace Y.Kj := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete Y.Kj_sph
  haveI : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  haveI : CharP Y.P₀ p := charP_of_injective_algebraMap (algebraMap k Y.P₀).injective p
  haveI : IsAlgClosed Y.P₀ := Y.big₀.ac
  have root : ∀ a : Y.P₀, ∃ b : Y.P₀, b ^ p = a :=
    fun a => IsAlgClosed.exists_pow_nat_eq a hp.out.pos
  set c := displacement δ₀ with hcdef
  have hc0 : 0 ≤ c := displacement_nonneg δ₀
  have hbz : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (δ₀ m - X m) :=
    fun m => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub ⟨1, (hδ.1 m).1⟩ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m)
  set z : Fin j → Y.Kj := fun m => ofBoundedBaseSeries Y ⟨δ₀ m - X m, hbz m⟩ with hz
  have hzc : ∀ m, ‖z m‖ ≤ c := fun m => by
    rw [hz, norm_ofBoundedBaseSeries]
    exact supNorm_sub_X_le_displacement δ₀ m
  obtain ⟨T, hT, -⟩ := hTay Y.Kj (Fin j) Y.uj Y.opbj
  obtain ⟨φ, hφu, hφc, -⟩ := (hUU Y.Kj (Fin j) Y.uj Y.opbj Y.Kj (RingHom.id _) (fun x => le_rfl)).2
    inferInstance T hT z c hc0 hd1 hzc
  simp only [RingHom.id_apply] at hφu hφc
  have hsurj := surjective_of_norm_sub_le φ hc0 hd1 hφc
  refine ⟨RingEquiv.ofBijective φ ⟨φ.injective, hsurj⟩, ?_, fun x => hφc x⟩
  obtain ⟨ρ, hρ0, hρ1, hA⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism hδ
  have hiu : ∀ m, ofBoundedBaseSeries Y (boundedX m) = Y.uj m := fun m => by
    apply Subtype.ext
    rw [ofBoundedBaseSeries_val]
    exact (Y.uj_eq m (extendBoundedSeries Y (boundedX m)) (baseToAll_X hj m)).symm
  have key := ringHom_eq_of_norm_sub_le_mul_supNorm root (φ.comp (ofBoundedBaseSeries Y)) ((ofBoundedBaseSeries Y).comp (compRingHom hA hρ0 hρ1))
    (fun m => by
      simp only [RingHom.comp_apply, hiu, hφu]
      rw [← hiu, hz, ← (ofBoundedBaseSeries Y).map_add]
      congr 1
      apply Subtype.ext
      show X m + (δ₀ m - X m) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ₀ (X m)
      rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X]; ring)
    (fun m => by
      simp only [RingHom.comp_apply]
      rw [norm_eq_of_norm_sub_le hd1 (hφc _), norm_ofBoundedBaseSeries]
      exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_X m).le)
    hc0 hd1
    (fun g => by
      simp only [RingHom.comp_apply]
      have e : φ (ofBoundedBaseSeries Y g) - ofBoundedBaseSeries Y (compRingHom hA hρ0 hρ1 g) =
          (φ (ofBoundedBaseSeries Y g) - ofBoundedBaseSeries Y g) + -(ofBoundedBaseSeries Y (compRingHom hA hρ0 hρ1 g - g)) := by
        rw [map_sub]; ring
      rw [e]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · rw [← norm_ofBoundedBaseSeries]; exact hφc _
      · rw [norm_neg, norm_ofBoundedBaseSeries]
        exact supNorm_comp_sub_le hρ0 hρ1 hc0 hA (supNorm_sub_X_le_displacement δ₀) g.2)
  intro g hg hg'
  have := congrArg (fun f => f ⟨g, hg⟩) key
  simp only [RingHom.comp_apply] at this
  exact this

end
end Desingularization.LogResolution.AnalyticFrames.FrobeniusDecomposition
