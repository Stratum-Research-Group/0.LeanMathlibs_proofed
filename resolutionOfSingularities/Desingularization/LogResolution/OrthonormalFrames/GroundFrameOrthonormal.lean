import Desingularization.LogResolution.OrthonormalFrames.OrthonormalFrame
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.OrthonormalFrameExistence
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.DeckTransformations.FlagMatrix Desingularization.LogResolution.DeckTransformations.OrthonormalFrames

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P]
  {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {n n' j m : ℕ} {T : SettingWithHull p η n n' j m} (F : OrthonormalFlagFrame T.toUltrametricSetting)

theorem isOrthonormalFrame_fFiniteGroundFrame : IsOrthonormalFrame p (fFiniteGroundFrame F) T.K'.subtype F.x := by
  refine ⟨basis_zero F, F.x_le, fun b l => ?_⟩
  exact F.orth (fun a => (b a : P)) (fun a => (b a).2) l

theorem adjoinRangeClosure_subset : adjoinRangeClosure T.K'.subtype F.x ⊆ T.toUltrametricSetting.adjoinRangeClosure := by
  unfold adjoinRangeClosure UltrametricSetting.adjoinRangeClosure
  refine closure_mono ?_
  rw [SetLike.coe_subset_coe, Subring.closure_le]
  rintro y (⟨c, rfl⟩ | ⟨a, rfl⟩)
  · exact Subring.subset_closure (Or.inl c.2)
  · rw [F.x_eq a]
    refine Subring.sum_mem _ fun l _ => Subring.mul_mem _ ?_ ?_
    · exact Subring.subset_closure (Or.inl (F.A_mem a l))
    · exact Subring.subset_closure (Or.inr ⟨F.h l, rfl⟩)

theorem exists_isRestricted_evalMap_eq_of_mem : ∀ y ∈ adjoinRangeClosure T.K'.subtype F.x, ∃ c : MvPowerSeries (Fin F.M) T.K', Desingularization.NonarchimedeanAnalysis.IsRestricted c ∧
    (∀ I, ‖coeff I c‖ ≤ ‖y‖) ∧ evalMap T.K'.subtype F.x c = y := by
  intro y hy
  obtain ⟨c, hcR, hcK, hcy⟩ := F.aff y (adjoinRangeClosure_subset F hy)
  let c' : MvPowerSeries (Fin F.M) T.K' := fun I => ⟨coeff I c, (hcK I).1⟩
  have hc' : ∀ I, ((coeff I c' : T.K') : P) = coeff I c := fun I => rfl
  have hmap : MvPowerSeries.map T.K'.subtype c' = c := by
    ext I
    rw [coeff_map]
    exact hc' I
  refine ⟨c', fun ε hε => ?_, fun I => ?_, ?_⟩
  · refine (hcR ε hε).subset fun I hI => ?_
    simp only [Set.mem_setOf_eq] at hI ⊢
    exact hI
  · exact (hcK I).2
  · unfold evalMap
    rw [hmap]
    exact hcy

theorem sphericallyComplete_top : Desingularization.AbsorbingWords.SphericallyComplete (⊤ : Subfield T.K') := by
  intro S hS hmeet
  let f : (⊤ : Subfield T.K') × ℝ → T.K' × ℝ := fun a => ((a.1 : T.K'), a.2)
  have hd : ∀ a b : (⊤ : Subfield T.K'), dist a b = dist (a : T.K') (b : T.K') := fun a b => rfl
  obtain ⟨z, hz⟩ := T.sph (f '' S) (hS.image f) (by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    obtain ⟨w, hwa, hwb⟩ := hmeet a ha b hb
    refine ⟨(w : T.K'), ?_, ?_⟩
    · simp only [Metric.mem_closedBall] at hwa ⊢
      rw [← hd]; exact hwa
    · simp only [Metric.mem_closedBall] at hwb ⊢
      rw [← hd]; exact hwb)
  refine ⟨⟨z, Subfield.mem_top z⟩, ?_⟩
  simp only [Set.mem_iInter, Metric.mem_closedBall] at hz ⊢
  intro a ha
  rw [hd]
  exact hz (f a) ⟨a, ha, rfl⟩

theorem isOrthonormalFrame_and_sphericallyComplete : IsOrthonormalFrame p (fFiniteGroundFrame F) T.K'.subtype F.x ∧
    (∀ y ∈ adjoinRangeClosure T.K'.subtype F.x, ∃ c : MvPowerSeries (Fin F.M) T.K', Desingularization.NonarchimedeanAnalysis.IsRestricted c ∧ (∀ I, ‖coeff I c‖ ≤ ‖y‖) ∧
      evalMap T.K'.subtype F.x c = y) ∧
    Desingularization.AbsorbingWords.SphericallyComplete (⊤ : Subfield T.K') :=
  ⟨isOrthonormalFrame_fFiniteGroundFrame F, exists_isRestricted_evalMap_eq_of_mem F, sphericallyComplete_top (T := T)⟩

end
end Desingularization.LogResolution.DeckTransformations.OrthonormalFrameExistence
