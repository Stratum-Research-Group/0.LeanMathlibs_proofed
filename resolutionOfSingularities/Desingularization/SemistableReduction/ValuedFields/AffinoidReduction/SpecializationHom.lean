import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.Specialization
universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.PullbackAmalgamation

section
variable {E' E N S : Type u} [NormedField E'] [NormedField E] [NormedField N] [NormedField S]
  [IsUltrametricDist S] [IsUltrametricDist N] {σ : E' →+* E} {f : E' →+* N} {f₁ : N →+* S}
  {f₂ : E →+* S} {d : ℕ} {b : Fin d → E}

theorem specialization_hom (D : GluingData σ f f₁ f₂ b) (hN : Desingularization.SemistableReduction.RegularModels.GeometricFields.IsSphericallyComplete N) (Hs : Subfield S)
    (hHs : ∀ x, x ∈ Hs ↔ x ∈ span f₁ f₂ b) : Desingularization.SemistableReduction.RegularModels.GeometricFields.IsSphericallyComplete Hs := by
  intro T hT hpair
  have hex : ∀ x : Hs, ∃ c : Fin d → N, (x : S) = ∑ i, f₁ (c i) * f₂ (b i) :=
    fun x => (hHs x).1 x.2
  choose co hco using hex
  have hdiff : ∀ x y : Hs, dist x y = ‖∑ i, f₁ (co x i - co y i) * f₂ (b i)‖ := by
    intro x y
    rw [Subtype.dist_eq, dist_eq_norm, hco x, hco y]
    simp only [map_sub, sub_mul, Finset.sum_sub_distrib]
  have hcd : ∀ x y : Hs, ∀ i, ‖co x i - co y i‖ ≤ dist x y := by
    intro x y i
    rw [hdiff]
    exact norm_coord_le D (fun i => co x i - co y i) i
  have hr : ∀ a ∈ T, 0 ≤ a.2 := by
    intro a ha
    obtain ⟨z, hz, -⟩ := hpair a ha a ha
    exact le_trans dist_nonneg (Metric.mem_closedBall.1 hz)
  have hcoord : ∀ i, ∃ n : N, ∀ a ∈ T, ‖n - co a.1 i‖ ≤ a.2 := by
    intro i
    let Ti : Set (N × ℝ) := (fun a : Hs × ℝ => (co a.1 i, a.2)) '' T
    obtain ⟨n, hn⟩ := hN Ti (hT.image _) (by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨a', ha', rfl⟩
      obtain ⟨z, hz, hz'⟩ := hpair a ha a' ha'
      refine ⟨co z i, ?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_eq_norm]
        exact le_trans (hcd z a.1 i) (Metric.mem_closedBall.1 hz)
      · rw [Metric.mem_closedBall, dist_eq_norm]
        exact le_trans (hcd z a'.1 i) (Metric.mem_closedBall.1 hz'))
    refine ⟨n, fun a ha => ?_⟩
    have h := Set.mem_iInter₂.1 hn (co a.1 i, a.2) ⟨a, ha, rfl⟩
    rw [Metric.mem_closedBall, dist_eq_norm] at h
    exact h
  choose n hn using hcoord
  refine ⟨⟨∑ i, f₁ (n i) * f₂ (b i), (hHs _).2 ⟨n, rfl⟩⟩, Set.mem_iInter₂.2 fun a ha => ?_⟩
  rw [Metric.mem_closedBall, Subtype.dist_eq, dist_eq_norm, hco a.1]
  have hsub : (∑ i, f₁ (n i) * f₂ (b i)) - ∑ i, f₁ (co a.1 i) * f₂ (b i) =
      ∑ i, f₁ (n i - co a.1 i) * f₂ (b i) := by
    simp only [map_sub, sub_mul, Finset.sum_sub_distrib]
  rw [hsub]
  exact norm_sum_le f₁ D.hf₁ f₂ D.hf₂ b D.hb _ (hr a ha) fun i => hn i a ha

end
end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.PullbackAmalgamation
