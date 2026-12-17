import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.FreeDescent
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BestApproximation Cardinal

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ExtensionGenerators

namespace ExtensionData
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {P : Type u} [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {η : K →ₐ[k] P} {M : IntermediateField k K} {m : ℕ}
  (S : ExtensionData k P η M m) [CompleteSpace P]

theorem free_of_forall_smul_ne_self {A : Subfield P} (hA : S.Smallness A) {δ : S.AA ≃+* S.AA} (hδ : δ ∈ S.Γ)
    (hnf : ∀ u : Fin m → residue P, ∃ (r : ℕ) (c : Fin r → S.AA) (h : Fin r → M), (∀ s, (c s : P) ∈ S.K') ∧
      ‖∑ s, (c s : P) * η (h s)‖ ≤ 1 ∧
      MvPolynomial.eval u (reducedSeries (∑ s, (δ (c s) : P) • S.ex (h s))) ≠
        MvPolynomial.eval u (reducedSeries (∑ s, (c s : P) • S.ex (h s)))) :
    ∃ (s : ℕ) (a b : Fin s → S.AA), (∀ i, ‖(a i : P)‖ ≤ 1 ∧ ‖(b i : P)‖ ≤ 1) ∧
      ‖∑ i, (a i : P) * ((δ (b i) : P) - b i) - 1‖ < 1 := by
  have hnf' : ∀ u : Fin m → residue P, ∃ σ : S.Representation, ‖σ.coordinate‖ ≤ 1 ∧
      MvPolynomial.eval u (reducedSeries (σ.map hδ).basisElement) ≠ MvPolynomial.eval u (reducedSeries σ.basisElement) := by
    intro u
    obtain ⟨r, c, h, hc, h1, hne⟩ := hnf u
    refine ⟨⟨r, fun s => c s, h, hc⟩, h1, ?_⟩
    have e1 : (Representation.map hδ (⟨r, fun s => (c s : P), h, hc⟩ : S.Representation)).basisElement = ∑ s, (δ (c s) : P) • S.ex (h s) := by
      show ∑ s, differential δ (c s : P) • S.ex (h s) = _
      simp only [distance_of]
    rw [e1]; exact hne
  obtain ⟨d, lm, ρ, σ, h1, h1eq⟩ := one_mem hA hδ hnf'
  set w : Fin d → S.Representation := fun i => (ρ i).mul (((σ i).map hδ).sub (σ i)) with hwdef
  have hmapy : ∀ i, ‖((σ i).map hδ).coordinate‖ ≤ 1 := fun i => by
    rw [Representation.map_y, norm_distance hδ (σ i).y_mem]; exact (h1 i).2
  have hsuby : ∀ i, ‖(((σ i).map hδ).sub (σ i)).coordinate‖ ≤ 1 := fun i => by
    rw [Representation.sub_y, sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hmapy i) (by rw [norm_neg]; exact (h1 i).2))
  have hw1 : ∀ i, ‖(w i).coordinate‖ ≤ 1 := fun i => by
    simp only [w]; rw [Representation.mul_y, norm_mul]
    nlinarith [norm_nonneg (ρ i).coordinate, norm_nonneg (((σ i).map hδ).sub (σ i)).coordinate, (h1 i).1, hsuby i]
  have hwred : ∀ i, reducedSeries (w i).basisElement = reducedSeries (ρ i).basisElement * (reducedSeries ((σ i).map hδ).basisElement - reducedSeries (σ i).basisElement) := fun i => by
    simp only [w]
    rw [reduction_mul hA _ _ (h1 i).1 (hsuby i), reduction_sub hA _ _ (hmapy i) (h1 i).2]
  have h1' : (1 : MvPolynomial (Fin m) (residue P)) = ∑ i, lm i • reducedSeries (w i).basisElement := by
    rw [h1eq]; exact Finset.sum_congr rfl fun i _ => by rw [hwred]; rfl
  obtain ⟨x, hxK, hx1, hxr⟩ := descent hA w hw1 lm h1'
  have hab : ∀ i, x i * (ρ i).coordinate ∈ S.AA := fun i => S.AA.mul_mem (S.K'_AA _ (hxK i)) (ρ i).y_mem
  refine ⟨d, fun i => ⟨x i * (ρ i).coordinate, hab i⟩, fun i => ⟨(σ i).coordinate, (σ i).y_mem⟩, fun i => ⟨?_, (h1 i).2⟩, ?_⟩
  · show ‖x i * (ρ i).coordinate‖ ≤ 1
    rw [norm_mul]; nlinarith [hx1 i, (h1 i).1, norm_nonneg (x i), norm_nonneg (ρ i).coordinate]
  · have hsum : ∑ i, ((⟨x i * (ρ i).coordinate, hab i⟩ : S.AA) : P) *
        ((δ ⟨(σ i).coordinate, (σ i).y_mem⟩ : P) - (σ i).coordinate) = ∑ i, x i * (w i).coordinate := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [w]
      rw [Representation.mul_y, Representation.sub_y, Representation.map_y, differential, dif_pos (σ i).y_mem]; ring
    rw [hsum]
    have hle : ‖∑ i, x i * (w i).coordinate‖ ≤ 1 :=
      IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => by
        rw [norm_mul]; nlinarith [hx1 i, hw1 i, norm_nonneg (x i), norm_nonneg (w i).coordinate]
    exact (reduction_eq_iff hle (by rw [norm_one])).1 (by rw [hxr, reduction_one])

end ExtensionData

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ExtensionGenerators
