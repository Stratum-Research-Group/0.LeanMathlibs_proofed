import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.BallInLogCoordinates
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.GaussNormAndCarriers
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.PGeneratingSets
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ExistsBallFamily
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k : Type u} [Field k]

theorem isAdaptedToChart_of_isBallTranslation (hBA : BallCarrier k) {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']
    (i : K →ₐ[k] K') {T : K'} {π : IdealSheaf k K} {Ay : Subalgebra k K} {r c d : ℕ} {e : Fin r → Kˣ}
    {Q : AddSubmonoid (Fin r → ℤ)} {y : Fin c → K} {W : Fin d → K} {a₀ : Fin r → ℤ}
    (hLC : LogCharts.IsLogChart π Ay e Q y W a₀) (hvars : IsAlgIndepGenerators i ![T]) {p : LocalPresentation k K'}
    {eb : Fin p.N ≃ (Fin r ⊕ Fin c ⊕ Fin d)} (hball : IsBallTranslation i (logCoords e y W) (logCoordFlags r c d) T p eb)
    (hε : ∀ a, p.ε a = logCoordFlags r c d (eb a)) {A' : Subalgebra k K'} (hA' : GlobalPresentations.IsAffineChart A') (hle : Ay.map i ≤ A')
    (hT : T ∈ A') (hkeep : Preserves p.τ A') : p.IsAdaptedToChart A' := by
  have hPG := hLC.2.2.2.2.1
  have hTp : p.T = T := hball.1
  set A₀ : Subalgebra k K' := Algebra.adjoin k (i '' (Ay : Set K) ∪ (∅ : Set K'))
  have hA₀ : A₀ ≤ A' := Algebra.adjoin_le (by
    rintro _ (⟨x, hx, rfl⟩ | h)
    · exact hle ⟨x, hx, rfl⟩
    · exact h.elim)
  have hPG' : IsPGenerating A₀ (i '' ({f | ∃ a ∈ Q, f = LogCharts.laurentMonomial e a} ∪ Set.range y ∪ Set.range W)) :=
    IsPGenerating.adjoin_image_union i hPG (fun x hx => ⟨x, hx, rfl⟩) (Set.empty_subset _) (by
      rintro _ ⟨x, hx, rfl⟩
      exact Algebra.subset_adjoin (Or.inl ⟨x, hPG.2.1 hx, rfl⟩))
  refine hBA A₀ A' p (fun a => i (logCoords e y W (eb a))) ![T] hA' hA₀
    (hTp ▸ hT) hkeep ?_ ?_ ?_ ?_ ?_
  · intro a; rw [hε a, hTp]; exact hball.2 a
  · intro b
    have hb : (![T] : Fin 1 → K') b = T := by fin_cases b; rfl
    rw [hb]; have := p.apply_radius; rwa [hTp] at this
  · rw [eq_top_iff, ← hvars.2, IntermediateField.adjoin_le_iff]
    rintro _ (⟨x, rfl⟩ | ⟨b, rfl⟩)
    · obtain ⟨a, ha, b, hb, -, rfl⟩ := hLC.1.2.1 x
      rw [map_div₀]
      exact div_mem (IntermediateField.subset_adjoin _ _ (Or.inl (Algebra.subset_adjoin (Or.inl ⟨a, ha, rfl⟩))))
        (IntermediateField.subset_adjoin _ _ (Or.inl (Algebra.subset_adjoin (Or.inl ⟨b, hb, rfl⟩))))
    · exact IntermediateField.subset_adjoin _ _ (Or.inr ⟨b, rfl⟩)
  · refine ⟨i '' ({f | ∃ a ∈ Q, f = LogCharts.laurentMonomial e a} ∪ Set.range y ∪ Set.range W), hPG', ?_⟩
    rintro _ ⟨f, ((⟨a, -, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩), rfl⟩
    · right
      refine ⟨fun j => Sum.elim a (fun _ => (0 : ℤ)) (eb j), fun j hj => ?_, ?_⟩
      · rw [hε j] at hj
        rcases h : eb j with t | t
        · rw [h] at hj; simp [logCoordFlags] at hj
        · simp [h]
      · have := Equiv.prod_comp eb (fun s => i (logCoords e y W s) ^ Sum.elim a (fun _ => (0 : ℤ)) s)
        rw [this, Fintype.prod_sum_type]
        simp [logCoords, LogCharts.laurentMonomial, map_prod, map_zpow₀]
    · left; exact ⟨eb.symm (Sum.inr (Sum.inl j)), by rw [hε]; simp [logCoordFlags], by simp [logCoords]⟩
    · left; exact ⟨eb.symm (Sum.inr (Sum.inr j)), by rw [hε]; simp [logCoordFlags], by simp [logCoords]⟩
  · intro j hj
    rw [hε j] at hj
    rcases h : eb j with t | t
    · simp [logCoords]
    · rw [h] at hj; simp [logCoordFlags] at hj
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ExistsBallFamily
