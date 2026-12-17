import Desingularization.LogResolution.OrthonormalFrames.SeriesEmbeddingCompletion
open MvPowerSeries
universe u
namespace Desingularization.LogResolution.DeckTransformations.VerticalExpansion
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

section
variable {p n j : ℕ} {P : Type u} [NormedField P] (hj : j ≤ n) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P) (Gn : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p n P)
  {N H H2 Q : Type u} [NormedField N] [NormedField H] [NormedField H2] [NormedField Q]
  (f' : G.E →+* H) (hf' : ∀ x, ‖f' x‖ = ‖x‖)
  (O2 : Subring (MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) H)) (hO2 : ∀ f, f ∈ O2 ↔ Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (ζ : O2 →+* H2)
  (χ : H2 →+* Q) (f : G.E →+* N) (σ' : N →+* H) (σ : G.E →+* G.E) (hcomm : f'.comp σ = σ'.comp f)
  {d : ℕ} (bas : Fin d → G.O)

lemma fieldRange_eq_sup_closure (hspanH : ∀ x : H, ∃ c : Fin d → N, x = ∑ i, σ' (c i) * f' (G.ψ (bas i))) :
    (χ.comp (constCompletion O2 hO2 ζ)).fieldRange = (χ.comp ((constCompletion O2 hO2 ζ).comp σ')).fieldRange ⊔
      Subfield.closure {x | ∃ (F : Gn.O) (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P), (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) = baseToAll hj g ∧
        x = χ (seriesEmbeddingCompletion hj G Gn f' hf' O2 hO2 ζ F)} := by
  apply le_antisymm
  · rintro x ⟨h, rfl⟩
    obtain ⟨c, hc⟩ := hspanH h
    rw [RingHom.comp_apply, hc, map_sum, map_sum]
    refine Subfield.sum_mem _ fun i _ => ?_
    rw [map_mul, map_mul]
    refine Subfield.mul_mem _ (le_sup_left (b := Subfield.closure _) (⟨c i, rfl⟩ :
      χ (constCompletion O2 hO2 ζ (σ' (c i))) ∈ (χ.comp ((constCompletion O2 hO2 ζ).comp σ')).fieldRange)) (le_sup_right
        (a := (χ.comp ((constCompletion O2 hO2 ζ).comp σ')).fieldRange) (Subfield.subset_closure ?_))
    have hB := (G.O_eq _).1 (bas i).2
    refine ⟨⟨baseToAll hj (bas i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P), (Gn.O_eq _).2 (Desingularization.LogResolution.AnalyticFrames.BlockHomogeneity.hasBoundedCoeffs_baseToAll hj hB)⟩, bas i, rfl, ?_⟩
    rw [seriesEmbeddingCompletion_of_eq_baseToAll hj G Gn f' hf' O2 hO2 ζ _ (bas i) rfl]
  · refine sup_le ?_ ((Subfield.closure_le).2 ?_)
    · rintro x ⟨y, rfl⟩
      exact ⟨σ' y, rfl⟩
    · rintro x ⟨F, g, hF, rfl⟩
      have hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g := hasBoundedCoeffs_of_baseToAll hj (hF ▸ (Gn.O_eq _).1 F.2)
      rw [seriesEmbeddingCompletion_of_eq_baseToAll hj G Gn f' hf' O2 hO2 ζ F ⟨g, (G.O_eq _).2 hg⟩ hF]
      exact ⟨_, rfl⟩

include hcomm hf' in
lemma exists_orthonormal_radicial_basis_fieldRange (hχ : ∀ x, ‖χ x‖ = ‖x‖)
    (hζ : ∀ f : O2, ‖ζ f‖ = Desingularization.NonarchimedeanAnalysis.supNorm (f : MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) H)) (hσ'i : ∀ x, ‖σ' x‖ = ‖x‖) (e : ℕ)
    (hradG : ∀ i, ∃ g : G.O, ‖G.ψ (bas i) ^ p ^ e - σ (G.ψ g)‖ < 1) (hbas1 : ∀ i, ‖G.ψ (bas i)‖ ≤ 1)
    (hspanH : ∀ x : H, ∃ c : Fin d → N, x = ∑ i, σ' (c i) * f' (G.ψ (bas i)))
    (horthH : ∀ (c : Fin d → N) i, ‖c i‖ ≤ ‖∑ i', σ' (c i') * f' (G.ψ (bas i'))‖) :
    ∃ (d e : ℕ) (b : Fin d → Q), (∀ i, b i ∈ (χ.comp (constCompletion O2 hO2 ζ)).fieldRange ∧ ‖b i‖ ≤ 1 ∧
      ∃ c ∈ (χ.comp ((constCompletion O2 hO2 ζ).comp σ')).fieldRange, ‖b i ^ p ^ e - c‖ < 1) ∧
    (∀ x ∈ (χ.comp (constCompletion O2 hO2 ζ)).fieldRange, ∃ c : Fin d → Q,
      (∀ i, c i ∈ (χ.comp ((constCompletion O2 hO2 ζ).comp σ')).fieldRange) ∧ x = ∑ i, c i * b i) ∧
    ∀ c : Fin d → Q, (∀ i, c i ∈ (χ.comp ((constCompletion O2 hO2 ζ).comp σ')).fieldRange) →
      ∀ i, ‖c i‖ ≤ ‖∑ i', c i' * b i'‖ := by
  have hk : ∀ y, ‖χ (constCompletion O2 hO2 ζ y)‖ = ‖y‖ := fun y => by rw [hχ, norm_constCompletion O2 hO2 ζ hζ]
  refine ⟨d, e, fun i => χ (constCompletion O2 hO2 ζ (f' (G.ψ (bas i)))), fun i => ⟨⟨_, rfl⟩, ?_, ?_⟩, ?_, ?_⟩
  · rw [hk, hf']
    exact hbas1 i
  · obtain ⟨g, hg⟩ := hradG i
    refine ⟨χ (constCompletion O2 hO2 ζ (σ' (f (G.ψ g)))), ⟨_, rfl⟩, ?_⟩
    have : σ' (f (G.ψ g)) = f' (σ (G.ψ g)) := by
      rw [← RingHom.comp_apply σ' f, ← hcomm, RingHom.comp_apply]
    rw [this, ← map_pow, ← map_pow, ← map_sub, ← map_pow, ← map_sub, hk, ← map_sub, hf']
    exact hg
  · rintro x ⟨h, rfl⟩
    obtain ⟨c, hc⟩ := hspanH h
    refine ⟨fun i => χ (constCompletion O2 hO2 ζ (σ' (c i))), fun i => ⟨_, rfl⟩, ?_⟩
    rw [RingHom.comp_apply, hc, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_mul]
  · intro c hc i
    choose y hy using hc
    have e1 : ∑ i', c i' * χ (constCompletion O2 hO2 ζ (f' (G.ψ (bas i')))) =
        χ (constCompletion O2 hO2 ζ (∑ i', σ' (y i') * f' (G.ψ (bas i')))) := by
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← hy l, map_mul, map_mul]
      rfl
    rw [e1, hk, ← hy i]
    show ‖χ (constCompletion O2 hO2 ζ (σ' (y i)))‖ ≤ _
    rw [hk, hσ'i]
    exact horthH y i

end

end Desingularization.LogResolution.DeckTransformations.VerticalExpansion
