import Desingularization.LogResolution.OrthonormalFrames.VerticalExpansion
open MvPowerSeries
universe u
namespace Desingularization.LogResolution.DeckTransformations.VerticalExpansion
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

section
variable {p n j : ℕ} {P : Type u} [NormedField P] (hj : j ≤ n) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P) (Gn : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p n P)
  {N H H2 Q : Type u} [NormedField N] [NormedField H] [NormedField H2] [NormedField Q]
  (f' : G.E →+* H) (hf' : ∀ x, ‖f' x‖ = ‖x‖)
  (O2 : Subring (MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) H)) (hO2 : ∀ f, f ∈ O2 ↔ Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (ζ : O2 →+* H2)
  (χ : H2 →+* Q)

noncomputable def constBounded : H →+* O2 :=
  (C : H →+* MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) H).codRestrict O2 (fun c => (hO2 _).2 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C c))

noncomputable def constCompletion : H →+* H2 := ζ.comp (constBounded O2 hO2)

noncomputable def seriesEmbeddingCompletion : Gn.O →+* H2 := ζ.comp (verticalExpansionHom hj G Gn f' hf' O2 hO2)

lemma coe_constBounded (c : H) : ((constBounded O2 hO2 c : O2) : MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) H) = C c := rfl

lemma seriesEmbeddingCompletion_of_eq_baseToAll (F : Gn.O) (g : G.O) (h : (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) = baseToAll hj (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) :
    seriesEmbeddingCompletion hj G Gn f' hf' O2 hO2 ζ F = constCompletion O2 hO2 ζ (f' (G.ψ g)) := by
  simp only [seriesEmbeddingCompletion, constCompletion, RingHom.comp_apply]
  congr 1
  apply Subtype.ext
  exact verticalExpansion_eq_C_of_eq_baseToAll hj G Gn f' F g h

lemma norm_seriesEmbeddingCompletion (hζ : ∀ f : O2, ‖ζ f‖ = Desingularization.NonarchimedeanAnalysis.supNorm (f : MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) H)) (F : Gn.O) :
    ‖seriesEmbeddingCompletion hj G Gn f' hf' O2 hO2 ζ F‖ = Desingularization.NonarchimedeanAnalysis.supNorm (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) := by
  simp only [seriesEmbeddingCompletion, RingHom.comp_apply]
  rw [hζ, coe_verticalExpansionHom, supNorm_verticalExpansion hj G Gn f' hf']

lemma norm_constCompletion (hζ : ∀ f : O2, ‖ζ f‖ = Desingularization.NonarchimedeanAnalysis.supNorm (f : MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) H)) (c : H) :
    ‖constCompletion O2 hO2 ζ c‖ = ‖c‖ := by
  simp only [constCompletion, RingHom.comp_apply]
  rw [hζ, coe_constBounded, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_C]

variable (f : G.E →+* N) (σ' : N →+* H) (σ : G.E →+* G.E) (hcomm : f'.comp σ = σ'.comp f)
  (wO : Fin j → G.O) (hσ : FiberSystems.IsTowerFieldMap G wO σ)
  (hsub : ∀ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g → Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (subst (fun m => (wO m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))

include hσ hcomm hsub in
lemma seriesEmbeddingCompletion_of_eq_baseToAll_subst (F : Gn.O) (g : G.O)
    (h : (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) = baseToAll hj (subst (fun m => (wO m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) :
    seriesEmbeddingCompletion hj G Gn f' hf' O2 hO2 ζ F = constCompletion O2 hO2 ζ (σ' (f (G.ψ g))) := by
  rw [seriesEmbeddingCompletion_of_eq_baseToAll hj G Gn f' hf' O2 hO2 ζ F (substBounded G wO hsub g) h, ← apply_embedding_eq_embedding_substBounded G wO σ hσ hsub g,
    ← RingHom.comp_apply f' σ, hcomm, RingHom.comp_apply]

include hσ hcomm hsub in
lemma mem_fieldRange_of_eq_baseToAll_subst (F : Gn.O) (g : G.O)
    (h : (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) = baseToAll hj (subst (fun m => (wO m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) :
    χ (seriesEmbeddingCompletion hj G Gn f' hf' O2 hO2 ζ F) ∈ (χ.comp ((constCompletion O2 hO2 ζ).comp σ')).fieldRange := by
  rw [seriesEmbeddingCompletion_of_eq_baseToAll_subst hj G Gn f' hf' O2 hO2 ζ f σ' σ hcomm wO hσ hsub F g h]
  exact ⟨f (G.ψ g), rfl⟩

include hσ hcomm hsub in
lemma exists_baseToAll_norm_sub_div_lt [IsUltrametricDist N] (hχ : ∀ x, ‖χ x‖ = ‖x‖)
    (hζ : ∀ f : O2, ‖ζ f‖ = Desingularization.NonarchimedeanAnalysis.supNorm (f : MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) H)) (hσ'i : ∀ x, ‖σ' x‖ = ‖x‖)
    (hfi : ∀ x, ‖f x‖ = ‖x‖) (himm : ∀ x : N, x ≠ 0 → ∃ c, ‖x - f c‖ < ‖x‖)
    (x : Q) (hx : x ∈ (χ.comp ((constCompletion O2 hO2 ζ).comp σ')).fieldRange) (hx0 : x ≠ 0) :
    ∃ (a b : Gn.O) (g g' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P), Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g ∧ Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g' ∧
      (a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) = baseToAll hj (subst (fun m => (wO m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ∧
      (b : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) = baseToAll hj (subst (fun m => (wO m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) g' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ∧
      ‖x - χ (seriesEmbeddingCompletion hj G Gn f' hf' O2 hO2 ζ a) / χ (seriesEmbeddingCompletion hj G Gn f' hf' O2 hO2 ζ b)‖ < ‖x‖ := by
  obtain ⟨y, rfl⟩ := hx
  set Φ := χ.comp ((constCompletion O2 hO2 ζ).comp σ') with hΦdef
  have hΦ : ∀ y, ‖Φ y‖ = ‖y‖ := fun y => by
    simp only [Φ, RingHom.comp_apply]; rw [hχ, norm_constCompletion O2 hO2 ζ hζ, hσ'i]
  have hy0 : y ≠ 0 := by rintro rfl; exact hx0 (map_zero _)
  obtain ⟨c, hc⟩ := himm y hy0
  have hδ : 0 < ‖y‖ - ‖y - f c‖ := by linarith
  obtain ⟨a, b, hb, hab⟩ := exists_norm_sub_embedding_div_lt G c _ hδ
  have ha' := (G.O_eq _).1 a.2
  have hb' := (G.O_eq _).1 b.2
  let A : Gn.O := ⟨baseToAll hj (subst (fun m => (wO m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P),
    (Gn.O_eq _).2 (Desingularization.LogResolution.AnalyticFrames.BlockHomogeneity.hasBoundedCoeffs_baseToAll hj (hsub _ ha'))⟩
  let B : Gn.O := ⟨baseToAll hj (subst (fun m => (wO m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (b : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P),
    (Gn.O_eq _).2 (Desingularization.LogResolution.AnalyticFrames.BlockHomogeneity.hasBoundedCoeffs_baseToAll hj (hsub _ hb'))⟩
  refine ⟨A, B, a, b, ha', hb', rfl, rfl, ?_⟩
  rw [seriesEmbeddingCompletion_of_eq_baseToAll_subst hj G Gn f' hf' O2 hO2 ζ f σ' σ hcomm wO hσ hsub A a rfl,
    seriesEmbeddingCompletion_of_eq_baseToAll_subst hj G Gn f' hf' O2 hO2 ζ f σ' σ hcomm wO hσ hsub B b rfl]
  have e1 : χ (constCompletion O2 hO2 ζ (σ' (f (G.ψ a)))) / χ (constCompletion O2 hO2 ζ (σ' (f (G.ψ b)))) =
      Φ (f (G.ψ a / G.ψ b)) := by
    simp only [Φ, RingHom.comp_apply, map_div₀]
  have e2 : Φ y - Φ (f (G.ψ a / G.ψ b)) = Φ (y - f (G.ψ a / G.ψ b)) := (map_sub _ _ _).symm
  rw [e1, e2, hΦ, hΦ]
  have e3 : y - f (G.ψ a / G.ψ b) = (y - f c) + f (c - G.ψ a / G.ψ b) := by rw [map_sub]; abel
  rw [e3]
  refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hc ?_)
  rw [hfi]; linarith [norm_nonneg (y - f c)]

lemma hasSubst_of_constantCoeff_eq_zero (hw0 : ∀ m, constantCoeff (wO m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = 0) :
    HasSubst (fun m => (wO m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) := hasSubst_of_constantCoeff_zero hw0

lemma subst_coordinate (hw0 : ∀ m, constantCoeff (wO m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = 0) (i : Fin j) :
    subst (fun m => (wO m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (G.u i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = (wO i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
  rw [G.u_eq, subst_X (hasSubst_of_constantCoeff_eq_zero G wO hw0)]

lemma baseToAll_X (i : Fin j) : baseToAll hj (X i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = X (Fin.castLE hj i) := by
  unfold baseToAll; rw [subst_X (Desingularization.LogResolution.AnalyticFrames.BlockHomogeneity.hasSubst_X_castLE hj)]

lemma coe_algebraMap_boundedSubalgebra {m : ℕ} (G' : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p m P) (c : P) : ((algebraMap P G'.O c : G'.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) = C c := rfl

lemma baseToAll_C (c : P) : baseToAll hj (C c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = C c := by unfold baseToAll; rw [subst_C]

lemma hasBoundedCoeffs_of_baseToAll {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (h : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (baseToAll hj g)) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g := by
  obtain ⟨C', hC⟩ := h
  exact ⟨C', fun d => by rw [← Desingularization.LogResolution.AnalyticFrames.BlockHomogeneity.coeff_mapDomain_castLE_baseToAll hj g d]; exact hC _⟩

end

end Desingularization.LogResolution.DeckTransformations.VerticalExpansion
