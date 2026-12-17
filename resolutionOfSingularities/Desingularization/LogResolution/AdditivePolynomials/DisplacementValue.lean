import Desingularization.LogResolution.AdditivePolynomials.IsometryTransport
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.DeckTransformations

universe u
namespace Desingularization.LogResolution.AnalyticFrames.FiberAtZero

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n j : ℕ}
  {t : Fin n → K} {hj : j ≤ n} (Y : DescentLevel p η t j hj .top)

open Classical in
noncomputable def displacementValue (δ₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀) : Fin j → P := fun m =>
  if h : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (baseToAll hj (δ₀ m - X m)) then Y.ξ ⟨_, (Y.O_eq _).2 h⟩ else 0

lemma isDeckDisplacementValue_displacementValue {δ₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀} (hδ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ₀) : IsDeckDisplacementValue Y δ₀ (displacementValue Y δ₀) := by
  intro m f hf
  have hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (baseToAll hj (δ₀ m - X m)) := hasBoundedCoeffs_baseToAll hj (hasBoundedCoeffs_sub_X_of_isPolydiscAutomorphism hδ m)
  simp only [displacementValue, dif_pos hb]
  congr 1; exact Subtype.ext hf.symm

lemma eq_of_displacementValue_eq {δ₀ δ₀' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀} (hδ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ₀) (hδ' : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ₀')
    (h : displacementValue Y δ₀ = displacementValue Y δ₀') : δ₀ = δ₀' := by
  funext m
  have hb := hasBoundedCoeffs_baseToAll hj (hasBoundedCoeffs_sub_X_of_isPolydiscAutomorphism hδ m)
  have hb' := hasBoundedCoeffs_baseToAll hj (hasBoundedCoeffs_sub_X_of_isPolydiscAutomorphism hδ' m)
  have h1 := congrFun h m
  simp only [displacementValue, dif_pos hb, dif_pos hb'] at h1
  have h2 : ‖Y.ξ (⟨_, (Y.O_eq _).2 hb⟩ - ⟨_, (Y.O_eq _).2 hb'⟩)‖ = 0 := by
    rw [map_sub, h1, sub_self, norm_zero]
  rw [Y.ξ_iso] at h2
  have h3 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.eq_zero_of_supNorm_eq_zero (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub hb hb') h2
  have h4 : baseToAll hj (δ₀ m - X m) = baseToAll hj (δ₀' m - X m) := sub_eq_zero.1 h3
  have h5 := congrArg (fun F => fiberCoeff hj F 0) h4
  simp only [fiberCoeff_baseToAll_zero] at h5
  exact sub_left_injective h5

variable [CompleteSpace P] [CharP P p]

theorem exists_isDeckTransformation_isDeckDisplacementValue (hUU : FiberSystems.RingHomUniqueAndDisplaced.{u} p) (hUE : FiberSystems.IsometryExtends.{u}) (hBE : FiberSystems.ExistsBigIsometricExtension.{u} k) (hT : TaylorExpansionProperties Y)
    (hFiberPreserving : IsometriesPermuteFibers Y.S hj) (hjac : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian (baseMap Y.S hj))) (hbb : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (baseMap Y.S hj m))
    (hDE : ∀ δ₀, IsDeckTransformation Y.S₀ hj δ₀ → ∃ d, IsIsometricExtensionOfDeck Y δ₀ d)
    (hTC : ∀ (E : BigIsometricExtension k P) (S₀' S' : TangentModelData p (E.i.comp η) t j), S'.M = S₀'.M →
      ∃ (τ : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n E.Q) (τu : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E.Q), Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ ∧ Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τu ∧
        (∀ m, constantCoeff (τ m) = 0) ∧ (∀ m, τ (Fin.castLE hj m) = baseToAll hj (τu m)) ∧
        ∀ (h : S₀'.M) (h' : S'.M), (h' : K) = h → S'.Φ h' = subst τ (S₀'.Φ h))
    (hS₀ : DeckTransformProperties Y.S₀ hj) (hS : DeckTransformProperties Y.S hj) (a : Fin j → P) (ha : SameBlock Y.S hj 0 a) :
    ∃ δ₀, IsDeckTransformation Y.S₀ hj δ₀ ∧ IsDeckDisplacementValue Y δ₀ a := by
  classical
  have hR : ∀ δ₀, IsDeckTransformation Y.S₀ hj δ₀ → ∃ δ, IsDeckTransformation Y.S hj δ ∧ displacementValue Y δ₀ = (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum 0 (δ m)) ∧
      displacement δ ≤ displacement δ₀ := by
    intro δ₀ hδ₀
    obtain ⟨d, hd⟩ := hDE δ₀ hδ₀
    have hdisp := hS₀.disp δ₀ hδ₀
    have hval := isDeckDisplacementValue_displacementValue Y hδ₀.1
    have hsb := sameBlock_zero_of_displacement_lt_one Y hUU hUE hT hFiberPreserving hδ₀ hdisp hd hval
    obtain ⟨δ, ⟨hδ, hδv⟩, _⟩ := hS.ex 0 _ hsb
    obtain ⟨δ', hδ'A, hδ'b, hδ'c, hδ'd⟩ := exists_isPolydiscAutomorphism_comp_baseMap_eq Y hUU hT hδ₀ hdisp hd hval
    have he : δ = δ' := eq_of_comp_eq_self_of_constantCoeff_eq Y.T.big hbb hjac hδ.1 hδ'A hδ.2.1 hδ'b (fun m => by
      rw [hδ'c, ← evalTsum_zero]; exact (congrFun hδv m).symm)
    exact ⟨δ, hδ, hδv, he ▸ hδ'd⟩
  let R : (Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀) → (Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := fun δ₀ =>
    if h : IsDeckTransformation Y.S₀ hj δ₀ then Classical.choose (hR δ₀ h) else 0
  have hRs : ∀ δ₀ (h : IsDeckTransformation Y.S₀ hj δ₀), IsDeckTransformation Y.S hj (R δ₀) ∧
      displacementValue Y δ₀ = (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum 0 (R δ₀ m)) ∧ displacement (R δ₀) ≤ displacement δ₀ := fun δ₀ h => by
    simp only [R, dif_pos h]; exact Classical.choose_spec (hR δ₀ h)
  obtain ⟨E, i₀', hiso, hpt⟩ := exists_isometric_embedding_baseField hBE hUE Y
  haveI : CompleteSpace E.Q := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete E.big.sph
  let E₀ : BigIsometricExtension k Y.P₀ := { Q := E.Q, big := E.big, i := i₀', iso := hiso }
  obtain ⟨S', hS'M, hS'Φ⟩ := exists_baseChange_of_isometry Y.S E.i E.iso (E.i.comp η) (fun g => rfl)
  obtain ⟨S₀'', h''M, h''Φ⟩ := exists_baseChange_of_isometry Y.S₀ i₀' hiso (E₀.i.comp Y.ι₀) (fun g => rfl)
  obtain ⟨S₀', h'M, h'Φ⟩ := exists_baseChange_of_isometry Y.S₀ i₀' hiso (E.i.comp η) (fun g => (hpt g).symm)
  have hBC : Desingularization.LogResolution.DeckTransformations.IsBaseChange Y.S E S' := ⟨hS'M, hS'Φ⟩
  have hBC₀ : Desingularization.LogResolution.DeckTransformations.IsBaseChange Y.S₀ E₀ S₀'' := ⟨h''M, h''Φ⟩
  have hM : S'.M = S₀'.M := by rw [hS'M, h'M, Y.M_eq]
  obtain ⟨τ, τu, hτ, hτu, hτ0, hτc, hτΦ⟩ := hTC E S₀' S' hM
  obtain ⟨F, hF⟩ := exists_injective_isDeckTransformation_displacement_le E.big hj S₀' S' hM τ τu hτ hτu hτ0 hτc hτΦ
  have hcg : ∀ δ, IsDeckTransformation S₀' hj δ → IsDeckTransformation S₀'' hj δ := isDeckTransformation_congr hj S₀' S₀'' (h'M.trans h''M.symm)
    (fun h₁ h₂ e => by
      rw [h'Φ ⟨h₁, by rw [← h'M]; exact h₁.2⟩ h₁ rfl, h''Φ ⟨h₂, by rw [← h''M]; exact h₂.2⟩ h₂ rfl]
      congr 2; exact Subtype.ext e)
  have hchain : ∀ δ, IsDeckTransformation Y.S hj δ → ∃ δ₀, IsDeckTransformation Y.S₀ hj δ₀ ∧
      (fun m => map (i₀' : Y.P₀ →+* E.Q) (δ₀ m)) = F (fun m => map (E.i : P →+* E.Q) (δ m)) := by
    intro δ hδ
    have hδ' : IsDeckTransformation S' hj (fun m => map (E.i : P →+* E.Q) (δ m)) :=
      ((hS.bc E S' hBC).1 _).2 ⟨δ, hδ, rfl⟩
    obtain ⟨δ₀, hδ₀, he⟩ := ((hS₀.bc E₀ S₀'' hBC₀).1 _).1 (hcg _ (hF _ hδ').1)
    exact ⟨δ₀, hδ₀, he.symm⟩
  let Ψ : (Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) → (Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀) := fun δ =>
    if h : IsDeckTransformation Y.S hj δ then Classical.choose (hchain δ h) else 0
  have hΨs : ∀ δ (h : IsDeckTransformation Y.S hj δ), IsDeckTransformation Y.S₀ hj (Ψ δ) ∧
      (fun m => map (i₀' : Y.P₀ →+* E.Q) (Ψ δ m)) = F (fun m => map (E.i : P →+* E.Q) (δ m)) :=
    fun δ h => by
      simp only [Ψ, dif_pos h]; exact Classical.choose_spec (hchain δ h)
  have hcount : ∀ ρ : ℝ, ρ < 1 → R '' {δ₀ | IsDeckTransformation Y.S₀ hj δ₀ ∧ displacement δ₀ ≤ ρ} =
      {δ | IsDeckTransformation Y.S hj δ ∧ displacement δ ≤ ρ} := by
    intro ρ hρ
    have hfin₀ := hS₀.fin ρ hρ
    have hfin := hS.fin ρ hρ
    have hA : {δ | IsDeckTransformation Y.S hj δ ∧ displacement δ ≤ ρ}.ncard ≤
        {δ₀ | IsDeckTransformation Y.S₀ hj δ₀ ∧ displacement δ₀ ≤ ρ}.ncard := by
      refine Set.ncard_le_ncard_of_injOn Ψ (fun δ hδ => ⟨(hΨs δ hδ.1).1, ?_⟩)
        (fun δ₁ h₁ δ₂ h₂ e => ?_) hfin₀
      · have hδ' : IsDeckTransformation S' hj (fun m => map (E.i : P →+* E.Q) (δ m)) :=
          ((hS.bc E S' hBC).1 _).2 ⟨δ, hδ.1, rfl⟩
        calc displacement (Ψ δ) = displacement (fun m => map (i₀' : Y.P₀ →+* E.Q) (Ψ δ m)) :=
              (displacement_map_of_isometry _ hiso _).symm
          _ = displacement (F (fun m => map (E.i : P →+* E.Q) (δ m))) := by rw [(hΨs δ hδ.1).2]
          _ ≤ displacement (fun m => map (E.i : P →+* E.Q) (δ m)) := (hF _ hδ').2.1
          _ = displacement δ := displacement_map_of_isometry _ E.iso _
          _ ≤ ρ := hδ.2
      · have hd1 : IsDeckTransformation S' hj (fun m => map (E.i : P →+* E.Q) (δ₁ m)) :=
          ((hS.bc E S' hBC).1 _).2 ⟨δ₁, h₁.1, rfl⟩
        have hd2 : IsDeckTransformation S' hj (fun m => map (E.i : P →+* E.Q) (δ₂ m)) :=
          ((hS.bc E S' hBC).1 _).2 ⟨δ₂, h₂.1, rfl⟩
        have e2 : F (fun m => map (E.i : P →+* E.Q) (δ₁ m)) =
            F (fun m => map (E.i : P →+* E.Q) (δ₂ m)) := by
          rw [← (hΨs δ₁ h₁.1).2, ← (hΨs δ₂ h₂.1).2, e]
        have e3 := (hF _ hd1).2.2 _ hd2 e2
        funext m; exact map_injective _ (congrFun e3 m)
    have hsub : R '' {δ₀ | IsDeckTransformation Y.S₀ hj δ₀ ∧ displacement δ₀ ≤ ρ} ⊆
        {δ | IsDeckTransformation Y.S hj δ ∧ displacement δ ≤ ρ} := by
      rintro _ ⟨δ₀, h₀, rfl⟩
      exact ⟨(hRs δ₀ h₀.1).1, (hRs δ₀ h₀.1).2.2.trans h₀.2⟩
    have hinj : Set.InjOn R {δ₀ | IsDeckTransformation Y.S₀ hj δ₀ ∧ displacement δ₀ ≤ ρ} := fun δ₁ h₁ δ₂ h₂ e =>
      eq_of_displacementValue_eq Y h₁.1.1 h₂.1.1 (by rw [(hRs δ₁ h₁.1).2.1, (hRs δ₂ h₂.1).2.1, e])
    exact Set.eq_of_subset_of_ncard_le hsub (by rw [Set.InjOn.ncard_image hinj]; exact hA) hfin
  obtain ⟨δa, ⟨hδa, hva⟩, _⟩ := hS.ex 0 a ha
  have hmem : δa ∈ {δ | IsDeckTransformation Y.S hj δ ∧ displacement δ ≤ displacement δa} := ⟨hδa, le_rfl⟩
  rw [← hcount _ (hS.disp δa hδa)] at hmem
  obtain ⟨δ₀, h₀, hRδ⟩ := hmem
  refine ⟨δ₀, h₀.1, ?_⟩
  have : a = displacementValue Y δ₀ := by rw [hva, (hRs δ₀ h₀.1).2.1, hRδ]
  rw [this]; exact isDeckDisplacementValue_displacementValue Y h₀.1.1
end
end Desingularization.LogResolution.AnalyticFrames.FiberAtZero
