import Desingularization.LogResolution.OrthonormalFrames.TaylorCoeffField
import Desingularization.LogResolution.FFiniteResolution.GroundChange.GenericAnchor
import Desingularization.LogResolution.FFiniteResolution.GroundChange.SmallFrameCoordinates
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Finset

universe u
namespace Desingularization.LogResolution.DeckTransformations.FrameMatrixStability
open Desingularization.LogResolution.DeckTransformations.BinomialShiftMatrix

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n j : ℕ} {t : Fin n → K} {hj : j ≤ n} {κ : QuotientKind}
  (Y : DescentLevel p η t j hj κ) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P)

lemma exists_index_exactBasis_eq (i : Fin Y.T.an.e0) : ∃ m : Fin j, ((Y.T.an.s0 i : Y.T.an.kst) : K) = t (Fin.castLE hj m) := by
  obtain ⟨i', hi'⟩ := Y.T.s0_mem i
  exact ⟨Fin.cast Y.l_eq i', by rw [hi', Y.tb_eq]⟩

noncomputable def exactBasisIndex (i : Fin Y.T.an.e0) : Fin j := (exists_index_exactBasis_eq Y i).choose

lemma exactBasisIndex_spec (i : Fin Y.T.an.e0) : ((Y.T.an.s0 i : Y.T.an.kst) : K) = t (Fin.castLE hj (exactBasisIndex Y i)) :=
  (exists_index_exactBasis_eq Y i).choose_spec

noncomputable def anchorAtGenericPoint (h6 : ∀ m (x : Y.T.K'), (x : P) = η (t (Fin.castLE hj m)) → Y.tay' x = Y.β' m)
    (β : Fin j → G.O) (hβ : ∀ m, (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = Y.β' m) : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.GenericAnchor (p := p) G β where
  kst := Y.T.an.kst
  e0 := Y.T.an.e0
  e'' := Y.T.an.e''
  s0 := Y.T.an.s0
  ss := Y.T.an.ss
  pb := Y.T.an.pbst
  al := (compTaylorHom Y G).comp Y.T.an.al
  al_le c := by rw [RingHom.comp_apply, norm_compTaylorHom]; exact Y.T.an.al_le c
  io := exactBasisIndex Y
  al_s0 i := by
    rw [RingHom.comp_apply]
    refine compTaylorHom_eq_embedding_of_eq_map_generator Y G h6 β hβ (exactBasisIndex Y i) _ ?_
    rw [Y.T.an.al_s0 i, exactBasisIndex_spec Y i]
    rfl
  ρ := Y.T.an.ρ
  ρ_lt := Y.T.an.ρ_lt

variable (h6 : ∀ m (x : Y.T.K'), (x : P) = η (t (Fin.castLE hj m)) → Y.tay' x = Y.β' m)
  (β : Fin j → G.O) (hβ : ∀ m, (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = Y.β' m)

theorem isLinkedOnGround_of_isAnchorLinked (F : OrthonormalFlagFrame Y.T.toUltrametricSetting) (Δ : FrobeniusFiniteFrameDatum F) {H : Type u} [NormedField H] (T₁ T₂ : G.E →+* H)
    (hL : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.IsAnchorLinked (anchorAtGenericPoint Y G h6 β hβ) T₁ T₂) :
    Δ.Fr.IsLinkedOnGround (T₁.comp (compTaylorHom Y G)) (T₂.comp (compTaylorHom Y G)) := by
  obtain ⟨h1, r, hr, h2⟩ := hL
  refine ⟨fun i => ?_, r, hr, fun c => ?_⟩
  · have hs : Δ.Fr.s0 i = Y.T.an.s0 (Fin.cast Δ.e0_eq i) := by
      simpa using Δ.s0_eq (Fin.cast Δ.e0_eq i)
    simp only [RingHom.comp_apply]
    rw [hs, Δ.al_eq]
    exact h1 (Fin.cast Δ.e0_eq i)
  · simp only [RingHom.comp_apply]
    rw [Δ.al_eq, norm_sub_rev]
    exact h2 c

theorem distBoundImprovesOfLinked_of_imageFlagMatrixStable (F : OrthonormalFlagFrame Y.T.toUltrametricSetting) (Δ : FrobeniusFiniteFrameDatum F)
    (hwin : ImageFlagMatrixStable Y G β F Δ (Fin.elim0 : Fin 0 → Y.T.K')) :
    Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.DistBoundImprovesOfLinked G β (anchorAtGenericPoint Y G h6 β hβ) (flagMatrixImage Y G F) (imageAppend Y G (dependentCoeffList Y Δ) (Fin.elim0 : Fin 0 → Y.T.K')) := by
  obtain ⟨a, C₀, t₀, hC, ht, hw⟩ := hwin
  exact ⟨a, C₀, t₀, hC, ht, fun H _ _ _ T₁ T₂ μ hag hL hb hμ hrep c hc hdl =>
    hw H T₁ T₂ μ hag (isLinkedOnGround_of_isAnchorLinked Y G h6 β hβ F Δ T₁ T₂ hL) hb hμ hrep c hc hdl⟩

lemma dependentCoeff_eq_of_imageAppend_eq (F : OrthonormalFlagFrame Y.T.toUltrametricSetting) (Δ : FrobeniusFiniteFrameDatum F) {H : Type u} [NormedField H] (T₁ T₂ : G.E →+* H)
    (hb : ∀ s, T₁ (imageAppend Y G (dependentCoeffList Y Δ) (Fin.elim0 : Fin 0 → Y.T.K') s) =
      T₂ (imageAppend Y G (dependentCoeffList Y Δ) (Fin.elim0 : Fin 0 → Y.T.K') s)) :
    ∀ r l, (T₁.comp (compTaylorHom Y G)) (Δ.Fr.a r l) = (T₂.comp (compTaylorHom Y G)) (Δ.Fr.a r l) := fun r l => by
  have h := hb (Fin.castAdd 0 (finProdFinEquiv (r, l)))
  simp only [imageAppend, Fin.append_left, dependentCoeffList, Equiv.symm_apply_apply] at h
  simpa only [RingHom.comp_apply] using h

theorem movingBasisDisplacementLe_of_rowIdentity (hEx : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.AnchorDistLEOfRowIdentity.{u} p) (F : OrthonormalFlagFrame Y.T.toUltrametricSetting) (Δ : FrobeniusFiniteFrameDatum F)
    (ze : Fin Δ.Fr.e'' → Fin Δ.Fr.m → Y.T.K') (hze : ∀ b l, ‖ze b l‖ ≤ Δ.Fr.ρ)
    (hrow : ∀ b, Sum.elim (fun l => (Pi.single l 1 : Fin Δ.Fr.m → Y.T.K')) (fun r => Δ.Fr.a r) (Δ.Fr.ssIdx b) -
        Δ.Fr.al (Δ.Fr.ss b) • (Pi.single ⟨0, Δ.Fr.m_pos⟩ 1 : Fin Δ.Fr.m → Y.T.K') = Matrix.vecMul (ze b) Δ.Fr.M) :
    Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.MovingBasisDisplacementLe G β (anchorAtGenericPoint Y G h6 β hβ) (flagMatrixImage Y G F) (imageAppend Y G (dependentCoeffList Y Δ) (Fin.elim0 : Fin 0 → Y.T.K')) := by
  intro H _ _ _ T₁ T₂ c hag hb hdl (b' : Fin Y.T.an.e'')
  have hN : ∀ a l, ‖(Δ.Fr.M.map (T₁.comp (compTaylorHom Y G)) * (Δ.Fr.M.map (T₂.comp (compTaylorHom Y G)))⁻¹) a l‖ ≤ c :=
    fun a l => by
      rw [frameMatrix_map_eq_flagMatrixImage_map, frameMatrix_map_eq_flagMatrixImage_map, submatrix_mul_inv_submatrix]
      simp only [Matrix.submatrix_apply]
      exact (hdl.2 _ _).2
  have h := hEx Y.T.K' Y.T.an.kst (Desingularization.LogResolution.FFiniteRings.GroundFieldChange.GroundFrameCorrespondence.groundFrameToFrameData Δ.Fr) H (T₁.comp (compTaylorHom Y G)) (T₂.comp (compTaylorHom Y G)) c ze
    (fun x => ((hag.1 _).1).trans (norm_compTaylorHom Y G x)) (fun x => ((hag.1 _).2).trans (norm_compTaylorHom Y G x))
    (dependentCoeff_eq_of_imageAppend_eq Y G F Δ T₁ T₂ hb) hdl.1 hN hze hrow (Fin.cast Δ.e''_eq.symm b')
  have h' : ‖(T₂.comp (compTaylorHom Y G)) (Δ.Fr.al (Δ.Fr.ss (Fin.cast Δ.e''_eq.symm b'))) -
      (T₁.comp (compTaylorHom Y G)) (Δ.Fr.al (Δ.Fr.ss (Fin.cast Δ.e''_eq.symm b')))‖ ≤ Δ.Fr.ρ * c := h
  rw [Δ.ss_eq, Δ.al_eq, Δ.rho_eq, norm_sub_rev] at h'
  exact h'

theorem isFramed_flagMatrixImage (h4 : ∀ x : Y.T.K', (x : P) ∈ Y.T.P₀ → Y.tay' x = MvPowerSeries.C (x : P))
    (F : OrthonormalFlagFrame Y.T.toUltrametricSetting) : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.IsFramed G (flagMatrixImage Y G F) := by
  refine ⟨fun a l hal => ?_, fun a => ?_⟩
  · simp only [flagMatrixImage, Matrix.of_apply]
    have : (⟨F.A a l, F.A_mem a l⟩ : Y.T.K') = 0 := Subtype.ext (F.tri a l hal)
    rw [this, map_zero]
  · refine ⟨F.A a a, (F.diag a).2, ?_⟩
    simp only [flagMatrixImage, Matrix.of_apply]
    exact compTaylorHom_of_mem_perfectSubfield Y G h4 _ (F.diag a).1

end
end Desingularization.LogResolution.DeckTransformations.FrameMatrixStability
