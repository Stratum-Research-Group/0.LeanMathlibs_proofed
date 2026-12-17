import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.BoundedMoveOfExpansion
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.ExistsWallBlowupCodimLE
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

section
variable {A B : LocalizedFrame vk} {i : A.K →ₐ[k] B.K} {T : B.K} {N : ℕ}

theorem gaussNorm_expansion_le_idealNorm_wallBlowupIdeal (L : AlgebraicLemmas vk) (Fm : CubeFamilyProperties vk) (C : LogTaylorCalculus vk) (FC : FamilyLemmas vk) (hcube : IsCubeInOneVariable A B i T N)
    {s H a b c : IdealSheaf vk A.K} {V : ModelSpace vk A.K} {M e : ℕ} (hrad : IsRadiusFunction A s V H a b c M e) :
    ∀ z ∈ wallBlowup A B i T s V a b c M, ∀ y ∈ V, Dominates z (y.map (i.restrictScalars vk.integer)) → ∀ p, IsBallPresentation i A.boundaryIdeal y ![T] T p →
      ∀ u ∈ B.F.tube {z}, ∀ R₀ ∈ B.variety, Dominates z R₀ → ∀ f ∈ wallBlowupIdeal A B i T s a b c M R₀,
        Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm u (p.τ f) ≤ B.idealNorm (wallBlowupIdeal A B i T s a b c M) u := by
  intro z hz y hyV hyz p hp u hu R₀ hR₀ hR₀z f hf
  obtain ⟨hs, -, ha, hb, hc⟩ := hrad.st
  obtain ⟨R', hR', hd, huB, huz, hTz, w, hw, hr, hnm, hwall, hnT⟩ := exists_of_mem_tube_of_mem_wallBlowup L Fm C hcube hrad hz hu
  have hJ := isStableIdeal_wallBlowupIdeal Fm C hcube hs ha hb hc M
  have hzPt : CommutativeAlgebra.IsPoint z := isPoint_of_mem_variety L.var (L.normalizedBlowup_properties.var B.F.var hJ.1.1).1 hz.1
  have hCn : IsCenterOnModel A.F s w y := ⟨hrad.op.1 hyV, hasCenter_of_isRestriction hr huz hyz⟩
  have hwV : w ∈ A.F.tube V := ⟨hw.1, hw.2.1, y, hyV, hCn.2⟩
  obtain ⟨hΛ1, hBa, hBb, hBc, -⟩ := hrad.num w hwV (u.v T) (u.nonneg T) hwall
  have hGd : HasLogCoordinatesAtCenter A.F s w := ⟨y, hCn, hrad.good y hyV⟩
  have hPr : IsPrincipalAtCenter A.F s s w := ⟨y, hCn, (L.normalizedBlowup_properties.var A.F.var hs.1.1).2.2.1 y (hrad.op.1 hyV)⟩
  have hsee := C.cn.pr_see A.pp hs.1 hs.1 hw hGd hPr
  have hnum := C.num A.K A.j A.F s s hs.1 hs.1 w hw
  have hBs : supNormOnBall A.F s s (u.v T) w ≤ A.idealNorm s w :=
    ((hnum.2 hGd).2.2.2.2.2.2.2.1 _ _ (u.nonneg T) hΛ1 le_rfl).trans ((hnum.1.1 hsee).2)
  obtain ⟨R₁, hR₁, h01⟩ := exists_dominates_map_of_isCubeInOneVariable hcube R₀ hR₀
  have hR₀l : CommutativeAlgebra.IsLocalSubalgebra R₀ := isLocalSubalgebra_of_isSeparatedVariety L.base L.var B.F.var hR₀
  have hkeep := hasCoeffsIn_expansion_of_mem_of_dominates L FC Fm hcube (hrad.op.1 hyV)
    (isPoint_of_mem_variety L.var (L.normalizedBlowup_properties.var A.F.var hs.1.1).1 (hrad.op.1 hyV)) hp hzPt hyz hR₀ hR₀z
  have hwA : ∃ R ∈ A.variety, w.HasCenter R := hw.2.2
  have hnn : ∀ t : IdealSheaf vk A.K, A.IsStableIdeal t → 0 ≤ A.idealNorm t w := fun t ht =>
    (L.valuation_point.norm_ops A.F.var ht.1.1 ht.1.1 hwA).2.2.2.2.1
  have hP : ∀ t : IdealSheaf vk A.K, A.IsStableIdeal t → supNormOnBall A.F s t (u.v T) w ≤ A.idealNorm t w →
      ∀ x ∈ pullbackIdeal i A.variety t R₀, IsBoundedMove z u p.τ (A.idealNorm t w) x := by
    intro t ht hbd x hx
    rw [pullbackIdeal_eq_span_image L.var A.F.var hR₁ hR₀l h01] at hx
    refine isBoundedMove_of_mem_span p.τ FC huz hkeep (hnn t ht) ?_ x hx
    rintro _ ⟨x, hx, rfl⟩
    exact isBoundedMove_map_of_supNormOnBall_le L Fm C FC hcube hs hrad.op.1 hyV hp hzPt hyz hTz huz hr hw hΛ1 hR₀ hR₀z hR₁ h01 ht hbd x hx
  have hbc : ∀ x ∈ pullbackIdeal i A.variety (idealMul b c) R₀, IsBoundedMove z u p.τ (A.idealNorm b w * A.idealNorm c w) x := by
    rw [pullbackIdeal_idealMul L.var A.F.var hR₁ hR₀l h01]
    exact isBoundedMove_of_mem_idealMul p.τ FC huz hkeep (hnn b hb) (hnn c hc) (hP b hb hBb) (hP c hc hBc)
  have habc : ∀ x ∈ pullbackIdeal i A.variety (idealMul a (idealMul b c)) R₀,
      IsBoundedMove z u p.τ (A.idealNorm a w * (A.idealNorm b w * A.idealNorm c w)) x := by
    rw [pullbackIdeal_idealMul L.var A.F.var hR₁ hR₀l h01]
    exact isBoundedMove_of_mem_idealMul p.τ FC huz hkeep (hnn a ha) (mul_nonneg (hnn b hb) (hnn c hc)) (hP a ha hBa) hbc
  have hTM : ∀ x ∈ principalIdeal (T ^ M) R₀, IsBoundedMove z u p.τ (u.v (T ^ M)) x := by
    intro x hx
    refine isBoundedMove_of_mem_span p.τ FC huz hkeep (u.nonneg _) ?_ x hx
    rintro _ rfl
    refine isBoundedMove_of_expansion_eq_C p.τ huz (Subalgebra.pow_mem _ hTz M) ?_
    rw [map_pow, ← hp.1, p.expansion_radius, hp.1, map_pow]
  have hwallB : ∀ x ∈ levelIdeal i A.variety T M a b R₀,
      IsBoundedMove z u p.τ (max (u.v (T ^ M) * A.idealNorm b w) (A.idealNorm a w)) x :=
    isBoundedMove_of_mem_idealAdd p.τ FC huz hkeep (mul_nonneg (u.nonneg _) (hnn b hb))
      (isBoundedMove_of_mem_idealMul p.τ FC huz hkeep (u.nonneg _) (hnn b hb) hTM (hP b hb hBb)) (hP a ha hBa)
  have hall := isBoundedMove_of_mem_idealMul p.τ FC huz hkeep (hnn s hs)
    (mul_nonneg (mul_nonneg (hnn a ha) (mul_nonneg (hnn b hb) (hnn c hc)))
      (le_max_of_le_right (hnn a ha))) (hP s hs hBs)
    (isBoundedMove_of_mem_idealMul p.τ FC huz hkeep (mul_nonneg (hnn a ha) (mul_nonneg (hnn b hb) (hnn c hc)))
      (le_max_of_le_right (hnn a ha)) habc hwallB) f hf
  refine hall.2.trans (le_of_eq ?_)
  have hcen : ∃ R ∈ B.variety, u.HasCenter R := ⟨R', hR', hasCenter_of_dominates huz hd⟩
  have hops := (C.see.st B).2.2
  have hA := (C.see.st A).2.2
  have nmul : ∀ {I J}, B.IsStableIdeal I → B.IsStableIdeal J →
      idealNorm B.F.X (idealMul I J) u = idealNorm B.F.X I u * idealNorm B.F.X J u :=
    fun hI hJ => (L.valuation_point.norm_ops B.F.var hI.1.1 hJ.1.1 hcen).1
  have nadd : ∀ {I J}, B.IsStableIdeal I → B.IsStableIdeal J →
      idealNorm B.F.X (idealAdd I J) u = max (idealNorm B.F.X I u) (idealNorm B.F.X J u) :=
    fun hI hJ => (L.valuation_point.norm_ops B.F.var hI.1.1 hJ.1.1 hcen).2.1
  have amul : ∀ {I J}, A.IsStableIdeal I → A.IsStableIdeal J →
      idealNorm A.F.X (idealMul I J) w = idealNorm A.F.X I w * idealNorm A.F.X J w :=
    fun hI hJ => (L.valuation_point.norm_ops A.F.var hI.1.1 hJ.1.1 hwA).1
  have hbcS := (hA _ _ hb hc).1
  have habcS := (hA _ _ ha hbcS).1
  have hTb := (hops _ _ (isStableIdeal_principalIdeal_pow Fm C hcube M) (isStableIdeal_pullbackIdeal_of_isCubeInOneVariable Fm hcube hb)).1
  have hwS := isStableIdeal_levelIdeal Fm C hcube ha hb M
  simp only [LocalizedFrame.idealNorm] at hnm hnT ⊢
  unfold wallBlowupIdeal
  rw [nmul (isStableIdeal_pullbackIdeal_of_isCubeInOneVariable Fm hcube hs) (hops _ _ (isStableIdeal_pullbackIdeal_of_isCubeInOneVariable Fm hcube habcS) hwS).1,
    nmul (isStableIdeal_pullbackIdeal_of_isCubeInOneVariable Fm hcube habcS) hwS]
  unfold levelIdeal
  rw [nadd hTb (isStableIdeal_pullbackIdeal_of_isCubeInOneVariable Fm hcube ha), nmul (isStableIdeal_principalIdeal_pow Fm C hcube M) (isStableIdeal_pullbackIdeal_of_isCubeInOneVariable Fm hcube hb), hnT,
    hnm s hs.1.1, hnm _ habcS.1.1, hnm a ha.1.1, hnm b hb.1.1, amul ha hbcS, amul hb hc,
    toFun_pow u (huz.1 hTz)]

end

end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.ExistsWallBlowupCodimLE
