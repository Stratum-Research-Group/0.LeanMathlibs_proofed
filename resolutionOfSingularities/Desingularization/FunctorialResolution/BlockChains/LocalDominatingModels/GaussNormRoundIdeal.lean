import Desingularization.SemistableReduction.LocalDominatingModels.GaussNormRoundIdeal
import Desingularization.FunctorialResolution.BlockChains.LocalDominatingModels.GaussNormBoundsIdealOperations
open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.SemistableReduction.Cubes.ExistsRoundDecreasingCodim
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

section
variable {A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {i : A.K →ₐ[k] B.K} {T : B.K} {N : ℕ}

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.gaussNorm_expand_le_idealNorm_roundIdeal (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (Fm : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (C : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (FC : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.FamilyResults k) (hcube : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsOneVariableCube A B i T N)
    {s H a b c : Desingularization.LogRegularModels.IdealSheaf k A.K} {V : Desingularization.LogRegularModels.Model k A.K} {M e : ℕ} (hrad : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsRadiusFunction A s V H a b c M e) :
    ∀ z ∈ _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.roundSpace A B i T s V a b c M, ∀ y ∈ V, Desingularization.LogRegularModels.Dominates z (y.map i) → ∀ p, IsBallPresentation i A.uniformizerIdeal y ![T] T p →
      ∀ u ∈ B.F.tube {z}, ∀ R₀ ∈ B.space, Desingularization.LogRegularModels.Dominates z R₀ → ∀ f ∈ _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.roundIdeal A B i T s a b c M R₀,
        Desingularization.SemistableReduction.BallPresentations.gaussNorm u (p.τ f) ≤ B.idealNorm (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.roundIdeal A B i T s a b c M) u := by
  intro z hz y hyV hyz p hp u hu R₀ hR₀ hR₀z f hf
  obtain ⟨hs, -, ha, hb, hc⟩ := hrad.st
  obtain ⟨R', hR', hd, huB, huz, hTz, w, hw, hr, hnm, hwall, hnT⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.exists_restriction_of_mem_tube_roundSpace L Fm C hcube hrad hz hu
  have hJ := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.isStable_roundIdeal Fm C hcube hs ha hb hc M
  have hzPt : BirationalAlgebra.IsPoint z := isPoint_of_mem_of_isNormalVariety L.var (L.normalizedBlowupChartDescription.var B.F.var hJ.1.1).1 hz.1
  have hN : IsNoetherianRing z := (L.base.pt hzPt).2.2.2.1
  have hCn : IsCenterOnNormalizedBlowup A.F s w y := ⟨hrad.op.1 hyV, hasCenter_of_isRestriction hr huz hyz⟩
  have hwV : w ∈ A.F.tube V := ⟨hw.1, hw.2.1, y, hyV, hCn.2⟩
  obtain ⟨hΛ1, hBa, hBb, hBc, -⟩ := hrad.num w hwV (u.v T) (u.nonneg T) hwall
  have hGd : IsLogRegularAtCenterOnBlowup A.F s w := ⟨y, hCn, hrad.good y hyV⟩
  have hPr : IsPrincipalAtCenterOnBlowup A.F s s w := ⟨y, hCn, (L.normalizedBlowupChartDescription.var A.F.var hs.1.1).2.2.1 y (hrad.op.1 hyV)⟩
  have hsee := C.cn.pr_see A.pp hs.1 hs.1 hw hGd hPr
  have hnum := C.num A.K A.j A.F s s hs.1 hs.1 w hw
  have hBs : ballSup A.F s s (u.v T) w ≤ A.idealNorm s w :=
    ((hnum.2 hGd).2.2.2.2.2.2.2.1 _ _ (u.nonneg T) hΛ1 le_rfl).trans ((hnum.1.1 hsee).2)
  obtain ⟨R₁, hR₁, h01⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.exists_dominates_map_of_isOneVariableCube hcube R₀ hR₀
  have hR₀l : BirationalAlgebra.IsLocalSubalgebra R₀ := isLocalSubalgebra_of_mem_of_isNormalVariety L.base L.var B.F.var hR₀
  have hkeep := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.hasCoeffsIn_expand_of_isBallPresentation L FC Fm hcube (hrad.op.1 hyV)
    (isPoint_of_mem_of_isNormalVariety L.var (L.normalizedBlowupChartDescription.var A.F.var hs.1.1).1 (hrad.op.1 hyV)) hp hzPt hyz hR₀ hR₀z
  have hwA : ∃ R ∈ A.space, w.HasCenter R := hw.2.2
  have hnn : ∀ t : Desingularization.LogRegularModels.IdealSheaf k A.K, A.IsStable t → 0 ≤ A.idealNorm t w := fun t ht =>
    (L.valuation_point.norm_ops A.F.var ht.1.1 ht.1.1 hwA).2.2.2.2.1
  have hP : ∀ t : Desingularization.LogRegularModels.IdealSheaf k A.K, A.IsStable t → ballSup A.F s t (u.v T) w ≤ A.idealNorm t w →
      ∀ x ∈ pullAlong i A.space t R₀, MapsIntoWithGaussNormLE z u p.τ (A.idealNorm t w) x := by
    intro t ht hbd x hx
    rw [pullAlong_apply_eq_spanIn_image L.var A.F.var hR₁ hR₀l h01] at hx
    refine _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.mapsIntoWithGaussNormLE_of_mem_spanIn p.τ FC hN huz hkeep (hnn t ht) ?_ x hx
    rintro _ ⟨x, hx, rfl⟩
    exact _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.mapsIntoWithGaussNormLE_idealNorm_of_ballSup_le L Fm C FC hcube hs hrad.op.1 hyV hp hzPt hyz hTz huz hr hw hΛ1 hR₀ hR₀z hR₁ h01 ht hbd x hx
  have hbc : ∀ x ∈ pullAlong i A.space (mulIdeal b c) R₀, MapsIntoWithGaussNormLE z u p.τ (A.idealNorm b w * A.idealNorm c w) x := by
    rw [pullAlong_mulIdeal L.var A.F.var hR₁ hR₀l h01]
    exact _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.mapsIntoWithGaussNormLE_mulIdeal p.τ FC hN huz hkeep (hnn b hb) (hnn c hc) (hP b hb hBb) (hP c hc hBc)
  have habc : ∀ x ∈ pullAlong i A.space (mulIdeal a (mulIdeal b c)) R₀, MapsIntoWithGaussNormLE z u p.τ (A.idealNorm a w * (A.idealNorm b w * A.idealNorm c w)) x := by
    rw [pullAlong_mulIdeal L.var A.F.var hR₁ hR₀l h01]
    exact _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.mapsIntoWithGaussNormLE_mulIdeal p.τ FC hN huz hkeep (hnn a ha) (mul_nonneg (hnn b hb) (hnn c hc)) (hP a ha hBa) hbc
  have hTM : ∀ x ∈ principalIdeal (T ^ M) R₀, MapsIntoWithGaussNormLE z u p.τ (u.v (T ^ M)) x := by
    intro x hx
    refine _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.mapsIntoWithGaussNormLE_of_mem_spanIn p.τ FC hN huz hkeep (u.nonneg _) ?_ x hx
    rintro _ rfl
    refine mapsIntoWithGaussNormLE_of_expand_eq_C p.τ huz (Subalgebra.pow_mem _ hTz M) ?_
    rw [map_pow, ← hp.1, p.expand_radius, hp.1, map_pow]
  have hwallB : ∀ x ∈ wallIdeal i A.space T M a b R₀,
      MapsIntoWithGaussNormLE z u p.τ (max (u.v (T ^ M) * A.idealNorm b w) (A.idealNorm a w)) x :=
    _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.mapsIntoWithGaussNormLE_addIdeal p.τ FC hN huz hkeep (mul_nonneg (u.nonneg _) (hnn b hb))
      (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.mapsIntoWithGaussNormLE_mulIdeal p.τ FC hN huz hkeep (u.nonneg _) (hnn b hb) hTM (hP b hb hBb)) (hP a ha hBa)
  have hall := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.mapsIntoWithGaussNormLE_mulIdeal p.τ FC hN huz hkeep (hnn s hs)
    (mul_nonneg (mul_nonneg (hnn a ha) (mul_nonneg (hnn b hb) (hnn c hc)))
      (le_max_of_le_right (hnn a ha))) (hP s hs hBs)
    (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.mapsIntoWithGaussNormLE_mulIdeal p.τ FC hN huz hkeep (mul_nonneg (hnn a ha) (mul_nonneg (hnn b hb) (hnn c hc)))
      (le_max_of_le_right (hnn a ha)) habc hwallB) f hf
  refine hall.2.trans (le_of_eq ?_)
  have hcen : ∃ R ∈ B.space, u.HasCenter R := ⟨R', hR', hasCenter_of_dominates huz hd⟩
  have hops := (C.see.st B).2.2
  have hA := (C.see.st A).2.2
  have nmul : ∀ {I J}, B.IsStable I → B.IsStable J → Desingularization.LogRegularModels.idealNorm B.F.X (mulIdeal I J) u = Desingularization.LogRegularModels.idealNorm B.F.X I u * Desingularization.LogRegularModels.idealNorm B.F.X J u :=
    fun hI hJ => (L.valuation_point.norm_ops B.F.var hI.1.1 hJ.1.1 hcen).1
  have nadd : ∀ {I J}, B.IsStable I → B.IsStable J → Desingularization.LogRegularModels.idealNorm B.F.X (addIdeal I J) u = max (Desingularization.LogRegularModels.idealNorm B.F.X I u) (Desingularization.LogRegularModels.idealNorm B.F.X J u) :=
    fun hI hJ => (L.valuation_point.norm_ops B.F.var hI.1.1 hJ.1.1 hcen).2.1
  have amul : ∀ {I J}, A.IsStable I → A.IsStable J → Desingularization.LogRegularModels.idealNorm A.F.X (mulIdeal I J) w = Desingularization.LogRegularModels.idealNorm A.F.X I w * Desingularization.LogRegularModels.idealNorm A.F.X J w :=
    fun hI hJ => (L.valuation_point.norm_ops A.F.var hI.1.1 hJ.1.1 hwA).1
  have hbcS := (hA _ _ hb hc).1
  have habcS := (hA _ _ ha hbcS).1
  have hTb := (hops _ _ (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.isStable_principalIdeal_pow Fm C hcube M) (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.isStable_pullAlong_of_isOneVariableCube Fm hcube hb)).1
  have hwS := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.isStable_wallIdeal Fm C hcube ha hb M
  simp only [_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame.idealNorm] at hnm hnT ⊢
  unfold _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.roundIdeal
  rw [nmul (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.isStable_pullAlong_of_isOneVariableCube Fm hcube hs) (hops _ _ (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.isStable_pullAlong_of_isOneVariableCube Fm hcube habcS) hwS).1, nmul (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.isStable_pullAlong_of_isOneVariableCube Fm hcube habcS) hwS]
  unfold wallIdeal
  rw [nadd hTb (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.isStable_pullAlong_of_isOneVariableCube Fm hcube ha), nmul (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.isStable_principalIdeal_pow Fm C hcube M) (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.isStable_pullAlong_of_isOneVariableCube Fm hcube hb), hnT,
    hnm s hs.1.1, hnm _ habcS.1.1, hnm a ha.1.1, hnm b hb.1.1, amul ha hbcS, amul hb hc,
    toFun_pow u (huz.1 hTz)]
end

end Desingularization.SemistableReduction.Cubes.ExistsRoundDecreasingCodim
