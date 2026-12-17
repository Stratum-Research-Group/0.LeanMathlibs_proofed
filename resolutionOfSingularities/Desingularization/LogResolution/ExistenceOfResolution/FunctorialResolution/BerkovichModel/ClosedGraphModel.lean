import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichExponentModels
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.Definitions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ExponentModels.NormBound
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetupChartPoint.RootedSetupChartPoints
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.ClosedGraphModel
open AlgebraicGeometry CategoryTheory

universe u

section

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.untiltIdealNorm_le_one {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {V : Scheme.{u}}
    (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j : χ.S →+* WittVector p O) (J : V.IdealSheafData) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j J ≤ 1 := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm
  apply Real.sSup_le _ zero_le_one
  rintro r ⟨s, -, rfl⟩
  exact_mod_cast _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ExponentModels.uNorm_le_one Vp _ _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.untiltIdealNorm_nonneg {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {V : Scheme.{u}}
    (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j : χ.S →+* WittVector p O) (J : V.IdealSheafData) : 0 ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j J := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm
  apply Real.sSup_nonneg
  rintro r ⟨s, -, rfl⟩
  exact NNReal.coe_nonneg _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.log_ratio_mem_Icc {r t : ℝ} (M : ℕ) (_hr0 : 0 ≤ r) (hr1 : r ≤ 1) (ht0 : 0 < t) (ht1 : t < 1) :
    Real.log (max r (t ^ M)) / Real.log t ∈ Set.Icc (0 : ℝ) M := by
  have hlt : Real.log t < 0 := Real.log_neg ht0 ht1
  have hpos : 0 < t ^ M := pow_pos ht0 M
  have hm1 : max r (t ^ M) ≤ 1 := max_le hr1 (pow_le_one₀ ht0.le ht1.le)
  have hmM : t ^ M ≤ max r (t ^ M) := le_max_right _ _
  constructor
  · exact div_nonneg_of_nonpos (Real.log_nonpos (le_trans hpos.le hmM) hm1) hlt.le
  · rw [div_le_iff_of_neg hlt]
    have h := Real.log_le_log hpos hmM
    rw [Real.log_pow] at h
    linarith

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.radius_mem_Ioo_of_good {E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p} {P : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetupChartPoint E} (hP : P.IsAdmissible) : 0 < (P.boundaryNorm : ℝ) ∧ (P.boundaryNorm : ℝ) < 1 := by
  obtain ⟨-, -, -, -, -, -, h0, h1⟩ := hP
  exact ⟨by exact_mod_cast h0, by exact_mod_cast h1⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.logCoordinates_mem_Icc {E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p} {P : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetupChartPoint E} (hP : P.IsAdmissible) (x : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.CoordinateIndex E) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.logCoordinates P x ∈ Set.Icc (0 : ℝ) x.2 :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.log_ratio_mem_Icc x.2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.untiltIdealNorm_nonneg _ _ _ _) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.untiltIdealNorm_le_one _ _ _ _) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.radius_mem_Ioo_of_good hP).1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.radius_mem_Ioo_of_good hP).2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.realizedCoordinates_subset_pi (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.realizedCoordinates E ⊆ Set.pi Set.univ (fun x : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.CoordinateIndex E => Set.Icc (0 : ℝ) x.2) := by
  rintro _ ⟨⟨P, hP⟩, rfl⟩ y -
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.logCoordinates_mem_Icc hP y

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.isCompact_realizedCoordinates {E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p} (h : IsClosed (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.realizedCoordinates E)) : IsCompact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.realizedCoordinates E) :=
  (isCompact_univ_pi (fun x : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.CoordinateIndex E => isCompact_Icc)).of_isClosed_subset h (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.realizedCoordinates_subset_pi E)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.coordinateGraph_subset (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) {W : Scheme.{u}} (ρ : W ⟶ E.EE) (K : W.IdealSheafData) (M : ℕ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.coordinateGraph E ρ K M ⊆ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.realizedCoordinates E ×ˢ Set.Icc (0 : ℝ) M := by
  rintro z ⟨P, hP, χ', j', -, -, rfl⟩
  exact ⟨⟨⟨P, hP⟩, rfl⟩, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.log_ratio_mem_Icc M (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.untiltIdealNorm_nonneg _ _ _ _) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.untiltIdealNorm_le_one _ _ _ _) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.radius_mem_Ioo_of_good hP).1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.radius_mem_Ioo_of_good hP).2⟩

end

end

section

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.exists_continuous_extension_of_closed_graph {L : Type*} [TopologicalSpace L] [CompactSpace L] [T2Space L] (G : Set (L × ℝ)) (M : ℝ)
    (hG : IsClosed G) (hsub : ∀ z ∈ G, z.2 ∈ Set.Icc (0 : ℝ) M)
    (hfun : ∀ z₁ ∈ G, ∀ z₂ ∈ G, z₁.1 = z₂.1 → z₁.2 = z₂.2) :
    ∃ Λ : L → ℝ, Continuous Λ ∧ ∀ z ∈ G, Λ z.1 = z.2 := by
  have Gc : IsCompact G := (isCompact_univ.prod (isCompact_Icc (a := (0 : ℝ)) (b := M))).of_isClosed_subset hG
    (fun z hz => ⟨Set.mem_univ _, hsub z hz⟩)
  set s : Set L := Prod.fst '' G with hs_def
  have hs : IsClosed s := (Gc.image continuous_fst).isClosed
  let f : s → ℝ := fun ℓ => (Classical.choose ℓ.2).2
  have hf : ∀ (ℓ : s) (z : L × ℝ), z ∈ G → z.1 = ℓ.1 → f ℓ = z.2 := by
    intro ℓ z hz hzl
    have hc := Classical.choose_spec ℓ.2
    exact hfun _ hc.1 _ hz (hc.2.trans hzl.symm)
  have hfc : Continuous f := by
    rw [continuous_iff_isClosed]
    intro C hC
    have heq : f ⁻¹' C = Subtype.val ⁻¹' (Prod.fst '' (G ∩ (Set.univ ×ˢ C))) := by
      ext ℓ
      simp only [Set.mem_preimage, Set.mem_image, Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, true_and]
      constructor
      · intro h
        have hc := Classical.choose_spec ℓ.2
        exact ⟨Classical.choose ℓ.2, ⟨hc.1, h⟩, hc.2⟩
      · rintro ⟨z, ⟨hz, hzC⟩, hzl⟩
        rw [hf ℓ z hz hzl]
        exact hzC
    rw [heq]
    exact ((Gc.inter_right (isClosed_univ.prod hC)).image continuous_fst).isClosed.preimage continuous_subtype_val
  obtain ⟨F, hF⟩ := ContinuousMap.exists_restrict_eq hs ⟨f, hfc⟩
  refine ⟨F, F.continuous, fun z hz => ?_⟩
  have hzs : z.1 ∈ s := ⟨z, hz, rfl⟩
  have h1 : F z.1 = (F.restrict s) ⟨z.1, hzs⟩ := rfl
  rw [h1, hF]
  exact hf ⟨z.1, hzs⟩ z hz rfl

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.berkovich_model_of_closed_graph {p : ℕ} [Fact p.Prime] (h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedCoordinatesClosed.{u} p) (h2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelGraphClosureFunctional.{u} p) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichExponentModel.{u} p := by
  intro E
  have hc : IsCompact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.realizedCoordinates E) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.isCompact_realizedCoordinates (h1 E)
  have : CompactSpace (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.realizedCoordinates E) := isCompact_iff_compactSpace.mp hc
  refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.realizedCoordinates E, inferInstance, inferInstance, fun P hP => ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.logCoordinates P, ⟨P, hP⟩, rfl⟩, ?_, ?_⟩
  · rintro ⟨_, ⟨P, hP⟩, rfl⟩
    exact ⟨P, hP, rfl⟩
  · intro W ρ hρ K M hM
    have hcl : closure (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.coordinateGraph E ρ K M) ⊆ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.realizedCoordinates E ×ˢ Set.Icc (0 : ℝ) M :=
      closure_minimal (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.coordinateGraph_subset E ρ K M) ((h1 E).prod isClosed_Icc)
    let G : Set (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.realizedCoordinates E × ℝ) := {z | (z.1.1, z.2) ∈ closure (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.coordinateGraph E ρ K M)}
    have hG : IsClosed G :=
      isClosed_closure.preimage ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
    have hsub : ∀ z ∈ G, z.2 ∈ Set.Icc (0 : ℝ) M := fun z hz => (hcl hz).2
    have hfun : ∀ z₁ ∈ G, ∀ z₂ ∈ G, z₁.1 = z₂.1 → z₁.2 = z₂.2 := fun z₁ hz₁ z₂ hz₂ he =>
      h2 E W ρ hρ K M hM _ hz₁ _ hz₂ (by simp only [he])
    obtain ⟨Λ, hΛc, hΛ⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.exists_continuous_extension_of_closed_graph G M hG hsub hfun
    refine ⟨Λ, hΛc, fun P hP χ' j' hch himg => ?_⟩
    exact hΛ (⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.logCoordinates P, ⟨P, hP⟩, rfl⟩, _) (subset_closure ⟨P, hP, χ', j', hch, himg, rfl⟩)

end

section

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.isClosed_axiomaticCoordinates (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) : IsClosed (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.axiomaticCoordinates E) := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.axiomaticCoordinates
  have ev : ∀ x : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.CoordinateIndex E, Continuous (fun φ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.CoordinateIndex E → ℝ => φ x) := fun x => continuous_apply x
  refine ((((IsClosed.inter ?_ ?_).inter ?_).inter ?_).inter ?_).inter ?_
  · exact isClosed_iInter fun x => isClosed_Icc.preimage (ev x)
  · exact isClosed_iInter fun J => isClosed_iInter fun M => isClosed_iInter fun M' => isClosed_iInter fun _ =>
      isClosed_eq (ev _) ((ev _).min continuous_const)
  · exact isClosed_iInter fun J => isClosed_iInter fun J' => isClosed_iInter fun M =>
      isClosed_eq (ev _) ((ev _).min (ev _))
  · exact isClosed_iInter fun J => isClosed_iInter fun J' => isClosed_iInter fun M =>
      isClosed_eq (ev _) (((ev _).add (ev _)).min continuous_const)
  · exact isClosed_iInter fun M => isClosed_eq (ev _) continuous_const
  · exact isClosed_iInter fun M => isClosed_eq (ev _) continuous_const

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.realized_coordinates_closed_of_axioms {p : ℕ} [Fact p.Prime] (ha : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinatesSatisfyAxioms.{u} p) (hr : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AxiomaticCoordinatesRealized.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedCoordinatesClosed.{u} p := by
  intro E
  have hEq : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.realizedCoordinates E = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.axiomaticCoordinates E := by
    ext φ
    constructor
    · rintro ⟨⟨P, hP⟩, rfl⟩
      exact ha E P hP
    · intro hφ
      obtain ⟨P, hP, rfl⟩ := hr E φ hφ
      exact ⟨⟨P, hP⟩, rfl⟩
  rw [hEq]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.isClosed_axiomaticCoordinates E

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.ClosedGraphModel
