import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GluingIdealSheaves.OpenImmersionComaps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GluingIdealSheaves.OverlapCondition
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GluingIdealSheaves.Gluing
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GluingIdealSheaves.chartIdealUntiltNorm_self {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
    (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j : χ.S →+* WittVector p O) (J : V.IdealSheafData) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ.asChartOfDomain j (J.comap χ.c) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j J := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm
  have h : (J.comap χ.c).comap χ.asChartOfDomain.c = J.comap χ.c := Scheme.IdealSheafData.comap_id _
  rw [h]
  rfl

open Scheme.IdealSheafData in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.glue_integrally_closed_ideals_of_glue_compatibility (p : ℕ) [Fact p.Prime] (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GluingIdealSheaves.IntegrallyClosedChartIdealsAgreeOnOverlaps.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.GlueIntegrallyClosedIdealsOnCharts.{u} p := by
  intro V s π ι B hV χ K hK hN
  have hsep : IsSeparated s := hV.1
  have hqc : QuasiCompact s := hV.2.2.1
  have : ∀ z, IsOpenImmersion (χ z).c := fun z => (hK z).2.1
  have : ∀ z, IsAffineHom (χ z).c := fun z =>
    MorphismProperty.of_postcomp (W := @IsAffineHom) (W' := @IsSeparated) (χ z).c s hsep inferInstance
  have hcomp : ∀ z₁ z₂, (K z₁).comap (pullback.fst (χ z₁).c (χ z₂).c) =
      (K z₂).comap (pullback.snd (χ z₁).c (χ z₂).c) := by
    intro z₁ z₂
    refine hC V s π B hV (χ z₁) (χ z₂) (K z₁) (K z₂) (hK z₁).1 (hK z₂).1 (hK z₁).2.1 (hK z₂).2.1
      (hK z₁).2.2.2.1 (hK z₂).2.2.2.1 (hK z₁).2.2.2.2 (hK z₂).2.2.2.2 ?_
    intro O _ _ _ Vp h1 h2 j₁ j₂ hj₁ hj₂ hs
    exact hN O Vp h1 h2 z₁ z₂ j₁ j₂ hj₁ hj₂ hs
  have cm : ∀ {X Y : Scheme.{u}} (f : X ⟶ Y) {I J : Y.IdealSheafData}, I ≤ J → I.comap f ≤ J.comap f :=
    fun f _ _ h => (map_gc f).monotone_l h
  have : CompactSpace V := QuasiCompact.compactSpace_of_compactSpace s
  have hZc : IsCompact (π.support : Set V) := π.support.isClosed.isCompact
  obtain ⟨F, hF⟩ := hZc.elim_finite_subcover
    (fun z : {z // z ∈ (π.support : Set V)} => Set.range (χ z).c.base)
    (fun z => (χ z).c.isOpenEmbedding.isOpen_range)
    (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, (hK ⟨x, hx⟩).2.2.1⟩)
  let K' : V.IdealSheafData := ⨅ z : F, (K z.1).map (χ z.1).c
  have hK'le : ∀ z ∈ F, K' ≤ (K z).map (χ z).c := fun z hz =>
    iInf_le (fun z : F => (K z.1).map (χ z.1).c) ⟨z, hz⟩
  have hmain : ∀ w, K'.comap (χ w).c = K w := by
    intro w
    apply le_antisymm
    · apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GluingIdealSheaves.le_of_le_locally
      intro x
      by_cases hx : (χ w).c.base x ∈ (π.support : Set V)
      · obtain ⟨z, hzF, hxz⟩ : ∃ z ∈ F, (χ w).c.base x ∈ Set.range (χ z).c.base := by
          simpa using hF hx
        refine ⟨pullback (χ z).c (χ w).c, pullback.snd _ _, inferInstance, ?_, ?_⟩
        · rw [Scheme.Pullback.range_snd]; exact hxz
        · rw [← comap_comp, ← pullback.condition, comap_comp, ← hcomp z w]
          exact cm _ (le_trans (cm _ (hK'le z hzF)) (comap_map_le _ _))
      · have hxK : x ∉ ((K w).support : Set _) := fun h => hx (by
          have := (hK w).2.2.2.2 h
          simpa [support_comap] using this)
        let O : (Spec (CommRingCat.of ((χ w).S ⧸ Ideal.span {(χ w).C.equation p}))).Opens :=
          ⟨((K w).support : Set _)ᶜ, (K w).support.isClosed.isOpen_compl⟩
        refine ⟨O, O.ι, inferInstance, ?_, ?_⟩
        · rw [Scheme.Opens.range_ι]; exact hxK
        · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GluingIdealSheaves.comap_eq_top_of_disjoint_support (K w) O.ι (fun y hy => y.2 hy)]
          exact le_top
    · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GluingIdealSheaves.comap_iInf_of_isOpenImmersion]
      exact le_iInf fun z => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GluingIdealSheaves.le_comap_map_of_pullback_eq (χ z.1).c (χ w).c (K z.1) (K w) (hcomp z.1 w)
  refine ⟨K', ?_, ?_, ?_⟩
  · intro U
    show _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsIntegrallyClosedIdeal (K'.ideal U)
    simp only [K', ideal_iInf, iInf_apply]
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GluingIdealSheaves.integrallyClosedIdeal_iInf _ fun z => ?_
    rw [ideal_map_of_isAffineHom]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GluingIdealSheaves.integrallyClosedIdeal_comap _ ((hK z.1).2.2.2.1 _)
  · intro x hx
    by_contra hxZ
    let O : V.Opens := ⟨(π.support : Set V)ᶜ, π.support.isClosed.isOpen_compl⟩
    have htop : K'.comap O.ι = ⊤ := by
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GluingIdealSheaves.comap_iInf_of_isOpenImmersion]
      refine iInf_eq_top.mpr fun z => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GluingIdealSheaves.comap_eq_top_of_disjoint_support _ _ fun y hy => ?_
      rw [support_map] at hy
      have hsub : (χ z.1).c.base '' ((K z.1).support : Set _) ⊆ (π.support : Set V) := by
        rintro _ ⟨t, ht, rfl⟩
        have := (hK z.1).2.2.2.2 ht
        simpa [support_comap] using this
      have := (closure_minimal hsub π.support.isClosed) hy
      exact y.2 this
    have : (K'.comap O.ι).support = ⊥ := by rw [htop]; exact support_top
    have hmem : (⟨x, hxZ⟩ : O) ∈ ((K'.comap O.ι).support : Set O) := by
      simp only [support_comap]; exact hx
    rw [this] at hmem
    exact hmem
  · intro O _ _ _ Vp h1 h2 z j hj
    conv_rhs => rw [← hmain z]
    exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GluingIdealSheaves.chartIdealUntiltNorm_self Vp (χ z) j K').symm

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GluingIdealSheaves.Gluing
