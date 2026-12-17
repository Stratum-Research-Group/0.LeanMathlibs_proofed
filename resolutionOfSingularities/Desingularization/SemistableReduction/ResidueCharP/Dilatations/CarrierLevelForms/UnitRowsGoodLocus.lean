import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.MaximalMinorUnit
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.MonomialsOverResidueConstants
open scoped NNReal BigOperators
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.LevelIdeals

variable {kk : Type u} [Field kk] {g : RankOneBase kk}

theorem unitRows_of_unitGoodLocus (hG : UnitRadiusIntegralPointExists g) (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties g.vE) (hVo : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties g.vE) (hI : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IdealSheafProperties g.vE)
    (hM : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ModelProperties g.vE) (hTP : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.TaylorMapExistsUnique g.vE) (hA : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CoeffSpanProperties g.vE) (hC : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ChainProperties g.vE)
    (hK : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CoeffPreservationProperties g.vE) (hST : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.LogSubmersiveTaylorSubstitution g.vE) : UnitMinorAtIntegralPoint g := by
  classical
  intro A L 𝔰 G Y ξ φ K' _ _ ρ ρo F' tor' m m' h hρ hU hX hπ hti hm hr R' hR' q' hq' R i hb hle hi hu
  obtain ⟨R₀, hR₀X, h0, hR₀', hspec, hTu, c, htr⟩ :=
    hG A L 𝔰 G Y ξ φ K' ρ ρo F' tor' m m' h hρ hU hX hπ hti hm hr R' hR' q' hq' R i hb hle hi hu
  have hq : m.p i ∈ m.presentationsAt R₀ := ⟨i, rfl, R₀, hspec, le_rfl, subset_rfl⟩
  have hsubm := A.c.unit m hm R₀ hR₀X (m.p i) hq hTu
  have hpt : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsPoint R₀ := ⟨m.A i, (m.chart i).1, hspec⟩
  obtain ⟨hloc, -⟩ := hB.pt hpt
  haveI : IsLocalRing R₀ := hB.loc_iff.1 hloc
  obtain ⟨τ₀, hτ₀m, hτ₀T, -⟩ := (hTP A.K (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback A.F.X A.F.π) R₀ hpt c).1 1
  obtain ⟨τ, hτ, hτm⟩ := hA.word_hom [A.c.tor, m.p i]
  have hmem : ∀ p ∈ [A.c.tor, m.p i], Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.IsMember A.c R₀ p := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr ⟨m, hm, hq⟩
  have hkp : ∀ p ∈ [A.c.tor, m.p i], Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.MapsCoeffsInto p.τ (R₀ : Set A.K) := fun p hp =>
    (hC.mapsCoeffsInto_of_isMember A.c A.F.var A.F.inv hR₀X (hmem p hp)).1
  have hkR : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.MapsCoeffsInto τ (R₀ : Set A.K) := fun f hf => by
    rw [hτ]; exact hA.word_keeps _ R₀.zero_mem hkp f hf
  have hlev : Desingularization.SemistableReduction.TerminalPresentations.MapsFieldOfDefinitionToPowerSeries g.vE ⇑τ := by
    obtain ⟨K₀, hK₀, htor, hfam, -⟩ := A.c.lev
    refine ⟨K₀, hK₀, fun f hf d => ?_⟩
    rw [hτ]
    refine Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.GaussNorms.coeff_expansionOfList_mem_subfield K₀ _ (fun p hp => ?_) f hf d
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact htor
    · exact (hfam m hm i).2
  have hopen : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsOpenSubspace A.F.X A.F.X := ⟨subset_rfl, fun S hS => hVo.pt A.F.var hS⟩
  have hπsub : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback A.F.X A.F.π R₀ ⊆ R₀ := by
    rw [hI.pull_self A.F.var A.F.idl hR₀X]
    exact (hI.at_pt hopen A.F.idl hR₀X).1
  have hne : ∃ f ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback A.F.X A.F.π R₀, f ≠ 0 := by
    obtain ⟨ϖ, hϖ0, hϖ1, hrad⟩ := c.bdry
    by_contra hn
    push Not at hn
    have hϖR : algebraMap g.Eb A.K ϖ ∈ R₀ := R₀.algebraMap_mem (⟨ϖ, hϖ1.le⟩ : g.vE.integer)
    have hin : algebraMap g.Eb A.K ϖ ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.radical R₀ (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback A.F.X A.F.π R₀) := by
      rw [hrad]; exact ⟨hϖR, 1, by rw [pow_one]; exact Submodule.subset_span rfl⟩
    obtain ⟨-, n, hn'⟩ := hin
    have hz : ∀ x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R₀ (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback A.F.X A.F.π R₀), x = 0 := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem y hy => exact hn y hy
      | zero => rfl
      | add x y _ _ h1 h2 => rw [h1, h2, add_zero]
      | smul r x _ h1 => rw [h1, smul_zero]
    have := hz _ hn'
    exact hϖ0 ((map_eq_zero_iff _ (algebraMap g.Eb A.K).injective).1 (pow_eq_zero_iff'.1 this).1)
  have hrad : ∀ f ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback A.F.X A.F.π R₀, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasCoeffsIn (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.radical R₀ (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback A.F.X A.F.π R₀)) (τ f) := by
    have hkr : ∀ p ∈ [A.c.tor, m.p i], Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.MapsCoeffsInto p.τ (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.radical R₀ (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback A.F.X A.F.π R₀)) := fun p hp =>
      hK.krad p.τ (hkp p hp) hπsub (((hC.pi A.c (hM.self A.F).1 hopen A.F.inv).2 R₀ hR₀X p (hmem p hp)).1)
    have h0r : (0 : A.K) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.radical R₀ (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback A.F.X A.F.π R₀) :=
      ⟨R₀.zero_mem, 1, by rw [pow_one]; exact Submodule.zero_mem _⟩
    intro f hf
    rw [hτ]
    exact hA.word_keeps _ h0r hkr f ⟨hπsub hf, 1, by rw [pow_one]; exact Submodule.subset_span hf⟩
  obtain ⟨gg, hgg, hsub⟩ := ((hST (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback A.F.X A.F.π) R₀ c τ₀ hpt hπsub hne hτ₀m hτ₀T
    (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.expansionOfList [A.c.tor, m.p i]) τ hτ hτm hlev hkR hrad).2.2 hsubm).1
  have hyR : ∀ j, c.y j ∈ R₀ := fun j => by
    have : c.y j ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R₀ := by
      rw [c.maxl]; exact Submodule.subset_span (Set.mem_union_right _ ⟨j, rfl⟩)
    exact this.1
  have hWR : ∀ j, c.W j ∈ R₀ := fun j => Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.RegularityOfSemistableCharts.mem_of_isResidueTranscendenceBasis R₀ c.W c.res j
  haveI : Fintype (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.expansionOfList [A.c.tor, m.p i]).σ := @Fintype.ofFinite _ (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.expansionOfList [A.c.tor, m.p i]).fin
  have hrow : ∀ n, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasCoeffsIn (R₀ : Set A.K) (coordRowSeries c τ n) := by
    rintro (j | j)
    · exact hkR _ (hyR j)
    · exact hkR _ (hWR j)
  obtain ⟨a, ha⟩ := exists_isUnitIn_det_maximalMinor hA c τ τ₀ hτ₀T gg hgg hsub hrow
  refine ⟨R₀, h0, hR₀', c.c, c.d, fun j => ⟨c.y j, h0 (hyR j)⟩, fun j => ⟨c.W j, h0 (hWR j)⟩, a, htr, hyR, hWR, ?_⟩
  convert ha using 3
  ext j l
  rcases j with j | j <;> simp [coordRowSeries, hτ]

end Desingularization.SemistableReduction.LevelIdeals
