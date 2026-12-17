import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.MatchedSemistableRefinement
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.GaussPointChains
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.PowerSeriesDeformation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.GaussNormExpansionList
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.TaylorMapDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.IntegralClosureIdealDefs
open scoped BigOperators NNReal
open MvPowerSeries
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
universe u
variable {kk : Type u} [Field kk]

theorem chainFamiliesEmptyOfHorizontal_of_taylorMapExistsUnique (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties g.vE) (hI : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IdealSheafProperties g.vE) (hA : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CoeffSpanProperties g.vE) (hC : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ChainProperties g.vE)
    (hTP : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.TaylorMapExistsUnique g.vE) (hST : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.LogSubmersiveTaylorSubstitution g.vE) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ChainFamiliesEmptyOfHorizontal g := by
  intro A ξ hξ hne h1 hss
  by_contra hM0
  obtain ⟨m, hm⟩ := List.exists_mem_of_ne_nil _ hM0
  obtain ⟨i, hi⟩ := m.cover ξ hξ
  have hq : m.p i ∈ m.presentationsAt ξ := ⟨i, rfl, ξ, hi, le_rfl, subset_rfl⟩
  have hpull : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback A.F.X A.F.π ξ = A.F.π ξ := hI.pull_self A.F.var A.F.idl hξ
  have h1' : (1 : A.K) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback A.F.X A.F.π ξ := by rw [hpull]; exact h1
  have hmonoU : ∀ x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomials (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback A.F.X A.F.π) ξ, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn ξ x := by
    rintro x ⟨hx, hx0, hr⟩
    obtain ⟨-, n, hn⟩ := hr h1'
    rw [one_pow] at hn
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hn
    refine ⟨hx, hx0, ?_⟩
    have e : (a : A.K) * x = 1 := by rw [← ha, Subalgebra.smul_def, smul_eq_mul]
    rw [← eq_inv_of_mul_eq_one_left e]
    exact a.2
  have hsub := A.c.unit m hm ξ hξ (m.p i) hq (hmonoU _ (A.c.rad m hm i ξ hi))
  have hpt : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsPoint ξ := ⟨m.A i, (m.chart i).1, hi⟩
  obtain ⟨hloc, -, hfrac, -⟩ := hB.pt hpt
  obtain ⟨c₀⟩ := A.F.reg ξ hξ h1
  have c : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates ξ (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback A.F.X A.F.π ξ) := hpull ▸ c₀
  obtain ⟨τ₀, hτ₀m, hτ₀T, -⟩ := (hTP A.K (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback A.F.X A.F.π) ξ hpt c).1 1
  obtain ⟨τ, hτ, hτm⟩ := hA.word_hom [A.c.tor, m.p i]
  have hmem : ∀ p ∈ [A.c.tor, m.p i], Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.IsMember A.c ξ p := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr ⟨m, hm, hq⟩
  have hkξ : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.MapsCoeffsInto τ ξ := fun f hf => by
    rw [hτ]
    exact hA.word_keeps _ ξ.zero_mem (fun p hp => (hC.mapsCoeffsInto_of_isMember A.c A.F.var A.F.inv hξ (hmem p hp)).1) f hf
  have hlev : Desingularization.SemistableReduction.TerminalPresentations.MapsFieldOfDefinitionToPowerSeries g.vE ⇑τ := by
    obtain ⟨K₀, hK₀, htor, hfam, -⟩ := A.c.lev
    refine ⟨K₀, hK₀, fun f hf d => ?_⟩
    rw [hτ]
    refine Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.GaussNorms.coeff_expansionOfList_mem_subfield K₀ _ (fun p hp => ?_) f hf d
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact htor
    · exact (hfam m hm i).2
  have hcl : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.closureIdeal ξ ξ = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn ξ := by
    ext f
    exact ⟨fun h => h.2 le_rfl, fun h => ⟨h.1, fun _ => h⟩⟩
  have h0N : (0 : A.K) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn ξ := ⟨ξ.zero_mem, fun h => h.2.1 rfl⟩
  have hkN : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.MapsCoeffsInto τ (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn ξ) := fun f hf => by
    rw [hτ]
    exact hA.word_keeps _ h0N (fun p hp => by rw [← hcl]; exact hss ξ hξ p (hmem p hp)) f hf
  have hπsub : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback A.F.X A.F.π ξ ⊆ ξ := by
    rw [hpull]
    exact (hI.at_pt ⟨subset_rfl, fun R hR => by
      obtain ⟨l, hl⟩ := m.cover R hR
      exact ⟨m.A l, (m.chart l).1, hl, (m.chart l).2.1⟩⟩ A.F.idl hξ).1
  have hrad : ∀ f ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback A.F.X A.F.π ξ, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasCoeffsIn (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.radical ξ (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback A.F.X A.F.π ξ)) (τ f) := fun f hf d =>
    ⟨hkξ f (hπsub hf) d, 1, by
      rw [pow_one]
      have hs := Submodule.smul_mem (Submodule.span ξ (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback A.F.X A.F.π ξ)) (⟨coeff d (τ f), hkξ f (hπsub hf) d⟩ : ξ) (Submodule.subset_span h1')
      rw [Subalgebra.smul_def, smul_eq_mul, mul_one] at hs
      exact hs⟩
  have hfin := ((hST (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback A.F.X A.F.π) ξ c τ₀ hpt hπsub ⟨1, h1', one_ne_zero⟩ hτ₀m hτ₀T (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.expansionOfList [A.c.tor, m.p i]) τ hτ hτm hlev hkξ hrad).2.2 hsub).2
    (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn ξ) (fun f hf => hf.1) (hB.nonU_add hloc) hkN
  have hempty : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn ξ ∩ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomials (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback A.F.X A.F.π) ξ = ∅ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    exact fun hx hm' => hx.2 (hmonoU x hm')
  rw [hempty] at hfin
  apply hne
  rw [eq_top_iff]
  intro x _
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hfrac x
  have hbU : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn ξ b := by
    by_contra hn
    have hbN : b ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn ξ := ⟨hb, hn⟩
    rw [hfin] at hbN
    have : b ∈ (Submodule.span ξ (∅ : Set A.K) : Submodule ξ A.K) := hbN
    rw [Submodule.span_empty] at this
    exact hb0 ((Submodule.mem_bot _).1 this)
  rw [div_eq_mul_inv]
  exact ξ.mul_mem ha hbU.2.2

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
