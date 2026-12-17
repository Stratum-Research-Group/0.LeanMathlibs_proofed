import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.StableIdealNorm
import Desingularization.SemistableReduction.FormDescent.Dilatations.StarsOfLevelModelStrata
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.PointValuationSubalgebra
import Mathlib
import Desingularization.SemistableReduction.FormDescent.Dilatations.ToricRefinementStrictness
import Desingularization.SemistableReduction.FormDescent.Dilatations.GoodLocusModelStars
import Desingularization.SemistableReduction.FormDescent.Toroidalization.RelativeResolutionInduction
import Desingularization.SemistableReduction.FormDescent.Toroidalization.SemistableReductionPropositions
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.LevelPropertiesAtEveryLevel
open scoped BigOperators NNReal
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
variable {kk : Type u} [Field kk]

private theorem exists_le_lt_one_of_finite {α : Type*} (φ : α → ℝ) {T : Set α} (hT : T.Finite) :
    (∀ t ∈ T, φ t < 1) → ∃ M, 0 ≤ M ∧ M < 1 ∧ ∀ t ∈ T, φ t ≤ M := by
  refine Set.Finite.induction_on _ hT (fun _ => ⟨0, le_rfl, one_pos, by simp⟩) ?_
  intro a s _ _ ih h
  obtain ⟨M, h0, h1, hM⟩ := ih (fun t ht => h t (Set.mem_insert_of_mem _ ht))
  refine ⟨max M (φ a), le_max_of_le_left h0, max_lt h1 (h a (Set.mem_insert _ _)), ?_⟩
  rintro t (rfl | ht)
  · exact le_max_right _ _
  · exact le_trans (hM t ht) (le_max_left _ _)

theorem normLtOneIff_of_normalizedBlowupAtEveryLevel (g : RankOneBase kk) (hN : NormalizedBlowupAtEveryLevel g) : NormLtOneIff g := by
  intro A L 𝔰 𝔍 hL hs hJ z _ S hS hc
  obtain ⟨⟨s, -, -, hch, hX⟩, -⟩ := ((hN L).var hL.var hs.idl).1
  have hS' : S ∈ normalizedBlowup (L.formSpace A.variety) 𝔰 := hS
  rw [hX] at hS'
  simp only [Set.mem_iUnion] at hS'
  obtain ⟨affineChart, hA0, hSA⟩ := hS'
  have hsub : spec affineChart ⊆ levelModel A L 𝔰 := by
    show spec affineChart ⊆ normalizedBlowup (L.formSpace A.variety) 𝔰
    rw [hX]; exact Set.subset_biUnion_of_mem (u := fun A => spec A) hA0
  obtain ⟨T, hTf, hTA, -, hJS⟩ := hJ affineChart (hch affineChart hA0) hsub
  have e := hJS S hSA
  have hAS : (affineChart : Set L.FormField) ⊆ S := by
    obtain ⟨p, -, rfl⟩ := hSA
    exact fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hTS : T ⊆ S := fun x hx => hAS (hTA hx)
  constructor
  · intro hlt f hf
    have h1 := toFun_inclusion_le_of_mem_span hc hTS zero_le_one (fun t ht => (hc t (hTS ht)).2.1)
    have hfS : f ∈ S := (h1 f (e ▸ hf)).1
    have hb : BddAbove ((fun f => z.v (L.incl f)) '' 𝔍 S) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      exact (h1 x (e ▸ hx)).2
    exact (hc f hfS).2.2.1 (lt_of_le_of_lt (le_csSup hb ⟨f, hf, rfl⟩) hlt)
  · intro hsubN
    have hTSubsetJ : ∀ t ∈ T, t ∈ 𝔍 S := fun t ht => by rw [e]; exact Submodule.subset_span ht
    obtain ⟨M, h0, h1, hM⟩ := exists_le_lt_one_of_finite (fun t => z.v (L.incl t)) hTf
      (fun t ht => (hc t (hTS ht)).2.2.2 (hsubN (hTSubsetJ t ht)))
    refine lt_of_le_of_lt (Real.sSup_le ?_ h0) h1
    rintro _ ⟨x, hx, rfl⟩
    exact (toFun_inclusion_le_of_mem_span hc hTS h0 hM x (e ▸ hx)).2

theorem goodPointLiftsToGModel_of_levelModelCenterExistsUnique (g : RankOneBase kk) (hUp : BlowupDominatesLevelModelWithUniqueCenters g) (hNS : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupProperties g.vE) (hIS : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IdealSheafProperties g.vE)
    (hNL : NormalizedBlowupAtEveryLevel g) : GoodPointLiftsToGModel g := by
  intro A L φs 𝔰 hL hG hs R₀ hR₀ hg
  have hst := (hUp A L 𝔰 hL hs.mod).1
  have h1 : (1 : L.FormField) ∈ 𝔰 (L.restrictSubalgebra R₀) := hs.one _ ((hG.good R₀ hR₀).1 hg)
  have hS₀X : L.restrictSubalgebra R₀ ∈ L.formSpace A.variety := ⟨R₀, hR₀, rfl⟩
  refine ⟨(hNS.of_princ A.F.var hst.1.1 hR₀).2
      ⟨1, eq_span_one_of_one_mem_of_isSeparatedVariety A.F.var hst.1.1 hR₀ (Submodule.subset_span ⟨1, h1, map_one _⟩)⟩, ?_,
    ((hNL L).of_princ hL.var hs.mod.idl hS₀X).2 ⟨1, eq_span_one_of_one_mem_of_isSeparatedVariety hL.var hs.mod.idl hS₀X h1⟩,
    fun z hc => isCenterAtLevel_restrictSubalgebra_of_hasCenter hc⟩
  show Nonempty (LogCoordinates R₀ (pullback A.F.X A.F.π R₀))
  rw [hIS.pull_self A.F.var A.F.idl hR₀]
  exact hg

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
