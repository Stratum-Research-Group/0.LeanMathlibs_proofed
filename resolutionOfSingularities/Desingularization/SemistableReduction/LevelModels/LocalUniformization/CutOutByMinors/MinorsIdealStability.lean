import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.CoordinateCutOut
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.FiniteSpanningSets
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.CoherentHorizontalClosure
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.MinorProductStability
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.MinorsIdealHypotheses
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u

namespace MinorIdealIsStable
section
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem exists_mem_rel_of_forall₂ {α β : Type*} {P : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ P l₁ l₂) {b : β} (hb : b ∈ l₂) : ∃ a ∈ l₁, P a b := by
  induction h with
  | nil => simp at hb
  | cons hab _ ih =>
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨_, List.mem_cons_self .., hab⟩
    · obtain ⟨a, ha, h⟩ := ih hb
      exact ⟨a, List.mem_cons_of_mem _ ha, h⟩

theorem closureIdeal_self (ξ : Subalgebra vk.integer K) : closureIdeal ξ ξ = nonunitsIn ξ := by
  ext f; exact ⟨fun h => h.2 le_rfl, fun h => ⟨h.1, fun _ => h⟩⟩

theorem mem_integralClosureIdeal_of_mem {R : Subalgebra vk.integer K} {I : Set K} {f : K} (hf : f ∈ I) : f ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R I := by
  refine ⟨1, fun i => if i = 1 then -f else 0, one_pos, fun i => ?_, by simp⟩
  show (if i = 1 then -f else 0) ∈ _
  split_ifs with h
  · subst h
    rw [pow_one]
    exact Submodule.neg_mem _ (Submodule.subset_span hf)
  · exact Submodule.zero_mem _

theorem le_normalize (A : Subalgebra vk.integer K) : A ≤ GlobalPrincipalization.normalization A := fun x hx =>
  Algebra.subset_adjoin (show IsIntegral A x from isIntegral_algebraMap (x := (⟨x, hx⟩ : A)))

end
end MinorIdealIsStable

open Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.MinorIdealIsStable in
theorem minorsIdeal_eq_mulInvSpan {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] (hRB : NormalizedClosureRestrictionProperties vk) {K K' : Type u} [Field K] [Algebra k K]
    [Field K'] [Algebra k K'] {X : ModelSpace vk K} {ξ : Subalgebra vk.integer K} {ρ : ξ →ₐ[vk.integer] K'} (hX : IsSeparatedVariety X)
    (hξ : ξ ∈ X) (hρ : IsResidueMap ξ ρ) {c : ℕ} (y : Fin c → K) {R' : Subalgebra vk.integer K'} {R : Subalgebra vk.integer K}
    (hR' : IsLocalSubalgebra R') (hb : LiesOver X ρ R' R) : minorsIdeal X ρ y R' = mulInvSpan R' (conormalMinors ρ y (closureIdeal ξ R)) := by
  have huniq := (hRB X ξ ρ hX hξ hρ).2.1
  unfold minorsIdeal
  congr 1
  ext δ
  constructor
  · rintro ⟨R₀, hb0, hδ⟩
    rwa [huniq R' R₀ R hR' hb0 hb] at hδ
  · intro hδ
    exact ⟨R, hb, hδ⟩

open Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.MinorIdealIsStable in
theorem minorsIdealStable_of_isCoherentClosureOfHorizontal {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hI : IdealSheafProperties vk)
    (hRB : NormalizedClosureRestrictionProperties vk) (hT : TorusPresentationProperties vk) (hK : CoeffPreservationProperties vk) (hCl : IsCoherentClosureOfHorizontal vk) : MinorsIdealStable vk := by
  intro A K' _ _ F' c' ξ ρ φ c y hres hφ hinv hy hcut
  have hX := A.F.var
  have hξX : ξ ∈ A.variety := hres.mem
  have hρ := hres.res
  have hRBa := hRB A.variety ξ ρ hX hξX hρ
  have hlocX : ∀ R ∈ A.variety, IsLocalSubalgebra R := fun R hR => by
    obtain ⟨A₀, -, hRA, -⟩ := hV.pt hX hR; exact (hB.spec_iff.1 hRA).1
  have hloc' : ∀ R' ∈ F'.X, IsLocalSubalgebra R' := fun R' hR' => by
    obtain ⟨A₀, -, hRA, -⟩ := hV.pt F'.var hR'; exact (hB.spec_iff.1 hRA).1
  have hξloc : IsLocalSubalgebra ξ := hlocX ξ hξX
  have hspecξ : ∀ R ∈ A.variety, R ≤ ξ → ξ ∈ spec R := fun R hR h => (hV.gen hX hR).2 ⟨hξX, h⟩
  have hbelow : ∀ R' ∈ F'.X, ∃ R, LiesOver A.variety ρ R' R := fun R' hR' => by
    rw [hres.X_eq] at hR'; obtain ⟨R, hb, -⟩ := hR'; exact ⟨R, hb⟩
  have hfgcl : ∀ O, GlobalPrincipalization.IsAffineChart O → spec O ⊆ A.variety → ξ ∈ spec O → ∃ T' : Set A.K, T'.Finite ∧ span O T' = span O (closureIdeal ξ O) := by
    intro O hO hOX hξO
    by_cases hne : ξ = ⊤
    · refine ⟨∅, Set.finite_empty, ?_⟩
      have h0 : ∀ f ∈ closureIdeal ξ O, f = 0 := fun f hf => by
        have h1 := hf.2 (hB.spec_iff.1 hξO).2.1
        by_contra hf0
        rw [hne] at h1
        exact h1.2 ⟨Algebra.mem_top, hf0, Algebra.mem_top⟩
      apply Set.Subset.antisymm
      · exact fun x hx => (Submodule.span_mono (Set.empty_subset _) : Submodule.span O (∅ : Set A.K) ≤ Submodule.span O (closureIdeal ξ O)) hx
      · refine fun x hx => (Submodule.span_le.2 ?_ : Submodule.span O (closureIdeal ξ O) ≤ Submodule.span O (∅ : Set A.K)) hx
        intro f hf; rw [h0 f hf]; exact Submodule.zero_mem _
    · have hϖ0 : A.F.ϖ ≠ 0 := fun h => by
        have h2 := A.F.nrm
        rw [h, map_zero] at h2
        exact (Real.exp_pos _).ne h2
      have hϖ1 : vk A.F.ϖ ≤ 1 := by
        rw [← NNReal.coe_le_coe, A.F.nrm, NNReal.coe_one]
        exact Real.exp_le_one_iff.2 (by norm_num)
      exact exists_finite_span_eq_span_closureIdeal hI (hCl A.K A.variety ξ hX hξX hne ⟨A.F.ϖ, A.F.nrm, hres.hor _ hϖ1 hϖ0⟩) hO hOX
        (fun R hR => (hB.spec_iff.1 hR).2.1) hξO
  have hchart : ∀ O, GlobalPrincipalization.IsAffineChart O → spec O ⊆ A.variety → O ≤ ξ →
      IsGeneratedOn (GlobalPrincipalization.normalization (residueImage ρ O)) (minorsIdeal A.variety ρ y) (mulInvSpan (GlobalPrincipalization.normalization (residueImage ρ O)) (conormalMinors ρ y (closureIdeal ξ O))) ∧
      ∃ x ∈ mulInvSpan (GlobalPrincipalization.normalization (residueImage ρ O)) (conormalMinors ρ y (closureIdeal ξ O)), x ≠ 0 := by
    intro O hO hOX hOξ
    obtain ⟨hξO, hNch, hiff, -⟩ := hRBa.2.2.2.1 O hO hOX hOξ
    have hnoeth := hfgcl O hO hOX hξO
    refine ⟨⟨mulInvSpan_subset _ _, fun R' hR' => ?_⟩,
      exists_ne_zero_mem_mulInvSpan_conormalMinors hB hρ hy hOξ hnoeth (hB.spec_iff.1 hξO).2 (le_normalize _) hNch.2.1⟩
    obtain ⟨-, R, hRO, hb⟩ := (hiff R').1 hR'
    have hR'l := hB.spec_iff.1 hR'
    rw [minorsIdeal_eq_mulInvSpan hRB hX hξX hρ y hR'l.1 hb]
    exact mulInvSpan_conormalMinors_eq_span_of_isLocalizationOf hB hρ hy hOξ hnoeth (le_normalize _) (hB.spec_iff.1 hRO).2 hb.2.1 hR'l.2 hb.2.2.1
  have hIdl : IsCoherentIdealSheaf F'.X (minorsIdeal A.variety ρ y) := by
    refine hI.loc fun R' hR' => ?_
    have hR'X := hR'
    rw [hres.X_eq] at hR'X
    obtain ⟨R, hb, -⟩ := hR'X
    obtain ⟨O, hO, hRO, hOX⟩ := hV.pt hX hb.1
    have hOξ : O ≤ ξ := (hB.spec_iff.1 (hB.trans hRO (hspecξ R hb.1 hb.2.1))).2.1
    obtain ⟨hξO, hNch, hiff, -⟩ := hRBa.2.2.2.1 O hO hOX hOξ
    have hmem : R' ∈ spec (GlobalPrincipalization.normalization (residueImage ρ O)) := (hiff R').2 ⟨hres.X_eq ▸ hR', R, hRO, hb⟩
    obtain ⟨D, hDf, hDsub, hD⟩ := exists_finite_subset_conormalMinors_spanning hB hρ hy hOξ (hfgcl O hO hOX hξO)
    obtain ⟨S, hSf, hS⟩ := exists_finite_span_eq_mulInvSpan (hB.chart hNch).1 hNch.2.1 hDf hDsub
      (hD O (GlobalPrincipalization.normalization (residueImage ρ O)) (isLocalizationOf_self O) hOξ (le_normalize _))
    obtain ⟨⟨hsub, hgen⟩, x, hx, hx0⟩ := hchart O hO hOX hOξ
    refine ⟨_, S, hNch, hmem, hSf, ⟨fun f hf => hsub (hS ▸ Submodule.subset_span hf), fun R'' hR'' => ?_⟩, ?_⟩
    · rw [hgen R'' hR'', ← hS, span_span_of_le (hB.spec_iff.1 hR'').2.1]
    · by_contra hcon
      push Not at hcon
      rw [← hS] at hx
      have hle : Submodule.span (GlobalPrincipalization.normalization (residueImage ρ O)) S ≤ ⊥ := Submodule.span_le.2 (fun f hf => by simp [hcon f hf])
      exact hx0 (by simpa using hle hx)
  have hkeep : ∀ R' ∈ F'.X, ∀ R, LiesOver A.variety ρ R' R → ∀ (p : LocalPresentation vk A.K) (p' : LocalPresentation vk K'), InducesPresentation ξ ρ p p' →
      p'.PreservesSubalgebra R' → MapsCoeffsInto p.τ (nonunitsIn ξ) → MapsCoeffsInto p.τ (closureIdeal ξ R) →
      ∀ f ∈ minorsIdeal A.variety ρ y R', HasCoeffsIn (minorsIdeal A.variety ρ y R') (p'.τ f) := by
    intro R' hR' R hb p p' hind hE hN hIk
    rw [minorsIdeal_eq_mulInvSpan hRB hX hξX hρ y (hloc' R' hR') hb]
    exact minorProductIsStable_of_discretelyValuedBaseSubfield ξ ρ c y (closureIdeal ξ R) R' p p' hξloc hρ hy (fun f hf => hf.2 hb.2.1) hind hE hN hIk
  have htorN : MapsCoeffsInto A.c.tor.τ (nonunitsIn ξ) := by
    have := hinv ξ hξX A.c.tor (Or.inl rfl); rwa [closureIdeal_self] at this
  have hInv : F'.G.IsHomogeneousIdeal F'.X (minorsIdeal A.variety ρ y) := by
    refine (hT.invIdl_iff c'.isTor F'.inv hIdl).2 fun R' hR' => ?_
    obtain ⟨R, hb⟩ := hbelow R' hR'
    exact hkeep R' hR' R hb A.c.tor c'.tor hres.tor (hT.keeps_sp c'.isTor F'.inv R' hR') htorN
      (hinv R hb.1 A.c.tor (Or.inl rfl))
  have hopen : IsOpenSubspace A.variety A.variety := ⟨subset_rfl, fun R hR => hV.pt hX hR⟩
  have hunit : ∀ R'' ∈ F'.X, (1 : K') ∈ F'.π R'' → (1 : K') ∈ minorsIdeal A.variety ρ y R'' := by
    intro R'' hR'' h1
    obtain ⟨R, hb⟩ := hbelow R'' hR''
    rw [hres.π_eq R'' hR'', hRBa.2.2.2.2.1 φ R'' R (hloc' R'' hR'') hb] at h1
    obtain ⟨hφR, hφs, -⟩ := hI.at_pt hopen hφ hb.1
    have h1φ := one_mem_of_one_mem_span_residueImageSet hB hρ (hlocX R hb.1) hb.2.1 hφR hφs (hloc' R'' hR'') hb.2.2 h1
    rw [minorsIdeal_eq_mulInvSpan hRB hX hξX hρ y (hloc' R'' hR'') hb]
    exact one_mem_mulInvSpan_of_closureCutOutByCoordinates hρ hy hb.2.1 (hB.spec_iff.1 (hspecξ R hb.1 hb.2.1)).2 (hcut R hb.1 hb.2.1 h1φ) hb.2.2.1
  have hcos : IsCosupportedIn F'.X (minorsIdeal A.variety ρ y) (pullback F'.X F'.π) := by
    intro R' hR'
    rw [hI.pull_self F'.var F'.idl hR']
    exact isCosupportedIn_of_one_mem hB hV F'.var hIdl F'.idl hunit R' hR'
  refine ⟨⟨⟨hIdl, hInv, hcos⟩, fun m' hm' => ?_⟩, fun O hO hOX hOξ => (hchart O hO hOX hOξ).1⟩
  obtain ⟨m, hm, hmm'⟩ := exists_mem_rel_of_forall₂ hres.lifts hm'
  intro R' hR' p' hp' f hf
  obtain ⟨R, hb⟩ := hbelow R' hR'
  obtain ⟨p, hp, hind⟩ := (hmm' R' hR' R hb).1 p' hp'
  have hE : p'.PreservesSubalgebra R' := by
    obtain ⟨i, rfl, R₀, hR₀, hdom⟩ := hp'
    have hch := m'.chart i
    have hAR' : m'.A i ≤ R' := ((hB.spec_iff.1 hR₀).2.1).trans hdom.1
    have hR'A : R' ∈ spec (m'.A i) := hV.chart_mem F'.var hch.2.1 hR' hAR'
    exact hK.kloc (m'.p i).τ (m'.p i).id0 (hK.kalg hch.2.2.1).1 (hB.spec_iff.1 hR'A).2
  have hpξ : p ∈ m.presentationsAt ξ := by
    obtain ⟨i, rfl, R₀, hR₀, hdom⟩ := hp
    have hAξ : m.A i ≤ ξ := (((hB.spec_iff.1 hR₀).2.1).trans hdom.1).trans hb.2.1
    exact ⟨i, rfl, ξ, hV.chart_mem hX (m.chart i).2.1 hξX hAξ, le_rfl, subset_rfl⟩
  have hN : MapsCoeffsInto p.τ (nonunitsIn ξ) := by
    have := hinv ξ hξX p (Or.inr ⟨m, hm, hpξ⟩); rwa [closureIdeal_self] at this
  have := hkeep R' hR' R hb p p' hind hE hN (hinv R hb.1 p (Or.inr ⟨m, hm, hp⟩)) f hf
  exact fun d => mem_integralClosureIdeal_of_mem (this d)

end Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
