import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SncBlowups.MulInvIdealOfCutOutByBoundary
import Desingularization.SemistableReduction.SncBlowups.MulInvIdealMinorsCoeffs
import Desingularization.SemistableReduction.SncBlowups.CutStratumFrameDefs
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.SingularLocusIdeals
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.BallFamilies
universe u

namespace MulInvMinorsIdealStableOnRestriction
section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem exists_mem_rel_of_forall₂ {α β : Type*} {P : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ P l₁ l₂) {b : β} (hb : b ∈ l₂) : ∃ a ∈ l₁, P a b := by
  induction h with
  | nil => simp at hb
  | cons hab _ ih =>
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨_, List.mem_cons_self .., hab⟩
    · obtain ⟨a, ha, h⟩ := ih hb
      exact ⟨a, List.mem_cons_of_mem _ ha, h⟩

theorem closureIdeal_self (ξ : Subalgebra k K) : closureIdeal ξ ξ = Desingularization.LogRegularModels.nonUnits ξ := by
  ext f; exact ⟨fun h => h.2 le_rfl, fun h => ⟨h.1, fun _ => h⟩⟩

theorem mem_integralClosureIdeal_of_mem {R : Subalgebra k K} {I : Set K} {f : K} (hf : f ∈ I) : f ∈ Desingularization.LogRegularModels.integralClosureIdeal R I := by
  refine ⟨1, fun i => if i = 1 then -f else 0, one_pos, fun i => ?_, by simp⟩
  show (if i = 1 then -f else 0) ∈ _
  split_ifs with h
  · subst h
    rw [pow_one]
    exact Submodule.neg_mem _ (Submodule.subset_span hf)
  · exact Submodule.zero_mem _

theorem le_normalize (A : Subalgebra k K) : A ≤ Desingularization.LogRegularModels.normalization A := fun x hx =>
  Algebra.subset_adjoin (show IsIntegral A x from isIntegral_algebraMap (x := (⟨x, hx⟩ : A)))

end
end MulInvMinorsIdealStableOnRestriction

open Desingularization.SemistableReduction.SingularLocusIdeals.MulInvMinorsIdealStableOnRestriction in
theorem mulInvMinorsIdeal_eq_of_liesOverPoint {k : Type u} [Field k] [Desingularization.PerfectBaseField k] (hRB : NormalizedClosureProperties k) {K K' : Type u} [Field K] [Algebra k K]
    [Field K'] [Algebra k K'] {X : Desingularization.LogRegularModels.Model k K} {ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'} (hX : Desingularization.LogRegularModels.IsNormalVariety X)
    (hξ : ξ ∈ X) (hρ : IsResidueMap ξ ρ) {c : ℕ} (y : Fin c → K) {R' : Subalgebra k K'} {R : Subalgebra k K}
    (hR' : IsLocalSubalgebra R') (hb : LiesOverPoint X ρ R' R) : mulInvMinorsIdeal X ρ y R' = mulInvIdeal R' (conormalMinors ρ y (closureIdeal ξ R)) := by
  have huniq := (hRB X ξ ρ hX hξ hρ).2.1
  unfold mulInvMinorsIdeal
  congr 1
  ext δ
  constructor
  · rintro ⟨R₀, hb0, hδ⟩
    rwa [huniq R' R₀ R hR' hb0 hb] at hδ
  · intro hδ
    exact ⟨R, hb, hδ⟩

open Desingularization.SemistableReduction.SingularLocusIdeals.MulInvMinorsIdealStableOnRestriction in
theorem deltaIdealStableGeneratedByMinors {k : Type u} [Field k] [Desingularization.PerfectBaseField k] (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k)
    (hRB : NormalizedClosureProperties k) (hT : HasTorusPresentations k) (hK : CoeffPreservationProperties k) : DeltaIdealStableGeneratedByMinors k := by
  intro A K' _ _ F' c' ξ ρ φ c y hres hφ hinv hy hcut
  have hX := A.F.var
  have hξX : ξ ∈ A.space := hres.mem
  have hρ := hres.res
  have hRBa := hRB A.space ξ ρ hX hξX hρ
  have hlocX : ∀ R ∈ A.space, IsLocalSubalgebra R := fun R hR => by
    obtain ⟨A₀, -, hRA, -⟩ := hV.pt hX hR; exact (hB.spec_iff.1 hRA).1
  have hloc' : ∀ R' ∈ F'.X, IsLocalSubalgebra R' := fun R' hR' => by
    obtain ⟨A₀, -, hRA, -⟩ := hV.pt F'.var hR'; exact (hB.spec_iff.1 hRA).1
  have hξloc : IsLocalSubalgebra ξ := hlocX ξ hξX
  have hspecξ : ∀ R ∈ A.space, R ≤ ξ → ξ ∈ Desingularization.LogRegularModels.spec R := fun R hR h => (hV.gen hX hR).2 ⟨hξX, h⟩
  have hbelow : ∀ R' ∈ F'.X, ∃ R, LiesOverPoint A.space ρ R' R := fun R' hR' => by
    rw [hres.X_eq] at hR'; obtain ⟨R, hb, -⟩ := hR'; exact ⟨R, hb⟩
  have hchart : ∀ O, Desingularization.LogRegularModels.IsAffineChart O → Desingularization.LogRegularModels.spec O ⊆ A.space → O ≤ ξ →
      IsGeneratedOn (Desingularization.LogRegularModels.normalization (residueImage ρ O)) (mulInvMinorsIdeal A.space ρ y) (mulInvIdeal (Desingularization.LogRegularModels.normalization (residueImage ρ O)) (conormalMinors ρ y (closureIdeal ξ O))) ∧
      ∃ x ∈ mulInvIdeal (Desingularization.LogRegularModels.normalization (residueImage ρ O)) (conormalMinors ρ y (closureIdeal ξ O)), x ≠ 0 := by
    intro O hO hOX hOξ
    obtain ⟨hξO, hNch, hiff, -⟩ := hRBa.2.2.2.1 O hO hOX hOξ
    have hnoeth := (hB.chart hO).1
    refine ⟨⟨mulInvIdeal_subset _ _, fun R' hR' => ?_⟩,
      exists_ne_zero_mem_mulInvIdeal_conormalMinors hB hρ hy hOξ hnoeth (hB.spec_iff.1 hξO).2 (le_normalize _) hNch.2.1⟩
    obtain ⟨-, R, hRO, hb⟩ := (hiff R').1 hR'
    have hR'l := hB.spec_iff.1 hR'
    rw [mulInvMinorsIdeal_eq_of_liesOverPoint hRB hX hξX hρ y hR'l.1 hb]
    exact mulInvIdeal_conormalMinors_eq_spanIn hB hρ hy hOξ hnoeth (le_normalize _) (hB.spec_iff.1 hRO).2 hb.2.1 hR'l.2 hb.2.2.1
  have hIdl : Desingularization.LogRegularModels.IsCoherentIdeal F'.X (mulInvMinorsIdeal A.space ρ y) := by
    refine hI.loc fun R' hR' => ?_
    have hR'X := hR'
    rw [hres.X_eq] at hR'X
    obtain ⟨R, hb, -⟩ := hR'X
    obtain ⟨O, hO, hRO, hOX⟩ := hV.pt hX hb.1
    have hOξ : O ≤ ξ := (hB.spec_iff.1 (hB.trans hRO (hspecξ R hb.1 hb.2.1))).2.1
    obtain ⟨-, hNch, hiff, -⟩ := hRBa.2.2.2.1 O hO hOX hOξ
    have hmem : R' ∈ Desingularization.LogRegularModels.spec (Desingularization.LogRegularModels.normalization (residueImage ρ O)) := (hiff R').2 ⟨hres.X_eq ▸ hR', R, hRO, hb⟩
    exact ⟨_, _, hNch, hmem, (hchart O hO hOX hOξ).1, (hchart O hO hOX hOξ).2⟩
  have hkeep : ∀ R' ∈ F'.X, ∀ R, LiesOverPoint A.space ρ R' R → ∀ (p : LocalPresentation k A.K) (p' : LocalPresentation k K'), Induces ξ ρ p p' →
      p'.IsDefinedOver R' → PreservesCoeffs p.τ (Desingularization.LogRegularModels.nonUnits ξ) → PreservesCoeffs p.τ (closureIdeal ξ R) →
      ∀ f ∈ mulInvMinorsIdeal A.space ρ y R', HasCoeffsIn (mulInvMinorsIdeal A.space ρ y R') (p'.τ f) := by
    intro R' hR' R hb p p' hind hE hN hIk
    rw [mulInvMinorsIdeal_eq_of_liesOverPoint hRB hX hξX hρ y (hloc' R' hR') hb]
    exact mulInvIdealMinorsHasCoeffs ξ ρ c y (closureIdeal ξ R) R' p p' hξloc hρ hy (fun f hf => hf.2 hb.2.1) hind hE hN hIk
  have htorN : PreservesCoeffs A.c.tor.τ (Desingularization.LogRegularModels.nonUnits ξ) := by
    have := hinv ξ hξX A.c.tor (Or.inl rfl); rwa [closureIdeal_self] at this
  have hInv : F'.G.IsInvariantIdeal F'.X (mulInvMinorsIdeal A.space ρ y) := by
    refine (hT.invIdl_iff c'.isTor F'.inv hIdl).2 fun R' hR' => ?_
    obtain ⟨R, hb⟩ := hbelow R' hR'
    exact hkeep R' hR' R hb A.c.tor c'.tor hres.tor (hT.keeps_sp c'.isTor F'.inv R' hR') htorN
      (hinv R hb.1 A.c.tor (Or.inl rfl))
  have hopen : Desingularization.LogRegularModels.IsOpenSubspace A.space A.space := ⟨subset_rfl, fun R hR => hV.pt hX hR⟩
  have hunit : ∀ R'' ∈ F'.X, (1 : K') ∈ F'.π R'' → (1 : K') ∈ mulInvMinorsIdeal A.space ρ y R'' := by
    intro R'' hR'' h1
    obtain ⟨R, hb⟩ := hbelow R'' hR''
    rw [hres.π_eq R'' hR'', hRBa.2.2.2.2.1 φ R'' R (hloc' R'' hR'') hb] at h1
    obtain ⟨hφR, hφs, -⟩ := hI.at_pt hopen hφ hb.1
    have h1φ := one_mem_of_one_mem_spanIn_residueImageSet hB hρ (hlocX R hb.1) hb.2.1 hφR hφs (hloc' R'' hR'') hb.2.2 h1
    rw [mulInvMinorsIdeal_eq_of_liesOverPoint hRB hX hξX hρ y (hloc' R'' hR'') hb]
    exact one_mem_mulInvIdeal_of_isCutOutByBoundary hρ hy hb.2.1 (hB.spec_iff.1 (hspecξ R hb.1 hb.2.1)).2 (hcut R hb.1 hb.2.1 h1φ) hb.2.2.1
  have hcos : Desingularization.LogRegularModels.IsCosupportedIn F'.X (mulInvMinorsIdeal A.space ρ y) (Desingularization.LogRegularModels.pullback F'.X F'.π) := by
    intro R' hR'
    rw [hI.pull_self F'.var F'.idl hR']
    exact isCosupportedIn_of_one_mem hB hV F'.var hIdl F'.idl hunit R' hR'
  refine ⟨⟨⟨hIdl, hInv, hcos⟩, fun m' hm' => ?_⟩, fun O hO hOX hOξ => (hchart O hO hOX hOξ).1⟩
  obtain ⟨m, hm, hmm'⟩ := exists_mem_rel_of_forall₂ hres.lifts hm'
  intro R' hR' p' hp' f hf
  obtain ⟨R, hb⟩ := hbelow R' hR'
  obtain ⟨p, hp, hind⟩ := (hmm' R' hR' R hb).1 p' hp'
  have hE : p'.IsDefinedOver R' := by
    obtain ⟨i, rfl, R₀, hR₀, hdom⟩ := hp'
    have hch := m'.chart i
    have hAR' : m'.A i ≤ R' := ((hB.spec_iff.1 hR₀).2.1).trans hdom.1
    have hR'A : R' ∈ Desingularization.LogRegularModels.spec (m'.A i) := hV.chart_mem F'.var hch.2.1 hR' hAR'
    exact hK.kloc (m'.p i).τ (m'.p i).id0 (hK.kalg hch.2.2.1).1 (hB.spec_iff.1 hR'A).2
  have hpξ : p ∈ m.presentationsAt ξ := by
    obtain ⟨i, rfl, R₀, hR₀, hdom⟩ := hp
    have hAξ : m.A i ≤ ξ := (((hB.spec_iff.1 hR₀).2.1).trans hdom.1).trans hb.2.1
    exact ⟨i, rfl, ξ, hV.chart_mem hX (m.chart i).2.1 hξX hAξ, le_rfl, subset_rfl⟩
  have hN : PreservesCoeffs p.τ (Desingularization.LogRegularModels.nonUnits ξ) := by
    have := hinv ξ hξX p (Or.inr ⟨m, hm, hpξ⟩); rwa [closureIdeal_self] at this
  have := hkeep R' hR' R hb p p' hind hE hN (hinv R hb.1 p (Or.inr ⟨m, hm, hp⟩)) f hf
  exact fun d => mem_integralClosureIdeal_of_mem (this d)

end Desingularization.SemistableReduction.SingularLocusIdeals
