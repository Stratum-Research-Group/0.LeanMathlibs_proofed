import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.TorificIdeal
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificIdeals
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u

lemma exists_dominates_of_mem_normalizedBlowup {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] (hB : SpecLocalizationProperties vk) {W : ModelSpace vk K} {J : IdealSheaf vk K}
    {R' : Subalgebra vk.integer K} (h : R' ∈ normalizedBlowup W J) : ∃ R ∈ W, Dominates R' R ∧ CommutativeAlgebra.IsLocalSubalgebra R' := by
  obtain ⟨R, hR, j, -, -, A, -, hA, hd⟩ := h
  exact ⟨R, hR, hd, (hB.spec_iff.mp hA).1⟩

lemma exists_mem_of_forall₂_of_mem_right {α β : Type*} {P : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ P l₁ l₂) {b : β} (hb : b ∈ l₂) : ∃ a ∈ l₁, P a b := by
  induction h with
  | nil => simp at hb
  | cons hab _ ih =>
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨_, List.mem_cons_self .., hab⟩
    · obtain ⟨a, ha, h⟩ := ih hb
      exact ⟨a, List.mem_cons_of_mem _ ha, h⟩

lemma isOpenSubspace_self {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] (hV : VarietyProperties vk) {W : ModelSpace vk K}
    (hW : IsSeparatedVariety W) : IsOpenSubspace W W :=
  ⟨subset_refl _, fun _ hR => hV.pt hW hR⟩

lemma isOver_normalizedBlowup {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] (hB : SpecLocalizationProperties vk) (W : ModelSpace vk K) (J : IdealSheaf vk K) :
    IsOver (normalizedBlowup W J) W := fun _ h => let ⟨R, hR, hd, _⟩ := exists_dominates_of_mem_normalizedBlowup hB h; ⟨R, hR, hd⟩

section
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

lemma exists_dominates_of_mem_wall (hB : SpecLocalizationProperties vk) (hCF : CubeProperties vk) {A B : LocalizedFrame vk} {i : A.K →ₐ[k] B.K} {μ : B.K} {N M : ℕ}
    {a b : IdealSheaf vk A.K} {Ξ : IdealSheaf vk B.K} (hc : IsCubeInOneVariable A B i μ N) {R' : Subalgebra vk.integer B.K}
    (hR' : R' ∈ wall A B i μ M a b Ξ) :
    ∃ R0 ∈ B.variety, Dominates R' R0 ∧ CommutativeAlgebra.IsLocalSubalgebra R' ∧ μ ∈ R' ∧ μ ≠ 0 := by
  obtain ⟨R0, hR0, hd, hl⟩ := exists_dominates_of_mem_normalizedBlowup hB hR'.1
  obtain ⟨-, -, -, -, -, hv, -⟩ := hCF A B i Unit (fun _ => μ) (fun _ => N) hc
  have hm := (hv ()).2 R0 hR0
  exact ⟨R0, hR0, hd, hl, hd.1 hm.1, hm.2.1⟩

lemma isEquivariant_normalizedBlowup (hChF : ChainProperties vk) {B : LocalizedFrame vk} {Ξ : IdealSheaf vk B.K} (hΞ : B.IsStableIdeal Ξ) : IsEquivariant B.c (normalizedBlowup B.variety Ξ) :=
  (hChF.isEquivariant_and_isEquivariant_blowup B.c B.F.var B.F.inv ⟨hΞ.1.1, hΞ.1.2.1, hΞ.2⟩).2

lemma isAdmissible_expansion_of_isMember (hS : CoeffSpanProperties vk) (hChF : ChainProperties vk) {A B : LocalizedFrame vk} {i : A.K →ₐ[k] B.K} {μ : B.K} {N : ℕ}
    (hc : IsCubeInOneVariable A B i μ N) {R' R0 : Subalgebra vk.integer B.K} (hR0 : R0 ∈ B.variety) (hd : Dominates R' R0)
    (hl : CommutativeAlgebra.IsLocalSubalgebra R') {p : LocalPresentation vk B.K} (hp : IsMember B.c R' p) : IsAdmissible i μ p.τ := by
  rcases hp with rfl | ⟨m, hm, hpm⟩
  · exact isAdmissible_torusPresentation_of_isCubeInOneVariable hS hc
  · rw [hChF.at_dom m B.F.var hR0 hl hd] at hpm
    obtain ⟨mA, -, hP⟩ := exists_mem_of_forall₂_of_mem_right hc.lifts hm
    obtain ⟨pA, -, hind⟩ := (hP R0 hR0).1 p hpm
    exact isAdmissible_of_extendsPresentationFixingVars i (fun _ : Unit => μ) () hind

lemma mapsCoeffsInto_torificIdeal_of_mem_wall (hK : CoeffPreservationProperties vk) (hS : CoeffSpanProperties vk) (hB : SpecLocalizationProperties vk) (hCF : CubeProperties vk) (hChF : ChainProperties vk)
    {A B : LocalizedFrame vk} {i : A.K →ₐ[k] B.K} {μ : B.K} {N M : ℕ} {a b : IdealSheaf vk A.K} {Ξ : IdealSheaf vk B.K}
    (hc : IsCubeInOneVariable A B i μ N) (hΞ : B.IsStableIdeal Ξ) {R' : Subalgebra vk.integer B.K} (hR' : R' ∈ wall A B i μ M a b Ξ)
    {p : LocalPresentation vk B.K} (hp : IsMember B.c R' p) : MapsCoeffsInto p.τ (torificIdeal i μ M R') := by
  obtain ⟨R0, hR0, hd, hl, -, -⟩ := exists_dominates_of_mem_wall hB hCF hc hR'
  exact mapsCoeffsInto_torificIdeal hK (isAdmissible_expansion_of_isMember hS hChF hc hR0 hd hl hp) (isEquivariant_normalizedBlowup hChF hΞ R' hR'.1 p hp) M

lemma exists_pullback_eq_span_singleton_scalesByUnit (hK : CoeffPreservationProperties vk) (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hNormalizedBlowupProperties : NormalizedBlowupProperties vk) (hIdealSheafProperties : IdealSheafProperties vk) (hIcl : IntegralClosureOfIdealProperties vk)
    (hStab : StabilityProperties vk) (hTor : TorusPresentationProperties vk) (hChF : ChainProperties vk) {B : LocalizedFrame vk} {Ξ : IdealSheaf vk B.K} (hΞ : B.IsStableIdeal Ξ)
    {R' : Subalgebra vk.integer B.K} (hR' : R' ∈ normalizedBlowup B.variety Ξ) {p : LocalPresentation vk B.K} (hp : IsMember B.c R' p) :
    ∃ g, pullback B.variety Ξ R' = span R' {g} ∧ ScalesByUnit (R' : Set B.K) p.τ g := by
  have hvar := hNormalizedBlowupProperties.var B.F.var hΞ.1.1
  obtain ⟨g, hg⟩ := hvar.2.2.1 R' hR'
  have hInvN : IsStable B.c (normalizedBlowup B.variety Ξ) (pullback B.variety Ξ) :=
    (hStab.pullI B.c B.F.var B.F.inv hvar.1 (hvar.2.2.2 B.F.G B.F.inv hΞ.1.2.1) (isOver_normalizedBlowup hB _ _)
      (isEquivariant_normalizedBlowup hChF hΞ)).1 ⟨hΞ.1.1, hΞ.1.2.1, hΞ.2⟩
  obtain ⟨E, hE, hRE, -⟩ := hV.pt hvar.1 hR'
  have hpt := hB.pt ⟨E, hE, hRE⟩
  obtain ⟨hsub, -, T, -, ⟨t, htT, ht0⟩, hT⟩ := hIdealSheafProperties.at_pt (isOpenSubspace_self hV hvar.1) hInvN.1 hR'
  have hgmem : g ∈ pullback B.variety Ξ R' := by rw [hg]; exact Submodule.subset_span (Set.mem_singleton g)
  have hgR : g ∈ R' := hsub hgmem
  have hg0 : g ≠ 0 := by
    rintro rfl
    have htm : t ∈ pullback B.variety Ξ R' := by rw [hT]; exact Submodule.subset_span htT
    rw [hg] at htm
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp htm
    exact ht0 (by rw [← hr, smul_zero])
  refine ⟨g, hg, hK.princ p.τ p.id0 hpt.2.1 hgR hg0 ?_⟩
  rcases hp with rfl | ⟨m, hm, hpm⟩
  · have hk := (hTor.invIdl_iff B.c.isTor (hvar.2.2.2 B.F.G B.F.inv hΞ.1.2.1) hInvN.1).mp hInvN.2.1 R' hR'
    intro d
    have h1 := hk g hgmem d
    rw [hg] at h1
    exact (hIcl.span (R := R') (I := span R' {g})).2.2.1 (Submodule.subset_span h1)
  · have h1 := hInvN.2.2 m hm R' hR' p hpm g hgmem
    rwa [hg] at h1

lemma mapsCoeffsInto_idealMul_pullback_torificIdeal (hK : CoeffPreservationProperties vk) (hS : CoeffSpanProperties vk) (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hNormalizedBlowupProperties : NormalizedBlowupProperties vk) (hIdealSheafProperties : IdealSheafProperties vk)
    (hIcl : IntegralClosureOfIdealProperties vk) (hStab : StabilityProperties vk) (hTor : TorusPresentationProperties vk) (hCF : CubeProperties vk) (hChF : ChainProperties vk)
    {A B : LocalizedFrame vk} {i : A.K →ₐ[k] B.K} {μ : B.K} {N M : ℕ} {a b : IdealSheaf vk A.K} {Ξ : IdealSheaf vk B.K}
    (hc : IsCubeInOneVariable A B i μ N) (hΞ : B.IsStableIdeal Ξ) {R' : Subalgebra vk.integer B.K} (hR' : R' ∈ wall A B i μ M a b Ξ)
    {p : LocalPresentation vk B.K} (hp : IsMember B.c R' p) : MapsCoeffsInto p.τ (idealMul (pullback B.variety Ξ) (torificIdeal i μ M) R') := by
  obtain ⟨g, hg, hsc⟩ := exists_pullback_eq_span_singleton_scalesByUnit hK hB hV hNormalizedBlowupProperties hIdealSheafProperties hIcl hStab hTor hChF hΞ hR'.1 hp
  exact mapsCoeffsInto_span_mul_of_scalesByUnit hK hS (T := {f | ∃ a : Fin M → B.K, (∀ l : Fin M, a l ∈ Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.weightIdeal i μ l.1 R') ∧ f = ∏ l, a l})
    (isEquivariant_normalizedBlowup hChF hΞ R' hR'.1 p hp) hg hsc (mapsCoeffsInto_torificIdeal_of_mem_wall hK hS hB hCF hChF hc hΞ hR' hp)
end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificIdeals
