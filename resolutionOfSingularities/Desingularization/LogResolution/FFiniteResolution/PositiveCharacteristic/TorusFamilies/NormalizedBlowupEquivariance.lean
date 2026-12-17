import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.TorificIdealProducts
open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.TorificIdeals
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

lemma exists_dominates_of_mem_normalizedBlowup {k K : Type u} [Field k] [Field K] [Algebra k K] (hB : SubalgebraSpecProperties k) {W : BirationalSpace k K} {J : IdealSheaf k K}
    {R' : Subalgebra k K} (h : R' ∈ normalizedBlowup W J) : ∃ R ∈ W, Dominates R' R ∧ BirationalSubalgebras.IsLocalSubalgebra R' := by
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

lemma isOpenIn_self {k K : Type u} [Field k] [Field K] [Algebra k K] (hV : VarietyProperties k) {W : BirationalSpace k K}
    (hW : IsNormalSeparatedVariety W) : IsOpenIn W W :=
  ⟨subset_refl _, fun _ hR => hV.pt hW hR⟩

lemma liesOver_normalizedBlowup {k K : Type u} [Field k] [Field K] [Algebra k K] (hB : SubalgebraSpecProperties k) (W : BirationalSpace k K) (J : IdealSheaf k K) :
    LiesOver (normalizedBlowup W J) W := fun _ h => let ⟨R, hR, hd, _⟩ := exists_dominates_of_mem_normalizedBlowup hB h; ⟨R, hR, hd⟩

section
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

lemma exists_dominates_of_mem_wall (hB : SubalgebraSpecProperties k) (hCF : CubeProperties k) {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {μ : B.K} {N M : ℕ}
    {a b : IdealSheaf k A.K} {Ξ : IdealSheaf k B.K} (hc : IsCubeOneVariable A B i μ N) {R' : Subalgebra k B.K}
    (hR' : R' ∈ wall A B i μ M a b Ξ) :
    ∃ R0 ∈ B.space, Dominates R' R0 ∧ BirationalSubalgebras.IsLocalSubalgebra R' ∧ μ ∈ R' ∧ μ ≠ 0 := by
  obtain ⟨R0, hR0, hd, hl⟩ := exists_dominates_of_mem_normalizedBlowup hB hR'.1
  obtain ⟨-, -, -, -, -, hv, -⟩ := hCF A B i Unit (fun _ => μ) (fun _ => N) hc
  have hm := (hv ()).2 R0 hR0
  exact ⟨R0, hR0, hd, hl, hd.1 hm.1, hm.2.1⟩

lemma isEquivariant_normalizedBlowup (hChF : ChainProperties k) {B : LocalizedFrame k} {Ξ : IdealSheaf k B.K} (hΞ : B.IsStable Ξ) : IsEquivariant B.c (normalizedBlowup B.space Ξ) :=
  (hChF.isEquivariant_and_blowup_of_isStable B.c B.F.var B.F.inv ⟨hΞ.1.1, hΞ.1.2.1, hΞ.2⟩).2

lemma preservesRangeAndScales_of_isMember (hS : PowerSeriesMapProperties k) (hChF : ChainProperties k) {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {μ : B.K} {N : ℕ}
    (hc : IsCubeOneVariable A B i μ N) {R' R0 : Subalgebra k B.K} (hR0 : R0 ∈ B.space) (hd : Dominates R' R0)
    (hl : BirationalSubalgebras.IsLocalSubalgebra R') {p : LocalPresentation k B.K} (hp : IsMember B.c R' p) : PreservesRangeAndScales i μ p.τ := by
  rcases hp with rfl | ⟨m, hm, hpm⟩
  · exact preservesRangeAndScales_torus_of_isCubeOneVariable hS hc
  · rw [hChF.at_dom m B.F.var hR0 hl hd] at hpm
    obtain ⟨mA, -, hP⟩ := exists_mem_of_forall₂_of_mem_right hc.lifts hm
    obtain ⟨pA, -, hind⟩ := (hP R0 hR0).1 p hpm
    exact preservesRangeAndScales_of_inducesFixingVariables i (fun _ : Unit => μ) () hind

lemma preserves_torificIdeal_of_mem_wall (hK : PreservationProperties k) (hS : PowerSeriesMapProperties k) (hB : SubalgebraSpecProperties k) (hCF : CubeProperties k) (hChF : ChainProperties k)
    {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {μ : B.K} {N M : ℕ} {a b : IdealSheaf k A.K} {Ξ : IdealSheaf k B.K}
    (hc : IsCubeOneVariable A B i μ N) (hΞ : B.IsStable Ξ) {R' : Subalgebra k B.K} (hR' : R' ∈ wall A B i μ M a b Ξ)
    {p : LocalPresentation k B.K} (hp : IsMember B.c R' p) : Preserves p.τ (torificIdeal i μ M R') := by
  obtain ⟨R0, hR0, hd, hl, -, -⟩ := exists_dominates_of_mem_wall hB hCF hc hR'
  exact preserves_torificIdeal hK (preservesRangeAndScales_of_isMember hS hChF hc hR0 hd hl hp) (isEquivariant_normalizedBlowup hChF hΞ R' hR'.1 p hp) M

lemma exists_generator_isUnitMultiple_of_mem_normalizedBlowup (hK : PreservationProperties k) (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hNormalizedBlowupProperties : NormalizedBlowupProperties k) (hIdealSheafProperties : IdealSheafProperties k) (hIcl : IntegralClosureProperties k)
    (hStab : StabilityProperties k) (hTor : TorusPresentationProperties k) (hChF : ChainProperties k) {B : LocalizedFrame k} {Ξ : IdealSheaf k B.K} (hΞ : B.IsStable Ξ)
    {R' : Subalgebra k B.K} (hR' : R' ∈ normalizedBlowup B.space Ξ) {p : LocalPresentation k B.K} (hp : IsMember B.c R' p) :
    ∃ g, pullback B.space Ξ R' = spanIn R' {g} ∧ IsUnitMultiple (R' : Set B.K) p.τ g := by
  have hvar := hNormalizedBlowupProperties.var B.F.var hΞ.1.1
  obtain ⟨g, hg⟩ := hvar.2.2.1 R' hR'
  have hInvN : IsStable B.c (normalizedBlowup B.space Ξ) (pullback B.space Ξ) :=
    (hStab.pullI B.c B.F.var B.F.inv hvar.1 (hvar.2.2.2 B.F.G B.F.inv hΞ.1.2.1) (liesOver_normalizedBlowup hB _ _)
      (isEquivariant_normalizedBlowup hChF hΞ)).1 ⟨hΞ.1.1, hΞ.1.2.1, hΞ.2⟩
  obtain ⟨E, hE, hRE, -⟩ := hV.pt hvar.1 hR'
  have hpt := hB.pt ⟨E, hE, hRE⟩
  obtain ⟨hsub, -, T, -, ⟨t, htT, ht0⟩, hT⟩ := hIdealSheafProperties.at_pt (isOpenIn_self hV hvar.1) hInvN.1 hR'
  have hgmem : g ∈ pullback B.space Ξ R' := by rw [hg]; exact Submodule.subset_span (Set.mem_singleton g)
  have hgR : g ∈ R' := hsub hgmem
  have hg0 : g ≠ 0 := by
    rintro rfl
    have htm : t ∈ pullback B.space Ξ R' := by rw [hT]; exact Submodule.subset_span htT
    rw [hg] at htm
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp htm
    exact ht0 (by rw [← hr, smul_zero])
  refine ⟨g, hg, hK.princ p.τ p.id0 hpt.2.1 hgR hg0 ?_⟩
  rcases hp with rfl | ⟨m, hm, hpm⟩
  · have hk := (hTor.invIdl_iff B.c.isTor (hvar.2.2.2 B.F.G B.F.inv hΞ.1.2.1) hInvN.1).mp hInvN.2.1 R' hR'
    intro d
    have h1 := hk g hgmem d
    rw [hg] at h1
    exact (hIcl.span (R := R') (I := spanIn R' {g})).2.2.1 (Submodule.subset_span h1)
  · have h1 := hInvN.2.2 m hm R' hR' p hpm g hgmem
    rwa [hg] at h1

lemma preserves_mulIdeal_pullback_torificIdeal (hK : PreservationProperties k) (hS : PowerSeriesMapProperties k) (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hNormalizedBlowupProperties : NormalizedBlowupProperties k) (hIdealSheafProperties : IdealSheafProperties k)
    (hIcl : IntegralClosureProperties k) (hStab : StabilityProperties k) (hTor : TorusPresentationProperties k) (hCF : CubeProperties k) (hChF : ChainProperties k)
    {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {μ : B.K} {N M : ℕ} {a b : IdealSheaf k A.K} {Ξ : IdealSheaf k B.K}
    (hc : IsCubeOneVariable A B i μ N) (hΞ : B.IsStable Ξ) {R' : Subalgebra k B.K} (hR' : R' ∈ wall A B i μ M a b Ξ)
    {p : LocalPresentation k B.K} (hp : IsMember B.c R' p) : Preserves p.τ (mulIdeal (pullback B.space Ξ) (torificIdeal i μ M) R') := by
  obtain ⟨g, hg, hsc⟩ := exists_generator_isUnitMultiple_of_mem_normalizedBlowup hK hB hV hNormalizedBlowupProperties hIdealSheafProperties hIcl hStab hTor hChF hΞ hR'.1 hp
  exact preserves_spanIn_mul_of_isUnitMultiple hK hS (T := {f | ∃ a : Fin M → B.K, (∀ l : Fin M, a l ∈ Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.weightIdeal i μ l.1 R') ∧ f = ∏ l, a l})
    (isEquivariant_normalizedBlowup hChF hΞ R' hR'.1 p hp) hg hsc (preserves_torificIdeal_of_mem_wall hK hS hB hCF hChF hc hΞ hR' hp)
end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.TorificIdeals
