import Desingularization.SemistableReduction.SncBlowups.PreimageSubmodule
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.SingularLocusIdeals
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.BallFamilies
universe u

namespace StableIdealsRestrictAndPullBack

theorem forall₂_exists_of_mem_left {α β : Type*} {P : α → β → Prop} {l₁ : List α} {l₂ : List β} (h : List.Forall₂ P l₁ l₂)
    {a : α} (ha : a ∈ l₁) : ∃ b ∈ l₂, P a b := by
  induction h with
  | nil => simp at ha
  | @cons a' b' l₁' l₂' hab _ ih =>
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨b', by simp, hab⟩
    · obtain ⟨b, hb, h⟩ := ih ha
      exact ⟨b, List.mem_cons_of_mem _ hb, h⟩

theorem forall₂_exists_of_mem_right {α β : Type*} {P : α → β → Prop} {l₁ : List α} {l₂ : List β} (h : List.Forall₂ P l₁ l₂)
    {b : β} (hb : b ∈ l₂) : ∃ a ∈ l₁, P a b := by
  induction h with
  | nil => simp at hb
  | @cons a' b' l₁' l₂' hab _ ih =>
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨a', by simp, hab⟩
    · obtain ⟨a, ha, h⟩ := ih hb
      exact ⟨a, List.mem_cons_of_mem _ ha, h⟩

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem exists_coeff_eq_of_induces {ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'} {p : LocalPresentation k K} {p' : LocalPresentation k K'}
    (h : Induces ξ ρ p p') (f : ξ) (e : Fin p.N →₀ ℕ) :
    ∃ d, ∃ hf : coeff e (p.τ f) ∈ ξ, coeff d (p'.τ (ρ f)) = ρ ⟨_, hf⟩ := by
  obtain ⟨hN, -, -, hc⟩ := h
  have he : Finsupp.equivMapDomain (finCongr hN) (Finsupp.equivMapDomain (finCongr hN).symm e) = e := by
    ext a; simp
  have hc' := hc f (Finsupp.equivMapDomain (finCongr hN).symm e)
  rw [he] at hc'
  exact ⟨_, hc'⟩

theorem isLocalSubalgebra_of_mem (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) {W : Desingularization.LogRegularModels.Model k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) {R : Subalgebra k K}
    (hR : R ∈ W) : IsLocalSubalgebra R := by
  obtain ⟨A, -, hRA, -⟩ := hV.pt hW hR
  exact (hB.spec_iff.1 hRA).1

theorem isOpenSubspace_self (hV : NormalVarietyProperties k) {W : Desingularization.LogRegularModels.Model k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) : Desingularization.LogRegularModels.IsOpenSubspace W W :=
  ⟨subset_rfl, fun _ hR => hV.pt hW hR⟩

theorem preservesCoeffs_of_mem_presentationsAt (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hK : CoeffPreservationProperties k) {V : Desingularization.LogRegularModels.Model k K} (hvar : Desingularization.LogRegularModels.IsNormalVariety V)
    (m : PresentationFamily V) {R : Subalgebra k K} (hR : R ∈ V) {p : LocalPresentation k K} (hp : p ∈ m.presentationsAt R) :
    PreservesCoeffs p.τ (R : Set K) := by
  obtain ⟨i, rfl, R₀, hR₀, hdom⟩ := hp
  obtain ⟨-, hsub, halg, -⟩ := m.chart i
  have heq : R = R₀ := hV.dom_eq hvar hR (hsub hR₀) (isLocalSubalgebra_of_mem hB hV hvar hR) ⟨le_rfl, subset_rfl⟩ hdom
  subst heq
  exact hK.kloc (m.p i).τ (m.p i).id0 (hK.kalg halg).1 (hB.spec_iff.1 hR₀).2

theorem subset_and_spanIn_eq_of_isCoherentIdeal (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) {W : Desingularization.LogRegularModels.Model k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) {J : Desingularization.LogRegularModels.IdealSheaf k K} (hJ : Desingularization.LogRegularModels.IsCoherentIdeal W J)
    {R : Subalgebra k K} (hR : R ∈ W) : J R ⊆ R ∧ Desingularization.LogRegularModels.spanIn R (J R) = J R :=
  let h := hI.at_pt (isOpenSubspace_self hV hW) hJ hR
  ⟨h.1, h.2.1⟩

end
end StableIdealsRestrictAndPullBack
end Desingularization.SemistableReduction.SingularLocusIdeals
