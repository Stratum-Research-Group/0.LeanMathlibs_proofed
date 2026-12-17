import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.PullbackIdealDomination
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.GoodUnderToricMapOnWall
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem hasWeight_inv {i : K →ₐ[k] K'} {μ : K'} {l : ℤ} {f : K'} (h : HasWeight i μ l f) : HasWeight i μ (-l) f⁻¹ := by
  obtain ⟨g, rfl⟩ := h
  exact ⟨g⁻¹, by rw [map_inv₀, zpow_neg, mul_inv]⟩

theorem isHomogeneous_of_hasWeight {G : TorusGrading k K' 1} {i : K →ₐ[k] K'} {μ : K'}
    (hpc : ∀ l, (G.pc l : Set K') = {x | HasWeight i μ (l 0) x}) {e : ℤ} {x : K'} (h : HasWeight i μ e x) : IsHomogeneous G x := by
  refine ⟨fun _ => e, ?_⟩
  rw [← SetLike.mem_coe, hpc]
  exact h

theorem torusStable_of_component_hasWeight (hG : GradedSubalgebraProperties k) {j : ℕ} {GB : TorusGrading k K' j} {G : TorusGrading k K' 1} {i : K →ₐ[k] K'} {μ : K'}
    (hpc : ∀ l, (G.pc l : Set K') = {x | HasWeight i μ (l 0) x}) (hComponentHasWeight : ∀ L (x : K'), x ∈ GB.pc L → ∃ e : ℤ, HasWeight i μ e x)
    {A : Subalgebra k K'} (hA : GB.IsGradedSubalgebra A) : G.IsGradedSubalgebra A := by
  intro x hx
  obtain ⟨s, c, hc, rfl⟩ := hG.decomp hA hx
  refine Submodule.sum_mem _ fun l _ => ?_
  obtain ⟨e, he⟩ := hComponentHasWeight l (c l) (hc l).1
  have h1 : c l ∈ G.pc (fun _ => e) := by
    rw [← SetLike.mem_coe, hpc]
    exact he
  exact Submodule.mem_iSup_of_mem (fun _ => e) ⟨h1, (hc l).2⟩

theorem isWeightInvariant_of_isGradedSubalgebra {G : TorusGrading k K' 1} {i : K →ₐ[k] K'} {μ : K'}
    (hpc : ∀ l, (G.pc l : Set K') = {x | HasWeight i μ (l 0) x}) {A : Subalgebra k K'} (hA : G.IsGradedSubalgebra A) : IsWeightInvariant i μ A := by
  intro f hf
  have h1 := hA hf
  refine (iSup_le fun l => ?_ : (⨆ l, G.pc l ⊓ Subalgebra.toSubmodule A) ≤
    Submodule.span k {g | g ∈ A ∧ IsWeightHomogeneous i μ g}) h1
  rintro y ⟨hy1, hy2⟩
  refine Submodule.subset_span ⟨hy2, l 0, ?_⟩
  rw [hpc] at hy1
  exact hy1

theorem exists_isAffineChart_le_mem_of_isHomogeneous (hB : SubalgebraSpecProperties k) (hG : GradedSubalgebraProperties k) {j : ℕ} (G : TorusGrading k K' j) {E₁ R' : Subalgebra k K'}
    (hE₁ : GlobalPresentations.IsAffineChart E₁) (hinv : G.IsGradedSubalgebra E₁) (hR' : R' ∈ spec E₁) {x : K'} (hx : x ∈ R') (hhx : IsHomogeneous G x) :
    ∃ E₂, GlobalPresentations.IsAffineChart E₂ ∧ G.IsGradedSubalgebra E₂ ∧ R' ∈ spec E₂ ∧ E₁ ≤ E₂ ∧ x ∈ E₂ := by
  have hx1 : x ∈ spanIn R' {1} := Submodule.mem_span_singleton.2 ⟨⟨x, hx⟩, by simp [Subalgebra.smul_def]⟩
  have h1 : ∀ f ∈ ({1} : Set K'), IsHomogeneous G f := by
    rintro f rfl
    exact ⟨0, G.one⟩
  obtain ⟨h, hhE, hhH, hhU, hhx'⟩ := hG.denom hinv hR' h1 hhx hx1
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hhx'
  have hhxE : h * x ∈ E₁ := by
    rw [← ha]
    simp [Subalgebra.smul_def]
  have h0 : h ≠ 0 := hhU.2.1
  obtain ⟨hc, hsp⟩ := hB.away_chart hE₁ hhE h0
  refine ⟨localizationAway E₁ h, hc, ?_, ?_, ?_, ?_⟩
  · refine hG.adjoin (S := {h⁻¹}) hinv ?_
    rintro f rfl
    obtain ⟨l, hl⟩ := hhH
    exact ⟨-l, G.inv l h hl⟩
  · rw [hsp]
    exact ⟨hR', hhU⟩
  · intro y hy
    exact Algebra.subset_adjoin (Or.inl hy)
  · exact (hB.mem_away hhE h0).2 ⟨1, by rw [pow_one]; exact hhxE⟩

theorem exists_isAffineChart_le_forall_mem_of_isHomogeneous (hB : SubalgebraSpecProperties k) (hG : GradedSubalgebraProperties k) {j : ℕ} (G : TorusGrading k K' j) {R' : Subalgebra k K'} :
    ∀ (L : List K') (E₁ : Subalgebra k K'), GlobalPresentations.IsAffineChart E₁ → G.IsGradedSubalgebra E₁ → R' ∈ spec E₁ →
      (∀ x ∈ L, x ∈ R' ∧ IsHomogeneous G x) →
      ∃ E₂, GlobalPresentations.IsAffineChart E₂ ∧ G.IsGradedSubalgebra E₂ ∧ R' ∈ spec E₂ ∧ E₁ ≤ E₂ ∧ ∀ x ∈ L, x ∈ E₂
  | [], E₁, hc, hi, hR, _ => ⟨E₁, hc, hi, hR, le_rfl, by simp⟩
  | x :: L, E₁, hc, hi, hR, hL => by
    obtain ⟨E₂, hc2, hi2, hR2, hle2, hx2⟩ :=
      exists_isAffineChart_le_mem_of_isHomogeneous hB hG G hc hi hR (hL x List.mem_cons_self).1 (hL x List.mem_cons_self).2
    obtain ⟨E₃, hc3, hi3, hRefined, hle3, hx3⟩ :=
      exists_isAffineChart_le_forall_mem_of_isHomogeneous hB hG G L E₂ hc2 hi2 hR2 (fun y hy => hL y (List.mem_cons_of_mem x hy))
    refine ⟨E₃, hc3, hi3, hRefined, hle2.trans hle3, ?_⟩
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact hle3 hx2
    · exact hx3 y hy

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.GoodUnderToricMapOnWall
