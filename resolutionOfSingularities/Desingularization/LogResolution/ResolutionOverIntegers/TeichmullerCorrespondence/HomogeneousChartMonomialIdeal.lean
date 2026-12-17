import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TorsorMonomialIdeal
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTorsorWithMonomialBoundaryNoetherian
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

section
variable {Λ K₁ K₂ : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field K₁] [Field K₂] [Algebra Λ K₁]
  [Algebra K₁ K₂] [Algebra Λ K₂] [IsScalarTower Λ K₁ K₂] [FaithfulSMul Λ K₁] [FaithfulSMul Λ K₂]
variable {jj r N : ℕ} {F₁ : EquivariantBoundaryVariety Λ K₁ jj} {A₁ : Subalgebra Λ K₁} {E : Fin r → Subalgebra Λ K₁} {α : Fin r → ℕ}
  {B : Fin N → Subalgebra Λ K₁} {x : Fin N → Fin r → K₁} {lam : Fin r → K₂} {AA₀ : Subalgebra Λ K₂}
  {G₂ : TorusGrading Λ K₂ (jj + r)}

namespace TorsorHypotheses
variable (c : TorsorHypotheses F₁ A₁ E α B x lam AA₀ G₂)
include c

theorem exists_homogeneous_chart_monomialIdeal_eq_spanIn_piece_zero : ∀ R ∈ spec AA₀, ∃ A, IsNormalAffineChart A ∧ G₂.IsHomogeneous A ∧ R ∈ spec A ∧ spec A ⊆ spec AA₀ ∧
    ∃ S : Set K₂, S ⊆ A ∧ (∀ f ∈ S, f ∈ G₂.pc 0) ∧ ∀ R' ∈ spec A, monomialIdeal lam α R' = spanIn R' S := by
  intro R hR
  obtain ⟨a, ha⟩ := c.exists_mem_spec_laurentChart hR
  have hla := c.isLocalEquationChart a
  have htr : comapBase (K := K₁) R ∈ spec (B a) := (c.isNormalAffineChart_laurentChart_of_isLocalEquationChart hla).2.1 R ha
  have hR₁ : comapBase (K := K₁) R ∈ F₁.X := c.spec_subset_space_of_isLocalEquationChart hla htr
  obtain ⟨A, hAc, hAinv, hRA, -, S, hSA, hS0, hSgen⟩ := F₁.πdeg0 _ hR₁
  obtain ⟨f, hfA, g, hgB, -, -, hfu, hgu, heq, hinv'⟩ :=
    c.hg.refine hAc hla.1 hAinv hla.2.1 hRA htr
  have hg0 : g ≠ 0 := hgu.2.1
  have hf0 : f ≠ 0 := hfu.2.1
  have hla' := isLocalEquationChart_away c.hb hla hgB hg0 (heq ▸ hinv')
  have hspecB' : spec (away (B a) g) = {R ∈ spec (B a) | IsUnitIn R g} :=
    (c.hb.away_chart hla.1 hgB hg0).2
  have hspecA' : spec (away A f) = {R ∈ spec A | IsUnitIn R f} := (c.hb.away_chart hAc hfA hf0).2
  have hpre := c.pre _ _ hla'
  refine ⟨laurentChart (away (B a) g) (torusFiberCoords (x a) lam), (c.isNormalAffineChart_laurentChart_of_isLocalEquationChart hla').1, c.isHomogeneous_laurentChart hla', ?_, ?_,
    algebraMap K₁ K₂ '' S, ?_, ?_, ?_⟩
  · rw [hpre]
    refine ⟨hR, fun b hb => ?_⟩
    have hmem : comapBase (K := K₁) R ∈ spec (away (B a) g) := by
      rw [hspecB']
      exact ⟨htr, hgu⟩
    exact le_of_mem_spec hmem hb
  · rw [hpre]
    exact fun R' h => h.1
  · rintro _ ⟨s, hs, rfl⟩
    apply algebraMap_mem_laurentChart
    rw [← heq]
    exact Algebra.subset_adjoin (Or.inl (hSA hs))
  · rintro _ ⟨s, hs, rfl⟩
    have h0 := c.g1 0 s (hS0 s hs)
    rwa [extendWeight_zero] at h0
  · intro R' hR'
    have htr' : comapBase (K := K₁) R' ∈ spec (away (B a) g) := (c.isNormalAffineChart_laurentChart_of_isLocalEquationChart hla').2.1 R' hR'
    have htrA : comapBase (K := K₁) R' ∈ spec (away A f) := by
      rw [heq]
      exact htr'
    rw [hspecA'] at htrA
    have hX' : comapBase (K := K₁) R' ∈ F₁.X := c.spec_subset_space_of_isLocalEquationChart hla' htr'
    have hloc : IsLocalSubalgebra (comapBase (K := K₁) R') := (c.hb.spec_iff.1 htr').1
    have hJ : pullback F₁.X F₁.π (comapBase (K := K₁) R') = spanIn (comapBase (K := K₁) R') S :=
      pullback_eq_spanIn c.hv F₁.var F₁.π hX' hloc (hSgen _ htrA.1)
    show spanIn R' {∏ i, lam i ^ α i} = _
    rw [← c.pullToExtension_pullback_eq_of_mem_laurentChart hla' F₁.var hR' hX', pullToExtension_eq_spanIn_image c.hv F₁.var _ hX' hloc hJ]

end TorsorHypotheses
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTorsorWithMonomialBoundaryNoetherian
