import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.PullbackAlongCenter
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.NormalizedBlowupImagePoint.Normalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

section
variable {Λ : Type u} [CommRing Λ] {L M : Type u} [Field L] [Algebra Λ L] [Field M] [Algebra Λ M]
  {ξ : Subalgebra Λ L} {ρ : ξ →ₐ[Λ] M}

theorem imagePoint_eq_range {A : Subalgebra Λ L} (hAξ : A ≤ ξ) :
    imagePoint ξ ρ A = (ρ.comp (Subalgebra.inclusion hAξ)).range := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  · rintro ⟨a, rfl⟩
    exact ⟨⟨a, hAξ a.2⟩, a.2, rfl⟩

theorem imagePoint_fg {A : Subalgebra Λ L} (hAξ : A ≤ ξ) (hA : A.FG) : (imagePoint ξ ρ A).FG := by
  rw [imagePoint_eq_range hAξ, ← Algebra.map_top]
  exact ((Subalgebra.fg_top A).2 hA).map _

theorem mem_imagePoint {A : Subalgebra Λ L} (hAξ : A ≤ ξ) {a : L} (ha : a ∈ A) : ρ ⟨a, hAξ ha⟩ ∈ imagePoint ξ ρ A :=
  ⟨⟨a, hAξ ha⟩, ha, rfl⟩

theorem isFractionField_imagePoint (hb : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.SpecAxioms Λ) (hker : ∀ x : ξ, ρ x = 0 ↔ ¬ IsUnitIn ξ (x : L)) (hsurj : Function.Surjective ρ)
    {A : Subalgebra Λ L} (hAξ : A ≤ ξ) (hξA : ξ ∈ spec A) : IsFractionField (imagePoint ξ ρ A) := by
  intro z
  obtain ⟨x, rfl⟩ := hsurj z
  obtain ⟨-, hloc⟩ := hb.spec_iff.1 hξA
  obtain ⟨a, ha, b, hb', hU, hx⟩ := hloc.2 x x.2
  have hρb : ρ ⟨b, hAξ hb'⟩ ≠ 0 := fun h0 => ((hker _).1 h0) hU
  refine ⟨ρ ⟨a, hAξ ha⟩, mem_imagePoint hAξ ha, ρ ⟨b, hAξ hb'⟩, mem_imagePoint hAξ hb', hρb, ?_⟩
  rw [eq_div_iff hρb, ← map_mul]
  congr 1
  ext
  show (x : L) * b = a
  rw [hx, div_mul_cancel₀ _ hU.2.1]

theorem isNormalAffineChart_normalization_imagePoint (hb : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.SpecAxioms Λ) (hv : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.NormalVarietyAxioms Λ) (hnf : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.NormalizationIsFiniteChart Λ) (hker : ∀ x : ξ, ρ x = 0 ↔ ¬ IsUnitIn ξ (x : L))
    (hsurj : Function.Surjective ρ) {X : PointSpace Λ L} (hX : IsNormalVariety X) (hξX : ξ ∈ X) {A : Subalgebra Λ L}
    (hA : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A) (hAX : spec A ⊆ X) (hAξ : A ≤ ξ) :
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart (normalization (imagePoint ξ ρ A)) ∧ IsFractionField (imagePoint ξ ρ A) ∧ (imagePoint ξ ρ A).FG :=
  have hξA : ξ ∈ spec A := hv.chart_mem hX hAX hξX hAξ
  ⟨(hnf (imagePoint_fg hAξ hA.1) (isFractionField_imagePoint hb hker hsurj hAξ hξA)).1, isFractionField_imagePoint hb hker hsurj hAξ hξA, imagePoint_fg hAξ hA.1⟩

theorem isHomogeneous_imagePoint (hgr : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.TorusGradingAxioms Λ) {j : ℕ} {G : TorusGrading Λ L j} {G' : TorusGrading Λ M j}
    (heq : ∀ l (x : ξ), (x : L) ∈ G.pc l → ρ x ∈ G'.pc l) {A : Subalgebra Λ L} (hAξ : A ≤ ξ) (hAi : G.IsHomogeneous A) :
    G'.IsHomogeneous (imagePoint ξ ρ A) := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨s, c, hc, hsum⟩ := hgr.decomp hAi (show (x : L) ∈ A from hx)
  have hx' : x = ∑ l ∈ s, (⟨c l, hAξ (hc l).2⟩ : ξ) := by
    ext; rw [hsum]; simp
  show ρ x ∈ _
  rw [hx', map_sum]
  refine Submodule.sum_mem _ (fun l _ => ?_)
  apply Submodule.mem_iSup_of_mem l
  exact Submodule.mem_inf.2 ⟨heq l _ (hc l).1, mem_imagePoint hAξ (hc l).2⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.NormalizedBlowupImagePoint.Normalization
