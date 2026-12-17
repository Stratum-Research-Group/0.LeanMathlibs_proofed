import Desingularization.SemistableReduction.SncBlowups.FixingExtensions
import Desingularization.SemistableReduction.PolydiscInvariance.HenselizationMembership
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.SingularLocusIdeals.ExistsChartAtPushedValuation
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.Families Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.CubeTranslations
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

noncomputable def snocCoords {j : ℕ} (i : K →ₐ[k] K') (χ : Fin j → K) (u : K') : Fin (j + 1) → K' :=
  Fin.snoc (α := fun _ => K') (fun a => i (χ a)) u

@[simp] theorem snocCoords_castSucc {j : ℕ} (i : K →ₐ[k] K') (χ : Fin j → K) (u : K') (a : Fin j) :
    snocCoords i χ u (Fin.castSucc a) = i (χ a) := by simp [snocCoords]

@[simp] theorem snocCoords_last {j : ℕ} (i : K →ₐ[k] K') (χ : Fin j → K) (u : K') :
    snocCoords i χ u (Fin.last j) = u := by simp [snocCoords]

theorem isFamilyAt_of_inducesFixing (hG : GaussExtensionProperties k) (hA : CarriedDeformationsSeparablyAlgebraic k) {ι : Type} {i : K →ₐ[k] K'} {v : ι → K'} {c : ι → ℝ}
    {p : LocalPresentation k K} {p' : LocalPresentation k K'} (hI : InducesFixing i v p p') (hgrp : p.IsGroupLaw → p'.IsGroupLaw) (hV : IsPureTranscendentalExtension i v)
    {η₀ η₁ : Desingularization.LogRegularModels.SeminormPoint k K} {η₁' : Desingularization.LogRegularModels.SeminormPoint k K'} (hg : IsGaussExtension i v c η₁ η₁') (hc0 : ∀ a, 0 ≤ c a)
    {R₀ S : Subalgebra k K} (hF : IsFamilyAt η₀ R₀ S p) (hfix : IsInvariantUnderUnitPolydisc η₁ p.τ) {R' : Subalgebra k K'}
    (hloc : IsLocalSubalgebra R') (hdom : Desingularization.LogRegularModels.Dominates R' (R₀.map i)) (hvR : ∀ a, v a ∈ R') (hT : η₁'.v (i p.T) ≤ 1) :
    IsFamilyAt η₁' R' (Algebra.adjoin k (i '' (S : Set K) ∪ Set.range v)) p' := by
  have hT' := radius_eq_of_inducesFixing hI
  have hgr := hgrp hF.grp
  obtain ⟨⟨h, -, -, hc⟩, hv⟩ := hI
  rcases p' with ⟨N', τ', id0', T', ε', fixT'⟩
  dsimp only at h hc hv hT' hgr ⊢
  subst h
  have hE : ExtendsFixing i v p.τ τ' := ⟨fun f d => by
    obtain ⟨_, hd⟩ := hc ⟨f, Algebra.mem_top⟩ d
    simpa using hd, hv⟩
  refine ⟨hgr, ?_, ?_, ?_, ?_⟩
  · show η₁'.v T' ≤ 1
    rw [hT']; exact hT
  · exact (hG.invariantRadius_iff (ρ := fun _ => 1) p.τ τ' hV hg hc0 (fun _ => zero_le_one) p.id0 hE).2 hfix
  · exact spansFractionField_of_isPureTranscendentalExtension i v hV S hF.frac _ (fun f hf => Algebra.subset_adjoin (Or.inl ⟨f, hf, rfl⟩))
      (fun a => Algebra.subset_adjoin (Or.inr ⟨a, rfl⟩))
  · exact hA.car_ext i v p.τ τ' hE hloc hdom hvR hF.car

theorem isCoordinateTorus_snocCoords_castSucc {j : ℕ} {K₀ : IntermediateField k K} {χ : Fin j → K} {l : Fin j} {i : K →ₐ[k] K'} {u : K'}
    {p : LocalPresentation k K} {p' : LocalPresentation k K'} (hI : InducesFixing i ![u] p p') (ht : IsCoordinateTorus K₀ χ l p) :
    IsCoordinateTorus (K₀.map i) (snocCoords i χ u) (Fin.castSucc l) p' := by
  obtain ⟨l0, h0, h1⟩ := ht
  obtain ⟨⟨h, -, -, hc⟩, hv⟩ := hI
  rcases p' with ⟨N', τ', id0', T', ε', fixT'⟩
  dsimp only at h hc hv ⊢
  subst h
  have hE : ExtendsFixing i ![u] p.τ τ' := ⟨fun f d => by
    obtain ⟨_, hd⟩ := hc ⟨f, Algebra.mem_top⟩ d
    simpa using hd, hv⟩
  refine ⟨l0, ?_, ?_⟩
  · intro f hf
    obtain ⟨g, hg, rfl⟩ := (IntermediateField.mem_map _).1 hf
    show τ' (i g) = C (i g)
    rw [apply_eq_map_of_extendsFixing hE, h0 g hg, map_C]
    rfl
  · intro i'
    refine Fin.lastCases ?_ (fun a => ?_) i'
    · have := hv 0
      simp only [Matrix.cons_val_zero] at this
      have hne : Fin.last j ≠ Fin.castSucc l := (Fin.castSucc_lt_last l).ne'
      simp only [snocCoords_last, if_neg hne]
      exact this
    · simp only [snocCoords_castSucc]
      rw [apply_eq_map_of_extendsFixing hE, h1 a]
      by_cases hal : a = l
      · subst hal; simp
      · rw [if_neg hal, if_neg (fun h => hal (Fin.castSucc_injective _ h)), map_C]; rfl

end
end Desingularization.SemistableReduction.SingularLocusIdeals.ExistsChartAtPushedValuation
