import Desingularization.SemistableReduction.InitialFrames.BoundedEvaluation
import Desingularization.SemistableReduction.InitialFrames.IsometricFieldRange
import Desingularization.CompleteValuedFields.SupNormEvalTsum
open MvPowerSeries Filter
open scoped Topology

universe u

namespace Desingularization.SemistableReduction.AffinoidFrames.PointSpecialization
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {E H : Type u} [NormedField E] [NormedField H] {m : ℕ}

lemma exists_map_eq_of_coeff_mem_range (j : E →+* H) (c : MvPowerSeries (Fin m) H) (hc : ∀ I, coeff I c ∈ Set.range j) :
    ∃ c₀ : MvPowerSeries (Fin m) E, map j c₀ = c := by
  choose f hf using hc
  let c₀ : MvPowerSeries (Fin m) E := fun I => f I
  refine ⟨c₀, ?_⟩
  ext I
  rw [coeff_map]
  exact hf I

end

section
variable {Q H : Type u} [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q]
  [NormedField H] [IsUltrametricDist H] [CompleteSpace H] {m : ℕ}
  {O : Subring (MvPowerSeries (Fin m) Q)} (hO : ∀ f, f ∈ O ↔ Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (ζ : O →+* H)
  (hζ : ∀ f : O, ‖ζ f‖ = Desingularization.NonarchimedeanAnalysis.supNorm (f : MvPowerSeries (Fin m) Q))

noncomputable def tateEval : TateAlgebra m Q →+* H :=
  ζ.comp
    { toFun := fun f => ⟨(f : MvPowerSeries (Fin m) Q), (hO _).2 (UniversalPolydiscs.TateAlgebraEvaluation.IsRestricted.isBounded f.2)⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }

lemma tateEval_apply (f : TateAlgebra m Q) : tateEval hO ζ f = evalBounded hO ζ (f : MvPowerSeries (Fin m) Q)
    (UniversalPolydiscs.TateAlgebraEvaluation.IsRestricted.isBounded f.2) := rfl

include hζ in
lemma norm_tateEval (f : TateAlgebra m Q) : ‖tateEval hO ζ f‖ = Desingularization.NonarchimedeanAnalysis.supNorm (f : MvPowerSeries (Fin m) Q) := hζ _

include hζ in
lemma eq_of_tateEval_eq {f g : TateAlgebra m Q} (h : tateEval hO ζ f = tateEval hO ζ g) : f = g :=
  Subtype.ext (eq_of_evalBounded_eq hO ζ hζ (UniversalPolydiscs.TateAlgebraEvaluation.IsRestricted.isBounded f.2) (UniversalPolydiscs.TateAlgebraEvaluation.IsRestricted.isBounded g.2) h)

variable {τ : Fin m → MvPowerSeries (Fin m) Q} (hτ : ∀ l, CoeffsNormLeOne (τ l)) (hτR : ∀ l, Desingularization.NonarchimedeanAnalysis.IsRestricted (τ l))

include hζ hτ in
lemma tateEval_compRingHom (c : TateAlgebra m Q) : tateEval hO ζ (compRingHom τ hτ hτR c) =
    Desingularization.NonarchimedeanAnalysis.evalTsum (substSeriesImage hO ζ hτR) (map (constEmbedding hO ζ) (c : MvPowerSeries (Fin m) Q)) :=
  evalBounded_comp hO ζ hζ hτ hτR c.2

include hζ hτ in
lemma isGaussVariables_substSeriesImage (hgE : ∀ (G : MvPolynomial (Fin m) Q) I, ‖G.coeff I‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (MvPolynomial.aeval τ G)) :
    IsGaussVariables (constEmbedding hO ζ).fieldRange (substSeriesImage hO ζ hτR) := by
  refine ⟨norm_substSeriesImage_le_one hO ζ hζ hτ hτR, fun G hG I => ?_⟩
  have hmem : G ∈ Set.range (MvPolynomial.map (σ := Fin m) (constEmbedding hO ζ)) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro x hx
    obtain ⟨J, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 hx
    obtain ⟨a, ha⟩ := RingHom.mem_fieldRange.1 (hG J)
    exact ⟨a, ha⟩
  obtain ⟨G₀, rfl⟩ := hmem
  rw [MvPolynomial.coeff_map, norm_constEmbedding hO ζ hζ, MvPolynomial.eval_map, ← evalBounded_aeval, norm_evalBounded hO ζ hζ]
  exact hgE G₀ I

end

section
variable {Q H : Type u} [NormedField Q] [IsUltrametricDist Q] [NormedField H] [IsUltrametricDist H]
  (ι : Q →+* H) (hι : ∀ x, ‖ι x‖ = ‖x‖)
include hι

lemma isMaximalValuedField_fieldRange (hac : IsAlgClosed Q) (hsph : Desingularization.AbsorbingWords.SphericallyComplete Q)
    (honto : ∀ r : ℝ, 0 ≤ r → ∃ a : Q, ‖a‖ = r) : UniversalPolydiscs.IsMaximalValuedField ι.fieldRange where
  ac := IsAlgClosed.of_ringEquiv Q _ ι.rangeRestrictFieldEquiv
  sph := CoefficientBaseChange.sphericallyComplete_fieldRange_of_isometry ι hι hsph
  onto r hr := by
    obtain ⟨a, ha⟩ := honto r hr
    exact ⟨ι.rangeRestrictField a, by rw [← ha, ← hι a]; rfl⟩

lemma completeSpace_fieldRange (hsph : Desingularization.AbsorbingWords.SphericallyComplete Q) : CompleteSpace ι.fieldRange :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete (CoefficientBaseChange.sphericallyComplete_fieldRange_of_isometry ι hι hsph)

lemma isClosed_fieldRange (hsph : Desingularization.AbsorbingWords.SphericallyComplete Q) : IsClosed (ι.fieldRange : Set H) := by
  have := completeSpace_fieldRange ι hι hsph
  exact (completeSpace_coe_iff_isComplete.1 this).isClosed

lemma norm_rangeRestrictField (x : Q) : ‖ι.rangeRestrictField x‖ = ‖x‖ := hι x

end

section
variable {H : Type u} [Field H]

lemma isAlgebraic_of_mem_span (Kc : Subfield H) (S : Subring H) {s : ℕ} (e : Fin s → H)
    (hS : ∀ x ∈ S, x ∈ Submodule.span Kc (Set.range e)) {y : H} (hy : y ∈ S) : IsAlgebraic Kc y := by
  set W := Submodule.span Kc (Set.range e)
  have : Module.Finite Kc W := Module.Finite.span_of_finite Kc (Set.finite_range e)
  have hW : IsNoetherian Kc W := isNoetherian_of_isNoetherianRing_of_finite Kc W
  set Sa := Algebra.adjoin Kc (S : Set H)
  have hSa : Subalgebra.toSubmodule Sa = Submodule.span Kc (S : Set H) := by
    apply Algebra.adjoin_eq_span_of_subset
    intro x hx
    exact Submodule.subset_span ((Submonoid.closure_le (S := S.toSubmonoid)).2 le_rfl hx)
  have hle : Subalgebra.toSubmodule Sa ≤ W := by
    rw [hSa, Submodule.span_le]
    exact fun x hx => hS x hx
  have hN : IsNoetherian Kc (Subalgebra.toSubmodule Sa) := isNoetherian_of_le hle
  exact (isIntegral_of_submodule_noetherian Sa hN y (Algebra.subset_adjoin hy)).isAlgebraic

end
end Desingularization.SemistableReduction.AffinoidFrames.PointSpecialization
