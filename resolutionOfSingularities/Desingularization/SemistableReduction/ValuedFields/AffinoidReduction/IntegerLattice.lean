import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.HeightSubstitution
import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.BaseChangeSpan
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.SupNormOfEvaluation
open MvPowerSeries Filter
open scoped Topology

universe u

namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.QuadraticExtensionCompletion
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {E H : Type u} [NormedField E] [NormedField H] {m : ℕ}

lemma exists_preimage (j : E →+* H) (c : MvPowerSeries (Fin m) H) (hc : ∀ I, coeff I c ∈ Set.range j) :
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
  {O : Subring (MvPowerSeries (Fin m) Q)} (hO : ∀ f, f ∈ O ↔ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded f) (ζ : O →+* H)
  (hζ : ∀ f : O, ‖ζ f‖ = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (f : MvPowerSeries (Fin m) Q))

noncomputable def integerLattice : targetRing m Q →+* H :=
  ζ.comp
    { toFun := fun f => ⟨(f : MvPowerSeries (Fin m) Q), (hO _).2 (HullDynamics.HullPoints.IsRestricted.hasBoundedCoeffs f.2)⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }

lemma toRange_apply (f : targetRing m Q) : integerLattice hO ζ f = evalPoint hO ζ (f : MvPowerSeries (Fin m) Q)
    (HullDynamics.HullPoints.IsRestricted.hasBoundedCoeffs f.2) := rfl

include hζ in
lemma norm_toRange (f : targetRing m Q) : ‖integerLattice hO ζ f‖ = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (f : MvPowerSeries (Fin m) Q) := hζ _

include hζ in
lemma toRange_injective {f g : targetRing m Q} (h : integerLattice hO ζ f = integerLattice hO ζ g) : f = g :=
  Subtype.ext (subst_injective hO ζ hζ (HullDynamics.HullPoints.IsRestricted.hasBoundedCoeffs f.2) (HullDynamics.HullPoints.IsRestricted.hasBoundedCoeffs g.2) h)

variable {τ : Fin m → MvPowerSeries (Fin m) Q} (hτ : ∀ l, IntegralityCondition (τ l)) (hτR : ∀ l, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (τ l))

include hζ hτ in
lemma toRange_comp (c : targetRing m Q) : integerLattice hO ζ (heightComparison τ hτ hτR c) =
    evalAt (heightWeight hO ζ hτR) (map (heightInclusion hO ζ) (c : MvPowerSeries (Fin m) Q)) :=
  subst_comp hO ζ hζ hτ hτR c.2

include hζ hτ in
lemma gaussNorm_generator (hgE : ∀ (G : MvPolynomial (Fin m) Q) I, ‖G.coeff I‖ ≤ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (MvPolynomial.aeval τ G)) :
    GaussLemma (heightInclusion hO ζ).fieldRange (heightWeight hO ζ hτR) := by
  refine ⟨norm_generator hO ζ hζ hτ hτR, fun G hG I => ?_⟩
  have hmem : G ∈ Set.range (MvPolynomial.map (σ := Fin m) (heightInclusion hO ζ)) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro x hx
    obtain ⟨J, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 hx
    obtain ⟨a, ha⟩ := RingHom.mem_fieldRange.1 (hG J)
    exact ⟨a, ha⟩
  obtain ⟨G₀, rfl⟩ := hmem
  rw [MvPolynomial.coeff_map, norm_inclusion hO ζ hζ, MvPolynomial.eval_map, ← subst_aeval, norm_subst hO ζ hζ]
  exact hgE G₀ I

end

section
variable {Q H : Type u} [NormedField Q] [IsUltrametricDist Q] [NormedField H] [IsUltrametricDist H]
  (ι : Q →+* H) (hι : ∀ x, ‖ι x‖ = ‖x‖)
include hι

lemma isMaximallyComplete_fieldRange (hac : IsAlgClosed Q) (hsph : Desingularization.SemistableReduction.RegularModels.GeometricFields.IsSphericallyComplete Q)
    (honto : ∀ r : ℝ, 0 ≤ r → ∃ a : Q, ‖a‖ = r) : HullDynamics.IsMaximallyComplete ι.fieldRange where
  ac := IsAlgClosed.of_ringEquiv Q _ ι.rangeRestrictFieldEquiv
  sph := BaseChange.range_subset_sphere ι hι hsph
  onto r hr := by
    obtain ⟨a, ha⟩ := honto r hr
    exact ⟨ι.rangeRestrictField a, by rw [← ha, ← hι a]; rfl⟩

lemma completeSpace_range (hsph : Desingularization.SemistableReduction.RegularModels.GeometricFields.IsSphericallyComplete Q) : CompleteSpace ι.fieldRange :=
  SeriesComposition.completeSpace_of_sphericallyComplete (BaseChange.range_subset_sphere ι hι hsph)

lemma isClosed_range (hsph : Desingularization.SemistableReduction.RegularModels.GeometricFields.IsSphericallyComplete Q) : IsClosed (ι.fieldRange : Set H) := by
  have := completeSpace_range ι hι hsph
  exact (completeSpace_coe_iff_isComplete.1 this).isClosed

lemma norm_rangeRestrictField (x : Q) : ‖ι.rangeRestrictField x‖ = ‖x‖ := hι x

end

section
variable {H : Type u} [Field H]

lemma isAlgebraic_of_span (Kc : Subfield H) (S : Subring H) {s : ℕ} (e : Fin s → H)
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
end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.QuadraticExtensionCompletion
