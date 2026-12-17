import Desingularization.SemistableReduction.SeriesFamilies.LogTranslationUnits
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.LogSubmersiveTaylorSubstitution
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ : Type}

noncomputable def logCoordFamily {R : Subalgebra k K} {πR : Set K} (c : Desingularization.LogRegularModels.LogCoordinates R πR) : Fin c.r ⊕ Fin c.c ⊕ Fin c.d → K :=
  Sum.elim (fun i => (c.e i : K)) (Sum.elim c.y c.W)

def unitCoordIndicator {R : Subalgebra k K} {πR : Set K} (c : Desingularization.LogRegularModels.LogCoordinates R πR) : Fin c.r ⊕ Fin c.c ⊕ Fin c.d → Bool :=
  Sum.elim (fun _ => true) (fun _ => false)

noncomputable def substitutionOfHom {R : Subalgebra k K} {πR : Set K} (c : Desingularization.LogRegularModels.LogCoordinates R πR) (τ : SeriesAlgHom k K σ) :
    Fin c.r ⊕ Fin c.c ⊕ Fin c.d → MvPowerSeries σ K :=
  Sum.elim (fun i => C ((c.e i : K)⁻¹) * τ (c.e i) - 1)
    (Sum.elim (fun i => τ (c.y i) - C (c.y i)) (fun i => τ (c.W i) - C (c.W i)))

theorem regularCoords_mem {R : Subalgebra k K} {πR : Set K} (c : Desingularization.LogRegularModels.LogCoordinates R πR) (i : Fin c.c) : c.y i ∈ R := by
  have h : c.y i ∈ Desingularization.LogRegularModels.nonUnits R := by
    rw [c.maxl]; exact Submodule.subset_span (Or.inr ⟨i, rfl⟩)
  exact h.1

theorem residueCoords_mem {R : Subalgebra k K} {πR : Set K} (c : Desingularization.LogRegularModels.LogCoordinates R πR) (i : Fin c.d) : c.W i ∈ R := by
  have h := (c.res.1 (MvPolynomial.X i) (MvPolynomial.X_ne_zero i)).1
  simpa using h

theorem isSeparablyGenerated_logCoordFamily (hSep : LogCoordSeparatingTranscendenceBasis k) {π : Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (hPt : IsPoint R) (c : Desingularization.LogRegularModels.LogCoordinates R (π R)) :
    IsSeparablyGenerated k (Sum.elim (logCoordFamily c) (fun e : Empty => e.elim)) := by
  have h := (hSep K π R hPt c).2
  intro f
  have hr : Set.range (Sum.elim (logCoordFamily c) (fun e : Empty => e.elim)) =
      Set.range (Sum.elim (fun i => (c.e i : K)) (Sum.elim c.y c.W)) := by
    rw [Set.Sum.elim_range, Set.range_eq_empty (fun e : Empty => e.elim), Set.union_empty]; rfl
  rw [hr]
  exact h.isSeparable' f

theorem translatesCoords_of_isLogTranslation {R : Subalgebra k K} {πR : Set K} (c : Desingularization.LogRegularModels.LogCoordinates R πR)
    (τ₀ : SeriesAlgHom k K (Fin c.r ⊕ Fin c.c ⊕ Fin c.d)) (hT : IsLogTranslation c 1 τ₀) : TranslatesCoords τ₀ (logCoordFamily c) (unitCoordIndicator c) X 1 := by
  rintro (i | i | i)
  · simpa [logCoordFamily, unitCoordIndicator] using hT.1 i
  · simpa [logCoordFamily, unitCoordIndicator] using hT.2.1 i
  · simpa [logCoordFamily, unitCoordIndicator] using hT.2.2 i

theorem hasZeroConstantCoeffIn_substitutionOfHom (hA : CoeffSpanProperties k) (hK : CoeffPreservationProperties k) (hMonoidMonomialsAreMonomial : MonoidMonomialsAreMonomial k) {π : Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K}
    (c : Desingularization.LogRegularModels.LogCoordinates R (π R)) (τ : SeriesAlgHom k K σ) (hPt : IsPoint R) (hπR : π R ⊆ R) (hne : ∃ f ∈ π R, f ≠ 0)
    (hm : IsDeformation τ) (hk : PreservesCoeffs τ R) (hπ : ∀ f ∈ π R, HasCoeffsIn (Desingularization.LogRegularModels.radical R (π R)) (τ f)) : HasZeroConstantCoeffIn R (substitutionOfHom c τ) := by
  rintro (i | i | i)
  · obtain ⟨U, ⟨hU1, -, hU3⟩, hU⟩ := unit_mem_unitsWithNormalizedImage_of_isDeformation hA hK hMonoidMonomialsAreMonomial c τ hPt hπR hne hm hk hπ i
    have he : C ((c.e i : K)⁻¹) * τ (c.e i) = (U : MvPowerSeries σ K) := by
      rw [hU, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (Units.ne_zero _), map_one, one_mul]
    simp only [substitutionOfHom, Sum.elim_inl]
    rw [he]
    exact ⟨hasCoeffsIn_sub R hU1 (hasCoeffsIn_one R), by simp [hU3]⟩
  · simp only [substitutionOfHom, Sum.elim_inr, Sum.elim_inl]
    exact ⟨hasCoeffsIn_sub R (hk _ (regularCoords_mem c i)) (hasCoeffsIn_C R (regularCoords_mem c i)), by simp [hm (c.y i)]⟩
  · simp only [substitutionOfHom, Sum.elim_inr]
    exact ⟨hasCoeffsIn_sub R (hk _ (residueCoords_mem c i)) (hasCoeffsIn_C R (residueCoords_mem c i)), by simp [hm (c.W i)]⟩

theorem apply_logCoordFamily_eq_substitutionOfHom {R : Subalgebra k K} {πR : Set K} (c : Desingularization.LogRegularModels.LogCoordinates R πR) (τ : SeriesAlgHom k K σ) (i) :
    τ (logCoordFamily c i) = if unitCoordIndicator c i then C (logCoordFamily c i) * (1 + C 1 * substitutionOfHom c τ i) else C (logCoordFamily c i) + C 1 * substitutionOfHom c τ i := by
  rcases i with i | i | i
  · simp only [logCoordFamily, unitCoordIndicator, substitutionOfHom, Sum.elim_inl, if_true, map_one, one_mul, add_sub_cancel]
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ (Units.ne_zero _), map_one, one_mul]
  · simp [logCoordFamily, unitCoordIndicator, substitutionOfHom]
  · simp [logCoordFamily, unitCoordIndicator, substitutionOfHom]

theorem apply_eq_subst_substitutionOfHom (hA : CoeffSpanProperties k) (hB : DeformationExtensionProperties k) (hK : CoeffPreservationProperties k) (hMonoidMonomialsAreMonomial : MonoidMonomialsAreMonomial k) (hSep : LogCoordSeparatingTranscendenceBasis k)
    {π : Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (c : Desingularization.LogRegularModels.LogCoordinates R (π R)) (τ₀ : SeriesAlgHom k K (Fin c.r ⊕ Fin c.c ⊕ Fin c.d))
    (hm₀ : IsDeformation τ₀) (hT : IsLogTranslation c 1 τ₀) (τ : SeriesAlgHom k K σ) (hPt : IsPoint R) (hπR : π R ⊆ R)
    (hne : ∃ f ∈ π R, f ≠ 0) (hm : IsDeformation τ) (hk : PreservesCoeffs τ R) (hπ : ∀ f ∈ π R, HasCoeffsIn (Desingularization.LogRegularModels.radical R (π R)) (τ f)) :
    ∀ f, τ f = subst (substitutionOfHom c τ) (τ₀ f) :=
  hB.fac τ₀ τ (logCoordFamily c) (unitCoordIndicator c) (fun e : Empty => e.elim) 1 (substitutionOfHom c τ) hm₀ hm (isSeparablyGenerated_logCoordFamily hSep hPt c)
    (translatesCoords_of_isLogTranslation c τ₀ hT) (fun b => b.elim) (fun i => (hasZeroConstantCoeffIn_substitutionOfHom hA hK hMonoidMonomialsAreMonomial c τ hPt hπR hne hm hk hπ i).2)
    (apply_logCoordFamily_eq_substitutionOfHom c τ)

end Desingularization.SemistableReduction.BallFamilies.LogSubmersiveTaylorSubstitution
