import Desingularization.SemistableReduction.SeriesFamilies.LogCoordSystem
import Desingularization.SemistableReduction.SeriesFamilies.LogChartCoords
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.LogCoordinateSystems
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isUnitIn_div {R : Subalgebra k K} {u v : K} (hu : Desingularization.LogRegularModels.IsUnitIn R u) (hv : Desingularization.LogRegularModels.IsUnitIn R v) : Desingularization.LogRegularModels.IsUnitIn R (u / v) := by
  refine ⟨?_, div_ne_zero hu.2.1 hv.2.1, ?_⟩
  · rw [div_eq_mul_inv]
    exact Subalgebra.mul_mem _ hu.1 hv.2.2
  · rw [inv_div, div_eq_mul_inv]
    exact Subalgebra.mul_mem _ hv.1 hu.2.2

theorem exists_preservesCoeffs_isLogCoordSystem_of_taylor_monomialDivisor (hLogChartTaylorExistsUnique : LogCharts.LogChartTaylorExistsUnique k) (hCG : LogCharts.LogChartPointHasLogCoord k) (hTP : LogCharts.ExistsUniqueTaylorMapAtPoint k) (hMonomialDivUnitTimesMonomial : LogCharts.MonomialDivisorUnitTimesMonomial k)
    (hB : SubalgebraSpectrumProperties k) (hK : CoeffPreservationProperties k) (π : Desingularization.LogRegularModels.IdealSheaf k K) (A : Subalgebra k K) {r c d : ℕ} (e : Fin r → Kˣ)
    (Q : AddSubmonoid (Fin r → ℤ)) (y : Fin c → K) (W : Fin d → K) (a₀ : Fin r → ℤ)
    (hL : LogCharts.IsEtaleLogChart π A e Q y W a₀) :
    ∃ τ₀ : SeriesAlgHom k K (Fin r ⊕ Fin c ⊕ Fin d), PreservesCoeffs τ₀ (A : Set K) ∧
      ∀ R ∈ Desingularization.LogRegularModels.spec A, π R ⊆ R → IsLogCoordSystem π R (logChartCoords e y W) (logChartFlags r c d) τ₀ := by
  obtain ⟨hA, -, -, hgen, ⟨h, het⟩, -, -, hb, hrad⟩ := id hL
  obtain ⟨τ, ⟨hτ0, he, hy, hW⟩, hkeep⟩ := (hLogChartTaylorExistsUnique K π A r c d e Q y W a₀ hL).1 1
  have hkA : PreservesCoeffs τ (A : Set K) := hkeep (one_mem A)
  refine ⟨τ, hkA, fun R hR hπ => ?_⟩
  have hRpt : IsPoint R := ⟨A, hA, hR⟩
  have hloc : IsLocalizationOf A R := (hB.spec_iff.1 hR).2
  have hkR : PreservesCoeffs τ (R : Set K) := hK.kloc τ hτ0 hkA hloc
  have hPR : ∀ f ∈ LogCharts.monomialSubalgebra (k := k) e Q y W, f ∈ R := fun f hf => hloc.1 (h hf)
  obtain ⟨C, φ, hφs, -, -, hφu, hrep⟩ := hCG K π A r c d e Q y W a₀ hL R hR
  obtain ⟨τ', hτ'0, hT', -⟩ := (hTP K π R hRpt C).1 1
  obtain ⟨cc, hcc, -⟩ := hrep τ τ' ⟨hτ0, he, hy, hW⟩ ⟨hτ'0, hT'.1, hT'.2.1, hT'.2.2⟩
  have hQR : ∀ a ∈ Q, LogCharts.laurentMonomial e a ∈ R := fun a ha =>
    hPR _ (Algebra.subset_adjoin (Or.inl (Or.inl ⟨a, ha, rfl⟩)))
  have hMono := laurentMonomial_mem_monomials_of_rad_eq π R e Q a₀ hQR hπ hb (hrad R hR)
  refine ⟨hτ0, (translatesCoords_logChartCoords_iff e y W τ).2 ⟨he, hy, hW⟩, isSeparablyGenerated_logChartCoords_of_isEtaleInclusion hB e Q y W A hA h het, ?_, hkR, ?_, ?_⟩
  · obtain ⟨-, hh, -⟩ := hcc
    rw [C.dim, Fintype.card_congr hh]
    simp [Fintype.card_sum, add_assoc]
  · intro m hm
    obtain ⟨a', -, hu⟩ := hMonomialDivUnitTimesMonomial K π R hRpt C m hm
    obtain ⟨a, rfl⟩ := hφs a'
    have h1 := mapsToUnitMultiple_mul (mapsToUnitMultiple_of_isUnit hτ0 hkR (isUnitIn_div hu (hφu a)))
      (mapsToUnitMultiple_laurentMonomial e (fun i => mapsToUnitMultiple_of_eq_mul_one_add_X (Sum.inl i) (he i)) a)
    have hc0 := laurentMonomial_ne_zero C.e (φ a)
    have he0 := laurentMonomial_ne_zero e a
    have hm0 : m / LogCharts.laurentMonomial C.e (φ a) / (LogCharts.laurentMonomial e a / LogCharts.laurentMonomial C.e (φ a)) * LogCharts.laurentMonomial e a = m := by
      field_simp
    rwa [hm0] at h1
  · rintro (i | i | i)
    · simp only [logChartFlags, logChartCoords, Sum.elim_inl, if_true]
      obtain ⟨a, ha, b, hb', hab⟩ := exists_eq_sub_of_closure_eq_top hgen (Pi.single i 1)
      refine ⟨_, hMono a ha, _, hMono b hb', ?_⟩
      rw [← laurentMonomial_sub, ← hab, laurentMonomial_single]
    · simp only [logChartFlags, logChartCoords, Sum.elim_inr, Sum.elim_inl, Bool.false_eq_true, if_false]
      exact hPR _ (Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩)))
    · simp only [logChartFlags, logChartCoords, Sum.elim_inr, Bool.false_eq_true, if_false]
      exact hPR _ (Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩))

end Desingularization.SemistableReduction.BallFamilies.LogCoordinateSystems
