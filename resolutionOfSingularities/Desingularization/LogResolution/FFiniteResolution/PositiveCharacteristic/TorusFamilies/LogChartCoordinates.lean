import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.MonomialOverCube
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.LogCoordinateTranslation
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.LogCoordinatesPthPowers
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.LogCoordinateSystems
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isUnitIn_div {R : Subalgebra k K} {u v : K} (hu : IsUnitIn R u) (hv : IsUnitIn R v) : IsUnitIn R (u / v) := by
  refine ⟨?_, div_ne_zero hu.2.1 hv.2.1, ?_⟩
  · rw [div_eq_mul_inv]
    exact Subalgebra.mul_mem _ hu.1 hv.2.2
  · rw [inv_div, div_eq_mul_inv]
    exact Subalgebra.mul_mem _ hv.1 hu.2.2

theorem exists_preserves_isLogCoordinateSystem_logCoords_of_isLogChart (hLogChartTaylorMapExistsUnique : LogCharts.LogChartTaylorMapExistsUnique k) (hCG : LogCharts.LogChartPointHasLogCoord k) (hTP : LogCharts.TaylorMapExistsUniqueAtPoint k) (hMonomialDivUnitMulMonomial : LogCharts.MonomialDivisorEqUnitMulMonomial k)
    (hB : SubalgebraSpecProperties k) (hK : PreservationProperties k) (π : IdealSheaf k K) (A : Subalgebra k K) {r c d : ℕ} (e : Fin r → Kˣ)
    (Q : AddSubmonoid (Fin r → ℤ)) (y : Fin c → K) (W : Fin d → K) (a₀ : Fin r → ℤ)
    (hL : LogCharts.IsLogChart π A e Q y W a₀) :
    ∃ τ₀ : PowerSeriesHom k K (Fin r ⊕ Fin c ⊕ Fin d), Preserves τ₀ (A : Set K) ∧
      ∀ R ∈ spec A, π R ⊆ R → IsLogCoordinateSystem π R (logCoords e y W) (logCoordFlags r c d) τ₀ := by
  obtain ⟨hA, -, -, hgen, hPG, hdeg, -, hb, hrad⟩ := id hL
  obtain ⟨τ, ⟨hτ0, he, hy, hW⟩, hkeep⟩ := (hLogChartTaylorMapExistsUnique K π A r c d e Q y W a₀ hL).1 1
  have hkA : Preserves τ (A : Set K) := hkeep (one_mem A)
  refine ⟨τ, hkA, fun R hR hπ => ?_⟩
  have hRpt : IsPoint R := ⟨A, hA, hR⟩
  have hloc : IsLocalizationOf A R := (hB.spec_iff.1 hR).2
  have hkR : Preserves τ (R : Set K) := hK.kloc τ hτ0 hkA hloc
  have hPR : ∀ f ∈ ({f | ∃ a ∈ Q, f = LogCharts.laurentMonomial e a} ∪ Set.range y ∪ Set.range W), f ∈ R :=
    fun f hf => hloc.1 (hPG.2.1 hf)
  obtain ⟨C, φ, hφs, -, -, hφu, hrep⟩ := hCG K π A r c d e Q y W a₀ hL R hR
  obtain ⟨τ', hτ'0, hT', -⟩ := (hTP K π R hRpt C).1 1
  obtain ⟨cc, hcc, -⟩ := hrep τ τ' ⟨hτ0, he, hy, hW⟩ ⟨hτ'0, hT'.1, hT'.2.1, hT'.2.2⟩
  have hQR : ∀ a ∈ Q, LogCharts.laurentMonomial e a ∈ R := fun a ha =>
    hPR _ (Or.inl (Or.inl ⟨a, ha, rfl⟩))
  have hMono := laurentMonomial_mem_monomials π R e Q a₀ hQR hπ hb (hrad R hR)
  refine ⟨hτ0, (translates_logCoords_iff e y W τ).2 ⟨he, hy, hW⟩, generatesOverPthPowers_logCoords_of_isAffineChart e Q y W A hA hPG, ?_, hkR, ?_, ?_,
    RationalScaling.isRationalAt_of_isTaylorMap τ ⟨hτ0, he, hy, hW⟩ (Desingularization.LogResolution.FFiniteRings.PDegree.IsPGenerating.of_le_of_forall_eq_div hPG hloc.1 fun f hf => by
      obtain ⟨a, ha, b, hb, hu, e⟩ := hloc.2 f hf
      exact ⟨a, ha, b, hb, hu.2.2, e⟩) fun m hm => by
      obtain ⟨a', -, hu⟩ := hMonomialDivUnitMulMonomial K π R hRpt C m hm
      obtain ⟨a, rfl⟩ := hφs a'
      refine ⟨a, ?_⟩
      have h1 := isUnitIn_div hu (hφu a)
      have hc0 := laurentMonomial_ne_zero C.e (φ a)
      have he0 := laurentMonomial_ne_zero e a
      rwa [show m / LogCharts.laurentMonomial C.e (φ a) / (LogCharts.laurentMonomial e a / LogCharts.laurentMonomial C.e (φ a)) = m / LogCharts.laurentMonomial e a by field_simp] at h1⟩
  · simpa [Fintype.card_sum, add_assoc] using hdeg
  · intro m hm
    obtain ⟨a', -, hu⟩ := hMonomialDivUnitMulMonomial K π R hRpt C m hm
    obtain ⟨a, rfl⟩ := hφs a'
    have h1 := isUnitMultiple_mul (isUnitMultiple_of_isUnitIn hτ0 hkR (isUnitIn_div hu (hφu a)))
      (isUnitMultiple_laurentMonomial e (fun i => isUnitMultiple_of_eq_C_mul_one_add_X (Sum.inl i) (he i)) a)
    have hc0 := laurentMonomial_ne_zero C.e (φ a)
    have he0 := laurentMonomial_ne_zero e a
    have hm0 : m / LogCharts.laurentMonomial C.e (φ a) / (LogCharts.laurentMonomial e a / LogCharts.laurentMonomial C.e (φ a)) * LogCharts.laurentMonomial e a = m := by
      field_simp
    rwa [hm0] at h1
  · rintro (i | i | i)
    · simp only [logCoordFlags, logCoords, Sum.elim_inl, if_true]
      obtain ⟨a, ha, b, hb', hab⟩ := exists_sub_eq_of_closure_eq_top hgen (Pi.single i 1)
      refine ⟨_, hMono a ha, _, hMono b hb', ?_⟩
      rw [← laurentMonomial_sub, ← hab, laurentMonomial_single]
    · simp only [logCoordFlags, logCoords, Sum.elim_inr, Sum.elim_inl, Bool.false_eq_true, if_false]
      exact hPR _ (Or.inl (Or.inr ⟨i, rfl⟩))
    · simp only [logCoordFlags, logCoords, Sum.elim_inr, Bool.false_eq_true, if_false]
      exact hPR _ (Or.inr ⟨i, rfl⟩)

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.LogCoordinateSystems
