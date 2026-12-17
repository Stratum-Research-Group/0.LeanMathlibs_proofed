import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.LogCoordinateSystem
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.SeparableLogCoordinates
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolytopeMonoidSaturation.PolytopeMonoid
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolytopeMonoidSaturation.MonomialTerm
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.LogCoordinateSystems
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem isUnitIn_div {R : Subalgebra vk.integer K} {u v : K} (hu : IsUnitIn R u) (hv : IsUnitIn R v) : IsUnitIn R (u / v) := by
  refine ⟨?_, div_ne_zero hu.2.1 hv.2.1, ?_⟩
  · rw [div_eq_mul_inv]; exact Subalgebra.mul_mem _ hu.1 hv.2.2
  · rw [inv_div, div_eq_mul_inv]; exact Subalgebra.mul_mem _ hv.1 hu.2.2

theorem scalesByUnit_algebraMap {σ : Type} {S : Subalgebra vk.integer K} (τ : PowerSeriesHom vk K σ) (b : k) :
    ScalesByUnit (S : Set K) τ (algebraMap k K b) := by
  obtain ⟨u, hu1, hu2, h1⟩ := scalesByUnit_one (S := S) τ
  have : u = 1 := by simpa using h1.symm
  subst this
  exact ⟨1, hu1, hu2, by rw [AlgHom.commutes, MvPowerSeries.algebraMap_apply, mul_one]⟩

theorem monomialTerm_mem_monomials (π : IdealSheaf vk K) (R : Subalgebra vk.integer K) {r : ℕ} (e : Fin r → Kˣ)
    (Q : Set (k × (Fin r → ℤ))) (a₀ : k × (Fin r → ℤ)) (hQR : ∀ q ∈ Q, monomialTerm e q ∈ R) (hπ : π R ⊆ R)
    (hb : ∀ q ∈ Q, q.1 ≠ 0 → ∃ n : ℕ, (a₀.1 ^ n / q.1, n • a₀.2 - q.2) ∈ Q)
    (hrad : radical R (π R) = radical R {monomialTerm e a₀}) :
    ∀ q ∈ Q, q.1 ≠ 0 → monomialTerm e q ∈ monomials π R := by
  intro q hq hq0
  have hne := PolytopeMonoids.monomialTerm_ne_zero (K := K) e hq0
  refine ⟨hQR q hq, hne, ?_⟩
  intro f hf
  have h1 : f ∈ radical R (π R) := ⟨hπ hf, 1, by rw [pow_one]; exact Submodule.subset_span hf⟩
  rw [hrad] at h1
  obtain ⟨hfR, m, hm⟩ := h1
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hm
  obtain ⟨n, hn⟩ := hb q hq hq0
  have ht : monomialTerm e (a₀.1 ^ n / q.1, n • a₀.2 - q.2) = monomialTerm e a₀ ^ n / monomialTerm e q := by
    rw [← PolytopeMonoids.monomialTerm_pow]; exact PolytopeMonoids.monomialTerm_div e (a₀.1 ^ n, n • a₀.2) q
  refine ⟨hfR, m * n, Submodule.mem_span_singleton.2
    ⟨⟨(c : K) ^ n * monomialTerm e (a₀.1 ^ n / q.1, n • a₀.2 - q.2),
      Subalgebra.mul_mem _ (Subalgebra.pow_mem _ c.2 _) (hQR _ hn)⟩, ?_⟩⟩
  rw [pow_mul, ← hc, Subalgebra.smul_def, Subalgebra.smul_def]
  show (c : K) ^ n * monomialTerm e (a₀.1 ^ n / q.1, n • a₀.2 - q.2) * monomialTerm e q = ((c : K) * monomialTerm e a₀) ^ n
  rw [ht, mul_assoc, div_mul_cancel₀ _ hne, mul_pow]

theorem exists_mapsCoeffsInto_isLogCoordSystem_of_isLogChart (hLogChartTaylorExistsUnique : LogCharts.LogChartTaylorExistsUnique vk) (hCG : LogCharts.PointsOfLogChartGood vk) (hTP : LogCharts.TaylorMapExistsUnique vk) (hMonomialEqUnitMulTerm : LogCharts.MonomialEqUnitMulTerm vk)
    (hB : SpecLocalizationProperties vk) (hK : CoeffPreservationProperties vk) (π : IdealSheaf vk K) (A : Subalgebra vk.integer K) {r c d : ℕ} (e : Fin r → Kˣ)
    (Q : Set (k × (Fin r → ℤ))) (y : Fin c → K) (W : Fin d → K) (a₀ : k × (Fin r → ℤ))
    (hL : LogCharts.IsLogChart π A e Q y W a₀) :
    ∃ τ₀ : PowerSeriesHom vk K (Fin r ⊕ Fin c ⊕ Fin d), MapsCoeffsInto τ₀ (A : Set K) ∧
      ∀ R ∈ spec A, π R ⊆ R → IsLogCoordSystem π R (logCoords e y W) (logCoordIsMonomial r c d) τ₀ := by
  obtain ⟨hA, ⟨mm, t, -, hQt⟩, ⟨h, het⟩, -, -, -, hb, hrad⟩ := id hL
  obtain ⟨τ, ⟨hτ0, he, hy, hW⟩, hkeep⟩ := (hLogChartTaylorExistsUnique K π A r c d e Q y W a₀ hL).1 1
  have hkA : MapsCoeffsInto τ (A : Set K) := hkeep (one_mem A)
  refine ⟨τ, hkA, fun R hR hπ => ?_⟩
  have hRpt : IsPoint R := ⟨A, hA, hR⟩
  have hloc : IsLocalizationOf A R := (hB.spec_iff.1 hR).2
  have hkR : MapsCoeffsInto τ (R : Set K) := hK.kloc τ hτ0 hkA hloc
  have hPR : ∀ f ∈ LogCharts.monoidTermAlgebra (vk := vk) e Q y W, f ∈ R := fun f hf => hloc.1 (h hf)
  obtain ⟨C, φ, hφs, -, -, -, -, hφu, hrep⟩ := hCG K π A r c d e Q y W a₀ hL R hR
  obtain ⟨τ', hτ'0, hT', -⟩ := (hTP K π R hRpt C).1 1
  obtain ⟨cc, hcc, -⟩ := hrep τ τ' ⟨hτ0, he, hy, hW⟩ ⟨hτ'0, hT'.1, hT'.2.1, hT'.2.2⟩
  have hQR : ∀ q ∈ Q, monomialTerm e q ∈ R := fun q hq =>
    hPR _ (Algebra.subset_adjoin (Or.inl (Or.inl ⟨q, hq, rfl⟩)))
  have hMono := monomialTerm_mem_monomials π R e Q a₀ hQR hπ hb (hrad R hR)
  refine ⟨hτ0, (isTranslationBy_logCoords_iff e y W τ).2 ⟨he, hy, hW⟩, isSeparablyGenerated_logCoords_of_isEtaleInclusion hB e Q y W A hA h het, ?_, hkR, ?_, ?_⟩
  · obtain ⟨-, hh, -⟩ := hcc
    rw [C.dim, Fintype.card_congr hh]
    simp [Fintype.card_sum, add_assoc]
  · intro m hm
    obtain ⟨q', -, hq'0, hu⟩ := hMonomialEqUnitMulTerm K π R hRpt C m hm
    obtain ⟨a, ha⟩ := hφs q'.2
    obtain ⟨b, hb0, hub⟩ := hφu a
    have h1 := scalesByUnit_mul (scalesByUnit_of_isUnitIn hτ0 hkR (isUnitIn_div hu hub))
      (scalesByUnit_mul (scalesByUnit_algebraMap τ (q'.1 / b)) (scalesByUnit_laurentMonomial e (fun i => scalesByUnit_of_eq_C_mul_one_add_X (Sum.inl i) (he i)) a))
    have hm0 : m / monomialTerm C.e q' / (LogCharts.laurentMonomial e a / monomialTerm C.e (b, φ a)) * (algebraMap k K (q'.1 / b) * LogCharts.laurentMonomial e a) = m := by
      have e1 : monomialTerm C.e q' = algebraMap k K q'.1 * LogCharts.laurentMonomial C.e (φ a) := by rw [ha]; rfl
      have e2 : monomialTerm C.e (b, φ a) = algebraMap k K b * LogCharts.laurentMonomial C.e (φ a) := rfl
      have hc0 := laurentMonomial_ne_zero C.e (φ a)
      have he0 := laurentMonomial_ne_zero e a
      have hqK : algebraMap k K q'.1 ≠ 0 := (map_ne_zero _).2 hq'0
      have hbK : algebraMap k K b ≠ 0 := (map_ne_zero _).2 hb0
      rw [e1, e2, map_div₀]
      field_simp
    rwa [hm0] at h1
  · rintro (i | i | i)
    · simp only [logCoordIsMonomial, logCoords, Sum.elim_inl, if_true]
      obtain ⟨b, hb0, hb1, hbq⟩ := PolytopeMonoids.exists_integral_mul_mem_polytopeMonoid (vk := vk) t ((1 : k), (Pi.single i 1 : Fin r → ℤ))
      have hq1 : (b * 1, (Pi.single i 1 : Fin r → ℤ)) ∈ Q := by rw [hQt]; exact hbq
      have hq2 : (b, (0 : Fin r → ℤ)) ∈ Q := by rw [hQt]; exact PolytopeMonoids.const_mem_polytopeMonoid hb1
      refine ⟨_, hMono _ hq1 (by rw [mul_one]; exact hb0), _, hMono _ hq2 hb0, ?_⟩
      have hbK : algebraMap k K b ≠ 0 := (map_ne_zero _).2 hb0
      have h0 : LogCharts.laurentMonomial e (0 : Fin r → ℤ) = 1 := by simp [laurentMonomial_eq_prod]
      show (e i : K) = algebraMap k K (b * 1) * LogCharts.laurentMonomial e (Pi.single i 1) / (algebraMap k K b * LogCharts.laurentMonomial e 0)
      rw [laurentMonomial_single, h0, mul_one, mul_one, mul_div_cancel_left₀ _ hbK]
    · simp only [logCoordIsMonomial, logCoords, Sum.elim_inr, Sum.elim_inl, Bool.false_eq_true, if_false]
      exact hPR _ (Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩)))
    · simp only [logCoordIsMonomial, logCoords, Sum.elim_inr, Bool.false_eq_true, if_false]
      exact hPR _ (Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩))

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.LogCoordinateSystems
