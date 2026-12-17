import Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.ChartEvaluation
import Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.KillingVariables
namespace Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.CoordinateIdeals
section

open MvPolynomial IsLocalRing

universe u

variable {R : Type u} [CommRing R] {m : ℕ} (z : Fin m → R) (n : ℕ) (i : Fin m) {k : ℕ} (ρ : Fin k → Fin m)

def _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.coordinateIdeal (E : Set (Fin m)) : Ideal R := Ideal.span (z '' ({j | j.val < n} ∪ {j | j ∈ E ∧ n ≤ j.val}))

def _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.variableIndices (E : Set (Fin m)) : Set (Fin k) := {l | ρ l ∈ E}

noncomputable def _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.polynomialCoordinateIdeal (E : Set (Fin m)) : Ideal (MvPolynomial (Fin k) R) :=
  Ideal.map (C : R →+* MvPolynomial (Fin k) R) (_root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.coordinateIdeal z n E) ⊔ Ideal.span (X '' _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.variableIndices ρ E)

variable {ρ}
variable (hρn : ∀ l, (ρ l).val < n) (hρne : ∀ l, ρ l ≠ i)
  (hρs : ∀ j : Fin m, j.val < n → j ≠ i → ∃ l, ρ l = j)

include hρs in
theorem _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.span_chartCoordinates_eq_map (E : Set (Fin m)) (hiE : i ∈ E) :
    Ideal.span (_root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.chartCoordinate z n i '' E) = Ideal.map (_root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.chartEvaluation z n i ρ) (_root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.polynomialCoordinateIdeal z n ρ E) := by
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨j, hj, rfl⟩
    by_cases h : j.val < n ∧ j ≠ i
    · obtain ⟨l, hl⟩ := hρs j h.1 h.2
      have : _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.chartCoordinate z n i j = _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.chartEvaluation z n i ρ (X l) := by simp [_root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.chartEvaluation, hl]
      rw [this]
      exact Ideal.mem_map_of_mem _ (Ideal.mem_sup_right (Ideal.subset_span ⟨l, by simp [_root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.variableIndices, hl, hj], rfl⟩))
    · have : _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.chartCoordinate z n i j = _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.chartEvaluation z n i ρ (C (z j)) := by rw [_root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.chartCoordinate_of_not_lt z n i h, _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.chartEvaluation, aeval_C]
      rw [this]
      refine Ideal.mem_map_of_mem _ (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨j, ?_, rfl⟩)))
      by_cases hjn : j.val < n
      · exact Or.inl hjn
      · exact Or.inr ⟨hj, by omega⟩
  · rw [Ideal.map_le_iff_le_comap]
    apply sup_le
    · rw [Ideal.map_le_iff_le_comap, _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.coordinateIdeal, Ideal.span_le]
      rintro _ ⟨j, hj, rfl⟩
      rw [SetLike.mem_coe, Ideal.mem_comap, Ideal.mem_comap, _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.chartEvaluation, aeval_C]
      rcases hj with hjn | ⟨hjE, hjn⟩
      · by_cases hji : j = i
        · subst hji
          rw [← _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.chartCoordinate_self]
          exact Ideal.subset_span ⟨j, hiE, rfl⟩
        · rw [_root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.algebraMap_eq_chartCoordinate_mul z n i ⟨hjn, hji⟩]
          exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, hiE, rfl⟩)
      · rw [← _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.chartCoordinate_of_not_lt z n i (fun h => by omega)]
        exact Ideal.subset_span ⟨j, hjE, rfl⟩
    · rw [Ideal.span_le]
      rintro _ ⟨l, hl, rfl⟩
      rw [SetLike.mem_coe, Ideal.mem_comap]
      simp only [_root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.chartEvaluation, aeval_X]
      exact Ideal.subset_span ⟨ρ l, hl, rfl⟩

variable [IsLocalRing R] [IsNoetherianRing R]
variable {z}
variable (hz : Ideal.span (Set.range z) = maximalIdeal R) (hdim : ringKrullDim R = m) (hi : i.val < n)
  (hρi : Function.Injective ρ)

include hρn hρne hρs hz hdim hi hρi in
theorem _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.ker_chartEvaluation_le (E : Set (Fin m)) : RingHom.ker (_root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.chartEvaluation z n i ρ) ≤ _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.polynomialCoordinateIdeal z n ρ E := by
  intro f hf
  have := _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.mem_map_C_of_chartEvaluation_eq_zero n i hρn hρne hρs hz hdim hi f hρi hf
  refine Ideal.mem_sup_left (Ideal.map_mono (Ideal.span_mono (Set.image_mono ?_)) this)
  exact Set.subset_union_left

include hρn hρne hρs hz hdim hi hρi in
theorem _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.comap_span_chartCoordinates (E : Set (Fin m)) (hiE : i ∈ E) :
    Ideal.comap (_root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.chartEvaluation z n i ρ) (Ideal.span (_root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.chartCoordinate z n i '' E)) = _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.polynomialCoordinateIdeal z n ρ E := by
  rw [_root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.span_chartCoordinates_eq_map z n i hρs E hiE, Ideal.comap_map_of_surjective _ (_root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.chartEvaluation_surjective z n i hρn hρne hρs)]
  refine sup_eq_left.2 ?_
  rw [← RingHom.ker_eq_comap_bot]
  exact _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.ker_chartEvaluation_le n i hρn hρne hρs hz hdim hi hρi E

include hz hdim in
theorem _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.isPrime_polynomialCoordinateIdeal (E : Set (Fin m)) : (_root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.polynomialCoordinateIdeal z n ρ E).IsPrime := by
  classical
  have : (_root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.coordinateIdeal z n E).IsPrime := _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.isPrime_span_coordinates hz hdim _
  exact _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.isPrime_map_C_sup_span_X (_root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.variableIndices ρ E) (_root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.coordinateIdeal z n E)

include hρn hρne hρs hz hdim hi hρi in
theorem _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.isPrime_span_chartCoordinates (E : Set (Fin m)) (hiE : i ∈ E) : (Ideal.span (_root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.chartCoordinate z n i '' E)).IsPrime := by
  rw [_root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.span_chartCoordinates_eq_map z n i hρs E hiE]
  have := _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.isPrime_polynomialCoordinateIdeal n hz hdim (ρ := ρ) E
  exact Ideal.map_isPrime_of_surjective (_root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.chartEvaluation_surjective z n i hρn hρne hρs)
    (_root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.ker_chartEvaluation_le n i hρn hρne hρs hz hdim hi hρi E)

include hρn hρne hρs hz hdim hi hρi in
theorem _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.chartCoordinate_notMem_span (E : Set (Fin m)) (hiE : i ∈ E) (j : Fin m) (hj : j ∉ E) :
    _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.chartCoordinate z n i j ∉ Ideal.span (_root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.chartCoordinate z n i '' E) := by
  classical
  intro h
  have hc : ∀ f, _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.chartEvaluation z n i ρ f = _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.chartCoordinate z n i j → f ∈ _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.polynomialCoordinateIdeal z n ρ E := fun f hf => by
    rw [← _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.comap_span_chartCoordinates n i hρn hρne hρs hz hdim hi hρi E hiE, Ideal.mem_comap, hf]; exact h
  have hK : _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.polynomialCoordinateIdeal z n ρ E = RingHom.ker (_root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.reduceAndKillVariables (_root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.variableIndices ρ E) (_root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.coordinateIdeal z n E)) := (_root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.ker_reduceAndKillVariables _ _).symm
  have : (_root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.coordinateIdeal z n E).IsPrime := _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.isPrime_span_coordinates hz hdim _
  have : Nontrivial (R ⧸ _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.coordinateIdeal z n E) := Ideal.Quotient.nontrivial_iff.2 this.ne_top
  by_cases hjn : j.val < n ∧ j ≠ i
  · obtain ⟨l, hl⟩ := hρs j hjn.1 hjn.2
    have h1 := hc (X l) (by simp [_root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.chartEvaluation, hl])
    rw [hK, RingHom.mem_ker] at h1
    have hlT : l ∉ _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.variableIndices ρ E := by simpa [_root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.variableIndices, hl] using hj
    simp only [_root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.reduceAndKillVariables, RingHom.coe_comp, Function.comp_apply, MvPolynomial.map_X, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.killVariables_X_of_not_mem _ _ hlT] at h1
    exact MvPolynomial.X_ne_zero _ h1
  · have h1 := hc (C (z j)) (by rw [_root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.chartCoordinate_of_not_lt z n i hjn, _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.chartEvaluation, aeval_C])
    rw [hK, RingHom.mem_ker] at h1
    simp only [_root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.reduceAndKillVariables, RingHom.coe_comp, Function.comp_apply, MvPolynomial.map_C, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.killVariables, aeval_C, MvPolynomial.algebraMap_eq, MvPolynomial.C_eq_zero,
      Ideal.Quotient.eq_zero_iff_mem] at h1
    refine _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.coordinate_notMem_span hz hdim _ j ?_ h1
    rintro (h2 | ⟨h2, -⟩)
    · have : j = i := by by_contra h3; exact hjn ⟨h2, h3⟩
      exact hj (this ▸ hiE)
    · exact hj h2

include hρn hρne hρs hz hdim hi hρi in
theorem _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.isRegularRing_quotient_span_chartCoordinates (E : Set (Fin m)) (hiE : i ∈ E) (hall : ∀ j : Fin m, n ≤ j.val → j ∈ E) :
    IsRegularRing (_root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.blowupChartRing z n i ⧸ Ideal.span (_root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.chartCoordinate z n i '' E)) := by
  classical
  have haE : _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.coordinateIdeal z n E = maximalIdeal R := by
    rw [_root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.coordinateIdeal, ← hz, ← Set.image_univ]
    congr 2
    ext j
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    by_cases hjn : j.val < n
    · exact Or.inl hjn
    · exact Or.inr ⟨hall j (by omega), by omega⟩
  have : (_root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.coordinateIdeal z n E).IsMaximal := by rw [haE]; exact maximalIdeal.isMaximal R
  let _ := Ideal.Quotient.field (_root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.coordinateIdeal z n E)
  have hreg : IsRegularRing (MvPolynomial {l // l ∉ _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.variableIndices ρ E} (R ⧸ _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.coordinateIdeal z n E)) := inferInstance
  set P := Ideal.span (_root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.chartCoordinate z n i '' E)
  let ψ : MvPolynomial (Fin k) R →+* _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.blowupChartRing z n i ⧸ P := (Ideal.Quotient.mk P).comp (_root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.chartEvaluation z n i ρ).toRingHom
  have hψ : Function.Surjective ψ :=
    Ideal.Quotient.mk_surjective.comp (_root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.chartEvaluation_surjective z n i hρn hρne hρs)
  have hker : RingHom.ker ψ = RingHom.ker (_root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.reduceAndKillVariables (_root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.variableIndices ρ E) (_root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.coordinateIdeal z n E)) := by
    rw [_root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.ker_reduceAndKillVariables, ← _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.polynomialCoordinateIdeal, ← _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.comap_span_chartCoordinates n i hρn hρne hρs hz hdim hi hρi E hiE, ← RingHom.comap_ker,
      Ideal.mk_ker]
    rfl
  let e1 := RingHom.quotientKerEquivOfSurjective hψ
  let e2 := RingHom.quotientKerEquivOfSurjective (_root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.reduceAndKillVariables_surjective (_root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.variableIndices ρ E) (_root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.coordinateIdeal z n E))
  let e0 := Ideal.quotEquivOfEq hker
  exact IsRegularRing.of_ringEquiv (e2.symm.trans (e0.symm.trans e1))

end

end Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.CoordinateIdeals
