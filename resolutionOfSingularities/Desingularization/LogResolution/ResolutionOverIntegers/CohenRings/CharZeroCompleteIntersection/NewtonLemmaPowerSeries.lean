import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CharZeroCompleteIntersection.MapToPowerSeriesDerivatives
open MvPolynomial
universe u
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero.NewtonApproximation

def NewtonLemmaOverPowerSeries : Prop :=
  ∀ (κ : Type u) [Field κ] (m N : ℕ) (E : Type u) [CommRing E] (π : E), IsAdicComplete (Ideal.span {π}) E →
    ∀ (φ : MvPolynomialOverPowerSeries κ m N →+* E), (∀ i, π ∣ φ (tVarOverPowerSeries κ N i)) →
    ∀ (l : ℕ) (F : Fin l → MvPolynomialOverPowerSeries κ m N) (s : Fin l → Fin m ⊕ Fin N) (a n : ℕ), 2 * a < n →
      φ (jacobianDet (pderivOverPowerSeries κ m N ∘ s) F) ∣ π ^ a → (∀ i, π ^ n ∣ φ (F i)) →
      ∃ ψ : MvPolynomialOverPowerSeries κ m N →+* E, (∀ i, ψ (F i) = 0) ∧ (∀ c : κ, ψ (algebraMap κ _ c) = φ (algebraMap κ _ c)) ∧
        ∀ f, π ^ (n - a) ∣ ψ f - φ f

section
variable {κ : Type u} [Field κ] {m N : ℕ} {E : Type u} [CommRing E]

def AgreesOnFieldVarsInSpan (π : E) (φ : MvPolynomialOverPowerSeries κ m N →+* E) (ψ : MvPolynomialOverPowerSeries κ m N →+* E) : Prop :=
  (∀ i, π ∣ ψ (tVarOverPowerSeries κ N i)) ∧ ∀ c : κ, ψ (algebraMap κ _ c) = φ (algebraMap κ _ c)

theorem pow_dvd_sub_of_sub_mem_tIdealOverPowerSeries_pow {π : E} (ψ : MvPolynomialOverPowerSeries κ m N →+* E) (h : ∀ i, π ∣ ψ (tVarOverPowerSeries κ N i)) (n : ℕ) {x y : MvPolynomialOverPowerSeries κ m N}
    (hx : x - y ∈ tIdealOverPowerSeries κ m N ^ n) : π ^ n ∣ ψ x - ψ y := by
  have := pow_dvd_of_mem_span_pow (tVarOverPowerSeries κ N) ψ π h n hx
  rwa [map_sub] at this

theorem admitsFirstOrderMoves_agreesOnFieldVarsInSpan {π : E} (hπ : IsAdicComplete (Ideal.span {π}) E) (φ : MvPolynomialOverPowerSeries κ m N →+* E) {l : ℕ} (s : Fin l → Fin m ⊕ Fin N) :
    AdmitsFirstOrderMoves π (AgreesOnFieldVarsInSpan π φ) (pderivOverPowerSeries κ m N ∘ s) := by
  rintro ψ ⟨ht, hc⟩ a ha y
  haveI := hπ
  have hg : ∀ i, substPolynomial (ψ.comp (mapToPowerSeries κ m N)) (fun k => ψ (mapToPowerSeries κ m N (varOverPolynomial κ m N k)) + π ^ a *
      ∑ j, y j * ψ (mapToPowerSeries κ m N ((pderivOverPolynomial κ m N (s j)).1 (varOverPolynomial κ m N k)))) (tVarOverPolynomial κ N i) ∈ Ideal.span {π} := fun i => by
    have e : tVarOverPolynomial κ N i = varOverPolynomial κ m N (Sum.inl i) := rfl
    rw [e, substPolynomial_var, Ideal.mem_span_singleton]
    refine dvd_add ?_ (dvd_mul_of_dvd_left (dvd_pow_self π (by omega)) _)
    rw [← e, mapToPowerSeries_tVarOverPolynomial]; exact ht i
  obtain ⟨G, hG⟩ := exists_mvPolynomialOverPowerSeries_lift (Ideal.span {π}) _ hg
  have hGt : ∀ i, π ∣ G (tVarOverPowerSeries κ N i) := fun i => by rw [← mapToPowerSeries_tVarOverPolynomial, hG]; exact Ideal.mem_span_singleton.1 (hg i)
  refine ⟨G, ⟨hGt, fun c => ?_⟩, fun f => ?_⟩
  · rw [← mapToPowerSeries_algebraMap, hG, substPolynomial_algebraMap, RingHom.comp_apply, mapToPowerSeries_algebraMap]; exact hc c
  · obtain ⟨r, hr⟩ := exists_sub_mapToPowerSeries_mem_pow (2 * a) f
    have h1 := pow_dvd_sub_of_sub_mem_tIdealOverPowerSeries_pow G hGt (2 * a) hr
    have h2 := pow_dvd_sub_of_sub_mem_tIdealOverPowerSeries_pow ψ ht (2 * a) hr
    have h3 := pow_two_mul_dvd_substPolynomial_sub π (ψ.comp (mapToPowerSeries κ m N)) (pderivOverPolynomial κ m N ∘ s) (fun j c => pderivOverPolynomial_algebraMap (s j) c) a y r
    have e3 : ∀ j, ψ (mapToPowerSeries κ m N ((pderivOverPolynomial κ m N (s j)).1 r)) = ψ ((pderivOverPowerSeries κ m N (s j)).1 (mapToPowerSeries κ m N r)) := fun j =>
      congrArg ψ (congrFun (mapToPowerSeries_comp_pderivOverPolynomial (s j)) r)
    simp only [RingHom.comp_apply, Function.comp_apply, e3] at h3
    rw [← hG r] at h3
    have h4 : ∀ j, π ^ a ∣ ψ ((pderivOverPowerSeries κ m N (s j)).1 f) - ψ ((pderivOverPowerSeries κ m N (s j)).1 (mapToPowerSeries κ m N r)) := fun j => by
      obtain ⟨b, hb⟩ : ∃ b, 2 * a = (a + b) + 1 := ⟨a - 1, by omega⟩
      have := apply_mem_pow_of_mem_pow_succ (pderivOverPowerSeries κ m N (s j)) _ (a + b) (hb ▸ hr)
      rw [map_sub] at this
      exact (pow_dvd_pow π (by omega)).trans (pow_dvd_sub_of_sub_mem_tIdealOverPowerSeries_pow ψ ht (a + b) this)
    have h5 : π ^ (2 * a) ∣ π ^ a * ∑ j, y j * ψ ((pderivOverPowerSeries κ m N (s j)).1 f) -
        π ^ a * ∑ j, y j * ψ ((pderivOverPowerSeries κ m N (s j)).1 (mapToPowerSeries κ m N r)) := by
      rw [← mul_sub, ← Finset.sum_sub_distrib, two_mul, pow_add]
      exact mul_dvd_mul_left _ (Finset.dvd_sum fun j _ => by rw [← mul_sub]; exact (h4 j).mul_left _)
    have := dvd_sub (dvd_add (dvd_sub h1 h2) h3) h5
    convert this using 1
    simp only [Function.comp_apply]; ring

theorem isClosedUnderAdicLimits_agreesOnFieldVarsInSpan {π : E} (hπ : IsAdicComplete (Ideal.span {π}) E) (φ : MvPolynomialOverPowerSeries κ m N →+* E) : IsClosedUnderAdicLimits π (AgreesOnFieldVarsInSpan π φ) := by
  intro Ψ s hs h
  refine ⟨fun i => ?_, fun c => ?_⟩
  · have := dvd_add (by simpa using h 1 (tVarOverPowerSeries κ N i)) ((hs 1).1 i)
    simpa using this
  · exact sub_eq_zero.1 (eq_zero_of_forall_pow_dvd hπ fun k => by have := h k (algebraMap κ _ c); rwa [(hs k).2 c] at this)

theorem newtonLemmaOverPowerSeries : NewtonLemmaOverPowerSeries.{u} := by
  intro κ _ m N E _ π hπ φ hφ l F s a n han hj hF
  obtain ⟨ψ, hS, h0, h1⟩ := exists_common_zero_of_jacobianDet_dvd hπ F (pderivOverPowerSeries κ m N ∘ s) (admitsFirstOrderMoves_agreesOnFieldVarsInSpan hπ φ s) (isClosedUnderAdicLimits_agreesOnFieldVarsInSpan hπ φ) φ ⟨hφ, fun _ => rfl⟩ a n han hj hF
  exact ⟨ψ, h0, hS.2, h1⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero.NewtonApproximation
