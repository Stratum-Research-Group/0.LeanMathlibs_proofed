import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.NewtonLimit
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.NewtonApproximation

open NNReal MvPowerSeries

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

noncomputable def constantCoeffAlgHom (n : ℕ) : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O :=
  { (constantCoeff : MvPowerSeries (Fin n) (WittVector p O) →+* WittVector p O) with
    commutes' := fun a => by simp [← MvPowerSeries.c_eq_algebraMap] }

theorem constantCoeffAlgHom_apply (n : ℕ) (f : MvPowerSeries (Fin n) (WittVector p O)) :
    constantCoeffAlgHom n f = constantCoeff f := rfl

theorem isOpenUnitBallPoint_constantCoeffAlgHom (V : PerfectCompleteValuation p O) (n : ℕ) : IsOpenUnitBallPoint V (0 : Fin n → O) (constantCoeffAlgHom n) := by
  refine ⟨fun i => ?_, fun i => ?_⟩
  · simp
  · rw [constantCoeffAlgHom_apply]; simp

theorem map_distinguishedPowerSeries {n : ℕ} (ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O)
    (π₀ : O) (h : MvPowerSeries (Fin n) (WittVector p O)) :
    ψ (distinguishedPowerSeries π₀ h) = (p : WittVector p O) - WittVector.teichmuller p π₀ * ψ h := by
  simp [distinguishedPowerSeries, map_sub, map_mul, AlgHom.commutes]

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.NewtonApproximation

namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

open NNReal MvPowerSeries Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.NewtonApproximation

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem existsBallPointOfDistLtJacobianSq_of_sharpSurjective (V : PerfectCompleteValuation p O) (n : ℕ) (hS : SharpSurjectiveOfAlgClosed V) (hE : ExistsBallPoint V n)
    (hN : UntiltNormIsValuation V) (h12 : UntiltNormSymmUltrametric V) (hB : UntiltDistLeMulRadius V n) (hD : IsDistinguishedSubTeichmuller V) (hDU : IsUnitOfDistinguishedDvd V)
    (hA : WittIsAdicComplete V) : ExistsBallPointOfDistLtJacobianSq V n := by
  classical
  intro hAC π₀ π₀' h h' u E hπ hπ' hE0 hu hsub ε ψ hψ hr
  have hSO := hS hAC
  obtain ⟨ξ, hξdef⟩ : ∃ ξ : WittVector p O, ξ = ψ (distinguishedPowerSeries π₀ h) := ⟨_, rfl⟩
  obtain ⟨ξ₀, hξ₀def⟩ : ∃ ξ₀ : WittVector p O, ξ₀ = constantCoeff (distinguishedPowerSeries π₀ h) := ⟨_, rfl⟩
  obtain ⟨m, hmdef⟩ : ∃ m : ℝ≥0, m = untiltNorm V ξ₀ (jacobianDet E) := ⟨_, rfl⟩
  obtain ⟨r, hrdef⟩ : ∃ r : ℝ≥0, r = ballRadius V ε := ⟨_, rfl⟩
  rw [← hξdef, ← hξ₀def, ← hmdef, ← hrdef]
  rw [← hξ₀def, ← hmdef, ← hrdef] at hr
  have hξ : IsDistinguished V ξ := by rw [hξdef, map_distinguishedPowerSeries]; exact hD π₀ _ hπ
  have hξ₀ : IsDistinguished V ξ₀ := by rw [hξ₀def, ← constantCoeffAlgHom_apply, map_distinguishedPowerSeries]; exact hD π₀ _ hπ
  have hd : untiltNorm V ξ ξ₀ ≤ V.v π₀ * r := by
    rw [hξdef, hξ₀def, hrdef]; exact hB π₀ h ε ψ (constantCoeffAlgHom n) hπ hψ (isOpenUnitBallPoint_constantCoeffAlgHom V n)
  have hm1 : m ≤ 1 := by rw [hmdef]; exact untiltNorm_le_one hN hξ₀ _
  have hmm : m ^ 2 ≤ m := by rw [sq]; exact mul_le_of_le_one_left zero_le hm1
  have hm0 : 0 < m := by
    rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ m) with h0 | h0
    · rw [← h0] at hr; exact absurd hr (by simp)
    · exact h0
  have hdm : untiltNorm V ξ ξ₀ < m :=
    lt_of_le_of_lt (hd.trans (mul_le_of_le_one_left zero_le (V.le_one π₀)))
      (lt_of_lt_of_le hr hmm)
  obtain ⟨hsym, hle⟩ := h12 ξ ξ₀ hξ hξ₀
  obtain ⟨-, hle'⟩ := h12 ξ₀ ξ hξ₀ hξ
  have hmξ : untiltNorm V ξ (jacobianDet E) = m := by
    apply le_antisymm
    · refine (hle _).trans (max_le hmdef.ge ?_); rw [hsym]; exact hdm.le
    · by_contra hlt
      push Not at hlt
      have := hle' (jacobianDet E)
      rw [← hmdef] at this
      rcases le_max_iff.1 this with h1 | h1
      · exact absurd h1 (not_le.2 hlt)
      · exact absurd h1 (not_le.2 hdm)
  have hεr : ∀ i, V.v (ε i) ≤ r := fun i => by
    rw [hrdef]; exact Finset.le_sup (f := fun i => V.v (ε i)) (Finset.mem_univ i)
  obtain ⟨ε', ψ', hψ', hv', hres⟩ := exists_isOpenUnitBallPoint_sub_mem_span_of_lt_sq hN hA hξ hSO hE E hE0 hmξ hm1 hr ε hεr
  have hres' : ∀ i, ψ' (E i) - WittVector.teichmuller p (ε i) ∈ Ideal.span {ξ} := fun i => by
    have := (Ideal.span {ξ}).neg_mem (hres i); convert this using 1; ring
  refine ⟨ε', ψ', hψ', ?_, ?_, hres'⟩
  · have : ballRadius V ε' ≤ r / m := Finset.sup_le fun k _ => hv' k
    calc ballRadius V ε' * m ≤ r / m * m := mul_le_mul_left this m
      _ = r := div_mul_cancel₀ r hm0.ne'
  · have hsubst : HasSubst E :=
      ⟨fun i => by rw [hE0 i]; exact IsNilpotent.zero, fun d => Set.toFinite _⟩
    let φ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O :=
      ψ'.comp (substAlgHom (R := WittVector p O) hsubst)
    have hφX : ∀ i, φ (X i) = ψ' (E i) := fun i => by
      simp only [φ, AlgHom.comp_apply, substAlgHom_X]
    have hr1 : r < 1 := lt_of_lt_of_le hr (hmm.trans hm1)
    have hag := sub_mem_span_of_sub_X_mem_span hN hξ φ ψ (s := r) hr1
      (fun i => by
        rw [hφX, untiltNorm_eq_of_sub_mem_span hN hξ (hres' i), untiltNorm_teichmuller hN hξ]; exact hεr i)
      (fun i => by rw [hψ.2 i, untiltNorm_teichmuller hN hξ]; exact hεr i)
      (fun i => by rw [hφX, hψ.2 i]; exact hres' i) (distinguishedPowerSeries π₀ h)
    have hφΦ : φ (distinguishedPowerSeries π₀ h) = ψ' u * ψ' (distinguishedPowerSeries π₀' h') := by
      simp only [φ, AlgHom.comp_apply, coe_substAlgHom]; rw [hsub, map_mul]
    have hmem : ψ' (distinguishedPowerSeries π₀' h') ∈ Ideal.span {ξ} := by
      have h2 : ψ' u * ψ' (distinguishedPowerSeries π₀' h') ∈ Ideal.span {ξ} := by
        rw [← hφΦ]
        have := Ideal.add_mem _ hag (Ideal.mem_span_singleton_self ξ)
        rw [← hξdef, sub_add_cancel] at this
        exact this
      obtain ⟨v', hv''⟩ := (hu.map ψ').exists_left_inv
      have := Ideal.mul_mem_left _ v' h2
      rwa [← mul_assoc, hv'', one_mul] at this
    obtain ⟨c', hc'⟩ := Ideal.mem_span_singleton'.1 hmem
    have hξW : IsDistinguished V (ψ' (distinguishedPowerSeries π₀' h')) := by rw [map_distinguishedPowerSeries]; exact hD π₀' _ hπ'
    have hunit := hDU ξ (ψ' (distinguishedPowerSeries π₀' h')) c' hξ hξW (by rw [← hc', mul_comm])
    rw [← hc', mul_comm, Ideal.span_singleton_mul_right_unit hunit]

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
