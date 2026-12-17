import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.RestrictedFiniteSupport
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

open NNReal MvPowerSeries

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

namespace RestrictedPowerSeriesFiniteSupport

theorem isDomain (V : PerfectCompleteValuation p O) : IsDomain O := by
  have h10 : (0 : O) ≠ 1 := by
    intro h
    have := congrArg V.v h
    simp at this
  have : Nontrivial O := ⟨⟨0, 1, h10⟩⟩
  have : NoZeroDivisors O := ⟨fun {a b} h => by
    have := congrArg V.v h
    rw [map_mul, map_zero, mul_eq_zero] at this
    rcases this with h1 | h1
    · exact Or.inl (V.eq_zero _ h1)
    · exact Or.inr (V.eq_zero _ h1)⟩
  exact NoZeroDivisors.to_isDomain O

theorem exists_eq_teichmuller_mul_of_p_mul_eq (V : PerfectCompleteValuation p O) {a : O} (ha : a ≠ 0) {z m : WittVector p O}
    (h : (p : WittVector p O) * z = WittVector.teichmuller p a * m) :
    ∃ t, z = WittVector.teichmuller p a * t := by
  have := isDomain V
  have h0 := congrArg (fun x : WittVector p O => x.coeff 0) h
  simp only [WittVector.mul_coeff_zero, WittVector.coeff_p_zero, zero_mul,
    WittVector.teichmuller_coeff_zero] at h0
  have hm0 : m.coeff 0 = 0 := (mul_eq_zero.1 h0.symm).resolve_left ha
  obtain ⟨m', hm'⟩ :=
    Ideal.mem_span_singleton.1 ((WittVector.mem_span_p_iff_coeff_zero_eq_zero m).2 hm0)
  refine ⟨m', ?_⟩
  have hp : (p : WittVector p O) ≠ 0 := WittVector.p_nonzero p O
  apply mul_left_cancel₀ hp
  rw [h, hm']
  ring

theorem teichmuller_ne_zero {a : O} (ha : a ≠ 0) : WittVector.teichmuller p a ≠ 0 := by
  intro h
  apply ha
  have := congrArg (fun x : WittVector p O => x.coeff 0) h
  simpa [WittVector.teichmuller_coeff_zero] using this

theorem exists_eq_distinguishedPowerSeries_mul_of_mul_eq (V : PerfectCompleteValuation p O) {n : ℕ} {π₀ : O} (hπ : π₀ ≠ 0)
    (H u w : MvPowerSeries (Fin n) (WittVector p O))
    (h : algebraMap (WittVector p O) _ (WittVector.teichmuller p π₀) * u = distinguishedPowerSeries π₀ H * w) :
    ∃ t, u = distinguishedPowerSeries π₀ H * t := by
  have := isDomain V
  have h2 : algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O))
      (p : WittVector p O) * w =
      algebraMap (WittVector p O) _ (WittVector.teichmuller p π₀) * (u + H * w) := by
    rw [distinguishedPowerSeries] at h
    linear_combination -h
  have hex : ∀ I, ∃ t, coeff I w = WittVector.teichmuller p π₀ * t := by
    intro I
    have := congrArg (coeff I) h2
    rw [coeff_algebraMap_mul, coeff_algebraMap_mul] at this
    exact exists_eq_teichmuller_mul_of_p_mul_eq V hπ this
  let t : MvPowerSeries (Fin n) (WittVector p O) := fun I => Classical.choose (hex I)
  have hw : w = algebraMap (WittVector p O) _ (WittVector.teichmuller p π₀) * t := by
    refine MvPowerSeries.ext fun I => ?_
    rw [coeff_algebraMap_mul]
    exact Classical.choose_spec (hex I)
  refine ⟨t, ?_⟩
  have h3 : algebraMap (WittVector p O) _ (WittVector.teichmuller p π₀) * u =
      algebraMap (WittVector p O) _ (WittVector.teichmuller p π₀) * (distinguishedPowerSeries π₀ H * t) := by
    rw [h, hw]; ring
  refine MvPowerSeries.ext fun I => ?_
  have := congrArg (coeff I) h3
  rw [coeff_algebraMap_mul, coeff_algebraMap_mul] at this
  exact mul_left_cancel₀ (teichmuller_ne_zero hπ) this

noncomputable def restrictSupport {n : ℕ} (S : Set (Fin n →₀ ℕ)) (g : MvPowerSeries (Fin n) (WittVector p O)) :
    MvPowerSeries (Fin n) (WittVector p O) :=
  open Classical in fun I => if I ∈ S then coeff I g else 0

theorem coeff_restrictSupport {n : ℕ} (S : Set (Fin n →₀ ℕ)) (g : MvPowerSeries (Fin n) (WittVector p O))
    (I : Fin n →₀ ℕ) :
    coeff I (restrictSupport S g) = open Classical in if I ∈ S then coeff I g else 0 := rfl

theorem hasFiniteSupport_restrictSupport {n : ℕ} {S : Set (Fin n →₀ ℕ)} (hS : S.Finite)
    (g : MvPowerSeries (Fin n) (WittVector p O)) :
    HasFiniteSupport (restrictSupport S g) := by
  refine hS.subset fun I hI => ?_
  by_contra hc
  exact hI (by rw [coeff_restrictSupport, if_neg hc])

end RestrictedPowerSeriesFiniteSupport

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
