import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.SaturationExtension
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
universe u
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.UnitMonomialProducts
open IsLocalRing

theorem isUnit_add_of_mem_maximalIdeal {A : Type u} [CommRing A] [IsLocalRing A] {ε m : A} (hε : IsUnit ε)
    (hm : m ∈ maximalIdeal A) : IsUnit (ε + m) := by
  by_contra h
  have h1 : ε + m ∈ maximalIdeal A := (mem_maximalIdeal _).2 h
  have h2 : ε ∈ maximalIdeal A := by simpa using (maximalIdeal A).sub_mem h1 hm
  exact ((mem_maximalIdeal _).1 h2) hε

theorem prod_pow_pow_eq_mul_prod_pow_sub {A : Type u} [CommRing A] {r : ℕ} (x : Fin r → A) (γ β : Fin r → ℕ) (c : ℕ)
    (h : ∀ l, β l ≤ c * γ l) :
    (∏ l, x l ^ γ l) ^ c = (∏ l, x l ^ β l) * ∏ l, x l ^ (c * γ l - β l) := by
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [← pow_mul, ← pow_add, mul_comm (γ l) c, Nat.add_sub_cancel' (h l)]

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.UnitMonomialProducts

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
open IsLocalRing Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.UnitMonomialProducts

theorem monomialFormsLift : MonomialFormsLift.{u} := by
  intro A _ _ u g π₀ r m x y fs γ α b c ε ε' a a' εf af hu hc hε hε' hεf hα hb hg hπ hf
  have hm : g ^ (c - 1) * u * a ∈ maximalIdeal A :=
    Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ hu)
  have hU : IsUnit (1 - g ^ (c - 1) * u * a) := by
    simpa [sub_eq_add_neg] using isUnit_add_of_mem_maximalIdeal isUnit_one ((Ideal.neg_mem_iff _).2 hm)
  obtain ⟨v, hv⟩ := hU
  have hg' : g * (1 - g ^ (c - 1) * u * a) = ε * ∏ l, x l ^ γ l := by
    have e1 : g ^ c = g ^ (c - 1) * g := by rw [← pow_succ, Nat.sub_add_cancel hc]
    rw [e1] at hg
    linear_combination hg
  have hgη : g = (ε * ↑v⁻¹) * ∏ l, x l ^ γ l := by
    rw [← hv] at hg'
    calc g = g * ↑v * ↑v⁻¹ := by simp
      _ = _ := by rw [hg']; ring
  have hηu : IsUnit (ε * ↑v⁻¹) := hε.mul (Units.isUnit _)
  refine ⟨⟨_, hηu, hgη⟩, ?_, ?_⟩
  · refine ⟨ε' + (ε * ↑v⁻¹) ^ c * (∏ l, x l ^ (c * γ l - α l)) * u * a', isUnit_add_of_mem_maximalIdeal hε' ?_, ?_⟩
    · exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ hu)
    · rw [hπ, hgη, mul_pow, prod_pow_pow_eq_mul_prod_pow_sub x γ α c hα]
      ring
  · intro i
    refine ⟨εf i * y i + (ε * ↑v⁻¹) ^ c * (∏ l, x l ^ (c * γ l - b i l)) * u * af i,
      εf i, hεf i, ?_, ?_⟩
    · rw [hf i, hgη, mul_pow, prod_pow_pow_eq_mul_prod_pow_sub x γ (b i) c (hb i)]
      ring
    · exact Ideal.mem_span_singleton.2
        ⟨(ε * ↑v⁻¹) ^ c * (∏ l, x l ^ (c * γ l - b i l)) * af i, by ring⟩

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
