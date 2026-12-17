import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.BallPresentationSubstitution
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.UnitCoefficients
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ β : Type}

theorem sumInrFinsupp_ne_zero {d : β →₀ ℕ} (hd : d ≠ 0) : sumInrFinsupp (σ := σ) d ≠ 0 := by
  intro h
  apply hd
  have key := sumFinsuppEquivProdFinsupp_sumInrFinsupp_snd (σ := σ) d
  rw [h, sumFinsuppEquivProdFinsupp_zero] at key
  exact key.symm

theorem coeff_sumInrFinsupp_inrDegreeZeroPart {d : β →₀ ℕ} (hd : d ≠ 0) (F : MvPowerSeries (σ ⊕ β) K) : coeff (sumInrFinsupp d) (inrDegreeZeroPart F) = 0 := by
  classical
  rw [DegreeZeroParts.inrDegreeZeroPart_eq_of_field, DegreeZeroParts.coeff_inrDegreeZeroPart, if_neg]
  intro hall
  apply hd
  ext b
  rw [← sumInrFinsupp_apply_inr (σ := σ) d b]
  exact hall b

theorem coeff_zero_inrDegreeZeroPart (F : MvPowerSeries (σ ⊕ β) K) : coeff 0 (inrDegreeZeroPart F) = coeff 0 F := by
  classical
  rw [DegreeZeroParts.inrDegreeZeroPart_eq_of_field, DegreeZeroParts.coeff_inrDegreeZeroPart, if_pos (fun b => Finsupp.zero_apply)]

theorem hasUnitCoeff_of_isUnitIn_coeff_zero {z : Subalgebra k K} {F : MvPowerSeries σ K} (h : IsUnitIn z (coeff 0 F)) : HasUnitCoeff z F := ⟨0, h⟩

theorem isUnitIn_add_one {z : Subalgebra k K} (hz : BirationalSubalgebras.IsLocalSubalgebra z) {h : K} (hh : h ∈ z) (hn : ¬ IsUnitIn z h) :
    IsUnitIn z (h + 1) := by
  rcases hz (-h) (z.neg_mem hh) with h1 | h1
  · exfalso
    apply hn
    refine ⟨hh, fun e => h1.2.1 (by rw [e, neg_zero]), ?_⟩
    have hm := z.neg_mem h1.2.2
    rwa [inv_neg, neg_neg] at hm
  · have e : (1 : K) - -h = h + 1 := by ring
    rwa [e] at h1

theorem one_mem_monomials_of_mem {π : IdealSheaf k K} {z : Subalgebra k K} {g : K} (hg : g ∈ monomials π z) : (1 : K) ∈ monomials π z := by
  refine ⟨z.one_mem, one_ne_zero, fun x hx => ⟨(hg.2.2 hx).1, 0, ?_⟩⟩
  rw [pow_zero]
  exact Submodule.subset_span rfl

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.UnitCoefficients
