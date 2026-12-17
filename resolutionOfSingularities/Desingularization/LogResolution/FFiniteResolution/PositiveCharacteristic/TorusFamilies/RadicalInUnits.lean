import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.RadiusZeroAtInvariantPoint
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.BlowupChainLifting
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isUnitIn_one (R : Subalgebra k K) : IsUnitIn R 1 :=
  ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩

theorem one_mem_radicalIn {R : Subalgebra k K} {I : Set K} (h : (1 : K) ∈ I) : (1 : K) ∈ radicalIn R I :=
  ⟨R.one_mem, 1, by rw [one_pow]; exact Submodule.subset_span h⟩

theorem mem_monoid_iff_nonneg_of_one_mem {R : Subalgebra k K} {I : Set K} (C : LogCoordinates R I) (h1 : (1 : K) ∈ I) :
    ∀ a, a ∈ C.Q ↔ ∀ i, 0 ≤ a i := by
  obtain ⟨a₀, ha₀, hall, hrad⟩ := C.bdry
  have hgen : ∀ a ∈ C.Q, a ≠ 0 → ((∏ i, C.e i ^ a i : Kˣ) : K) ∈ nonUnitsIn R := fun a ha ha0 => by
    rw [C.maxl]; exact Submodule.subset_span (Or.inl ⟨a, ha, ha0, rfl⟩)
  have ha00 : a₀ = 0 := by
    by_contra hne
    have hm := hgen a₀ ha₀ hne
    have h1' : (1 : K) ∈ radicalIn R {((∏ i, C.e i ^ a₀ i : Kˣ) : K)} := hrad ▸ one_mem_radicalIn h1
    exact hm.2 (isUnitIn_of_one_mem_radicalIn hm.1 h1')
  have hQ : ∀ a ∈ C.Q, a = 0 := by
    intro a ha
    by_contra hne
    obtain ⟨n, hn⟩ := hall a ha
    rw [ha00, smul_zero, zero_sub] at hn
    have hna : -a ≠ 0 := neg_ne_zero.mpr hne
    have hm := hgen a ha hne
    have hm' := hgen (-a) hn hna
    have hprod : ((∏ i, C.e i ^ (-a) i : Kˣ) : K) * ((∏ i, C.e i ^ a i : Kˣ) : K) = 1 := by
      rw [← Units.val_mul, ← Finset.prod_mul_distrib]
      simp [Pi.neg_apply, zpow_neg]
    have : (1 : K) ∈ nonUnitsIn R := by
      rw [← hprod, C.maxl]
      have := hm
      rw [C.maxl] at this
      exact mul_mem_spanIn hm'.1 this
    exact this.2 (isUnitIn_one R)
  have hall0 : ∀ a : Fin C.r → ℤ, a = 0 := by
    intro a
    have : a ∈ AddSubgroup.closure (C.Q : Set (Fin C.r → ℤ)) := by rw [C.gen]; trivial
    have hle : AddSubgroup.closure (C.Q : Set (Fin C.r → ℤ)) ≤ ⊥ :=
      (AddSubgroup.closure_le _).mpr (fun x hx => by rw [hQ x hx]; exact (⊥ : AddSubgroup _).zero_mem)
    exact (AddSubgroup.mem_bot).mp (hle this)
  intro a
  rw [hall0 a]
  exact ⟨fun _ _ => le_rfl, fun _ => C.Q.zero_mem⟩

theorem isOpenIn_of_subset {U V W : BirationalSpace k K} (h : IsOpenIn U W) (hUV : U ⊆ V) : IsOpenIn U V :=
  ⟨hUV, h.2⟩

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.BlowupChainLifting
