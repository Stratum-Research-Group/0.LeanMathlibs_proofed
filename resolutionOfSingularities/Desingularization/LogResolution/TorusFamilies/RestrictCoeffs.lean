import Desingularization.LogResolution.TorusFamilies.PowerSeriesDeformations
import Desingularization.LogResolution.LogChartAlgebra.LocalizationAxioms
import Desingularization.LogResolution.LogChartAlgebra.LogCharts
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.Torification.RestrictCoefficients
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ : Type}

def restrictCoeffs (τ : K → MvPowerSeries σ K) {R : Subalgebra k K} (hR : PreservesCoeffSet τ R) (f : R) : MvPowerSeries σ R :=
  fun d => ⟨coeff d (τ f), hR _ f.2 d⟩

theorem map_restrictCoeffs (τ : K → MvPowerSeries σ K) {R : Subalgebra k K} (hR : PreservesCoeffSet τ R) (f : R) :
    MvPowerSeries.map (R.val : R →+* K) (restrictCoeffs τ hR f) = τ f := by
  ext d; rw [coeff_map]; rfl

theorem coeff_restrictCoeffs (τ : K → MvPowerSeries σ K) {R : Subalgebra k K} (hR : PreservesCoeffSet τ R) (f : R) (d : σ →₀ ℕ) :
    ((coeff d (restrictCoeffs τ hR f) : R) : K) = coeff d (τ f) := rfl

theorem eq_of_map_val_eq {R : Subalgebra k K} {F G : MvPowerSeries σ R}
    (h : MvPowerSeries.map (R.val : R →+* K) F = MvPowerSeries.map (R.val : R →+* K) G) : F = G := by
  ext d
  have := congrArg (coeff d) h
  rw [coeff_map, coeff_map] at this
  exact this

noncomputable def restrictCoeffsRingHom (τ : SeriesAlgHom k K σ) {R : Subalgebra k K} (hR : PreservesCoeffSet τ R) : R →+* MvPowerSeries σ R where
  toFun := restrictCoeffs τ hR
  map_one' := eq_of_map_val_eq (by rw [map_restrictCoeffs, map_one, OneMemClass.coe_one, map_one])
  map_mul' f g := eq_of_map_val_eq (by rw [map_restrictCoeffs, map_mul, map_restrictCoeffs, map_restrictCoeffs, MulMemClass.coe_mul, map_mul])
  map_zero' := eq_of_map_val_eq (by rw [map_restrictCoeffs, map_zero, ZeroMemClass.coe_zero, map_zero])
  map_add' f g := eq_of_map_val_eq (by rw [map_restrictCoeffs, map_add, map_restrictCoeffs, map_restrictCoeffs, AddMemClass.coe_add, map_add])

theorem coeff_restrictCoeffsRingHom (τ : SeriesAlgHom k K σ) {R : Subalgebra k K} (hR : PreservesCoeffSet τ R) (f : R) (d : σ →₀ ℕ) :
    ((coeff d (restrictCoeffsRingHom τ hR f) : R) : K) = coeff d (τ f) := rfl

def comapSpanIdeal (R : Subalgebra k K) (I : Set K) : Ideal R :=
  Submodule.comap (Algebra.linearMap R K) (Submodule.span R I)

theorem mem_comapSpanIdeal {R : Subalgebra k K} {I : Set K} {x : R} : x ∈ comapSpanIdeal R I ↔ (x : K) ∈ Desingularization.LogRegularModels.spanIn R I := Iff.rfl

theorem coe_mem_radical_iff {R : Subalgebra k K} {I : Set K} {x : R} : (x : K) ∈ Desingularization.LogRegularModels.radical R I ↔ x ∈ (comapSpanIdeal R I).radical := by
  constructor
  · rintro ⟨-, n, hn⟩
    exact ⟨n, by rw [mem_comapSpanIdeal, SubmonoidClass.coe_pow]; exact hn⟩
  · rintro ⟨n, hn⟩
    rw [mem_comapSpanIdeal, SubmonoidClass.coe_pow] at hn
    exact ⟨x.2, n, hn⟩

theorem comapSpanIdeal_le {R : Subalgebra k K} {I : Set K} (hI : I ⊆ R) (L : Ideal R)
    (hL : ∀ s (hs : s ∈ I), (⟨s, hI hs⟩ : R) ∈ L) : comapSpanIdeal R I ≤ L := by
  intro y hy
  have hle : Submodule.span R I ≤ Submodule.map (Algebra.linearMap R K) L :=
    Submodule.span_le.mpr fun s hs => ⟨⟨s, hI hs⟩, hL s hs, rfl⟩
  obtain ⟨z, hz, hzy⟩ := hle hy
  have : z = y := Subtype.ext hzy
  rwa [← this]

theorem preservesCoeffSet_radical (τ : SeriesAlgHom k K σ) {R : Subalgebra k K} {I : Set K} (hR : PreservesCoeffSet τ R) (hI : I ⊆ R)
    (h : ∀ f ∈ I, CoeffsIn (Desingularization.LogRegularModels.radical R I) (τ f)) : PreservesCoeffSet τ (Desingularization.LogRegularModels.radical R I) := by
  intro f hf d
  have hfR : f ∈ R := hf.1
  set x : R := ⟨f, hfR⟩
  have hx : x ∈ (comapSpanIdeal R I).radical := coe_mem_radical_iff.mp hf
  have key : coeff d (restrictCoeffsRingHom τ hR x) ∈ (comapSpanIdeal R I).radical := by
    rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
    rintro P ⟨hJP, hP⟩
    let ψ : R →+* MvPowerSeries σ (R ⧸ P) := (MvPowerSeries.map (Ideal.Quotient.mk P)).comp (restrictCoeffsRingHom τ hR)
    have hker : comapSpanIdeal R I ≤ RingHom.ker ψ := by
      refine comapSpanIdeal_le hI _ fun s hs => ?_
      rw [RingHom.mem_ker]
      ext e
      rw [coeff_zero]
      change coeff e (MvPowerSeries.map (Ideal.Quotient.mk P) (restrictCoeffsRingHom τ hR ⟨s, hI hs⟩)) = 0
      rw [coeff_map, Ideal.Quotient.eq_zero_iff_mem]
      exact (hP.radical_le_iff.mpr hJP) (coe_mem_radical_iff.mp (h s hs e))
    obtain ⟨n, hn⟩ := hx
    have h0 : ψ x ^ n = 0 := by rw [← map_pow]; exact hker hn
    haveI := hP
    have h1 : ψ x = 0 := eq_zero_of_pow_eq_zero h0
    have := congrArg (coeff d) h1
    change coeff d (MvPowerSeries.map (Ideal.Quotient.mk P) (restrictCoeffsRingHom τ hR x)) = _ at this
    rw [coeff_map, coeff_zero, Ideal.Quotient.eq_zero_iff_mem] at this
    exact this
  exact coe_mem_radical_iff.mpr key

end Desingularization.LogResolution.Torification.RestrictCoefficients
