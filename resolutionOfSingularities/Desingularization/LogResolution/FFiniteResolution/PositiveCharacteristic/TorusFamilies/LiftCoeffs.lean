import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.PreservationSpanAndLocalization
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CoefficientLifting
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ : Type}

def liftCoeffs (τ : K → MvPowerSeries σ K) {R : Subalgebra k K} (hR : Preserves τ R) (f : R) : MvPowerSeries σ R :=
  fun d => ⟨coeff d (τ f), hR _ f.2 d⟩

theorem map_val_liftCoeffs (τ : K → MvPowerSeries σ K) {R : Subalgebra k K} (hR : Preserves τ R) (f : R) :
    MvPowerSeries.map (R.val : R →+* K) (liftCoeffs τ hR f) = τ f := by
  ext d
  rw [coeff_map]
  rfl

theorem coeff_liftCoeffs (τ : K → MvPowerSeries σ K) {R : Subalgebra k K} (hR : Preserves τ R) (f : R) (d : σ →₀ ℕ) :
    ((coeff d (liftCoeffs τ hR f) : R) : K) = coeff d (τ f) := rfl

theorem eq_of_map_val_eq {R : Subalgebra k K} {F G : MvPowerSeries σ R}
    (h : MvPowerSeries.map (R.val : R →+* K) F = MvPowerSeries.map (R.val : R →+* K) G) : F = G := by
  ext d
  have h' := congrArg (coeff d) h
  rw [coeff_map, coeff_map] at h'
  exact h'

noncomputable def liftRingHom (τ : PowerSeriesHom k K σ) {R : Subalgebra k K} (hR : Preserves τ R) : R →+* MvPowerSeries σ R where
  toFun := liftCoeffs τ hR
  map_one' := eq_of_map_val_eq (by rw [map_val_liftCoeffs, map_one, OneMemClass.coe_one, map_one])
  map_mul' f g := eq_of_map_val_eq (by rw [map_val_liftCoeffs, map_mul, map_val_liftCoeffs, map_val_liftCoeffs, MulMemClass.coe_mul, map_mul])
  map_zero' := eq_of_map_val_eq (by rw [map_val_liftCoeffs, map_zero, ZeroMemClass.coe_zero, map_zero])
  map_add' f g := eq_of_map_val_eq (by rw [map_val_liftCoeffs, map_add, map_val_liftCoeffs, map_val_liftCoeffs, AddMemClass.coe_add, map_add])

theorem coeff_liftRingHom (τ : PowerSeriesHom k K σ) {R : Subalgebra k K} (hR : Preserves τ R) (f : R) (d : σ →₀ ℕ) :
    ((coeff d (liftRingHom τ hR f) : R) : K) = coeff d (τ f) := rfl

def comapSpan (R : Subalgebra k K) (I : Set K) : Ideal R :=
  Submodule.comap (Algebra.linearMap R K) (Submodule.span R I)

theorem mem_comapSpan {R : Subalgebra k K} {I : Set K} {x : R} : x ∈ comapSpan R I ↔ (x : K) ∈ spanIn R I := Iff.rfl

theorem mem_radicalIn_iff {R : Subalgebra k K} {I : Set K} {x : R} : (x : K) ∈ radicalIn R I ↔ x ∈ (comapSpan R I).radical := by
  constructor
  · rintro ⟨-, n, hn⟩
    exact ⟨n, by rw [mem_comapSpan, SubmonoidClass.coe_pow]; exact hn⟩
  · rintro ⟨n, hn⟩
    rw [mem_comapSpan, SubmonoidClass.coe_pow] at hn
    exact ⟨x.2, n, hn⟩

theorem comapSpan_le {R : Subalgebra k K} {I : Set K} (hI : I ⊆ R) (L : Ideal R)
    (hL : ∀ s (hs : s ∈ I), (⟨s, hI hs⟩ : R) ∈ L) : comapSpan R I ≤ L := by
  intro y hy
  have hle : Submodule.span R I ≤ Submodule.map (Algebra.linearMap R K) L :=
    Submodule.span_le.mpr fun s hs => ⟨⟨s, hI hs⟩, hL s hs, rfl⟩
  obtain ⟨z, hz, hzy⟩ := hle hy
  have hzy' : z = y := Subtype.ext hzy
  rwa [← hzy']

theorem preserves_radicalIn_of_hasCoeffsIn (τ : PowerSeriesHom k K σ) {R : Subalgebra k K} {I : Set K} (hR : Preserves τ R) (hI : I ⊆ R)
    (h : ∀ f ∈ I, HasCoeffsIn (radicalIn R I) (τ f)) : Preserves τ (radicalIn R I) := by
  intro f hf d
  have hfR : f ∈ R := hf.1
  set x : R := ⟨f, hfR⟩
  have hx : x ∈ (comapSpan R I).radical := mem_radicalIn_iff.mp hf
  have key : coeff d (liftRingHom τ hR x) ∈ (comapSpan R I).radical := by
    rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
    rintro P ⟨hJP, hP⟩
    let ψ : R →+* MvPowerSeries σ (R ⧸ P) := (MvPowerSeries.map (Ideal.Quotient.mk P)).comp (liftRingHom τ hR)
    have hker : comapSpan R I ≤ RingHom.ker ψ := by
      refine comapSpan_le hI _ fun s hs => ?_
      rw [RingHom.mem_ker]
      ext e
      rw [coeff_zero]
      change coeff e (MvPowerSeries.map (Ideal.Quotient.mk P) (liftRingHom τ hR ⟨s, hI hs⟩)) = 0
      rw [coeff_map, Ideal.Quotient.eq_zero_iff_mem]
      exact (hP.radical_le_iff.mpr hJP) (mem_radicalIn_iff.mp (h s hs e))
    obtain ⟨n, hn⟩ := hx
    have h0 : ψ x ^ n = 0 := by rw [← map_pow]; exact hker hn
    haveI := hP
    have h1 : ψ x = 0 := eq_zero_of_pow_eq_zero h0
    have h2 := congrArg (coeff d) h1
    change coeff d (MvPowerSeries.map (Ideal.Quotient.mk P) (liftRingHom τ hR x)) = _ at h2
    rw [coeff_map, coeff_zero, Ideal.Quotient.eq_zero_iff_mem] at h2
    exact h2
  exact mem_radicalIn_iff.mpr key

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CoefficientLifting
