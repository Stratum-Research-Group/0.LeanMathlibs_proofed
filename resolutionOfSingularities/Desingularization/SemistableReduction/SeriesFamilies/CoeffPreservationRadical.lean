import Desingularization.SemistableReduction.SeriesFamilies.HasCoeffsInAdjoin
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.LiftSeries
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ : Type}

def liftSeries (τ : K → MvPowerSeries σ K) {R : Subalgebra k K} (hR : PreservesCoeffs τ R) (f : R) : MvPowerSeries σ R :=
  fun d => ⟨coeff d (τ f), hR _ f.2 d⟩

theorem map_liftSeries (τ : K → MvPowerSeries σ K) {R : Subalgebra k K} (hR : PreservesCoeffs τ R) (f : R) :
    MvPowerSeries.map (R.val : R →+* K) (liftSeries τ hR f) = τ f := by
  ext d; rw [coeff_map]; rfl

theorem coeff_liftSeries (τ : K → MvPowerSeries σ K) {R : Subalgebra k K} (hR : PreservesCoeffs τ R) (f : R) (d : σ →₀ ℕ) :
    ((coeff d (liftSeries τ hR f) : R) : K) = coeff d (τ f) := rfl

theorem eq_of_map_val_eq {R : Subalgebra k K} {F G : MvPowerSeries σ R}
    (h : MvPowerSeries.map (R.val : R →+* K) F = MvPowerSeries.map (R.val : R →+* K) G) : F = G := by
  ext d
  have := congrArg (coeff d) h
  rw [coeff_map, coeff_map] at this
  exact this

noncomputable def liftRingHom (τ : SeriesAlgHom k K σ) {R : Subalgebra k K} (hR : PreservesCoeffs τ R) : R →+* MvPowerSeries σ R where
  toFun := liftSeries τ hR
  map_one' := eq_of_map_val_eq (by rw [map_liftSeries, map_one, OneMemClass.coe_one, map_one])
  map_mul' f g := eq_of_map_val_eq (by rw [map_liftSeries, map_mul, map_liftSeries, map_liftSeries, MulMemClass.coe_mul, map_mul])
  map_zero' := eq_of_map_val_eq (by rw [map_liftSeries, map_zero, ZeroMemClass.coe_zero, map_zero])
  map_add' f g := eq_of_map_val_eq (by rw [map_liftSeries, map_add, map_liftSeries, map_liftSeries, AddMemClass.coe_add, map_add])

theorem coeff_liftRingHom (τ : SeriesAlgHom k K σ) {R : Subalgebra k K} (hR : PreservesCoeffs τ R) (f : R) (d : σ →₀ ℕ) :
    ((coeff d (liftRingHom τ hR f) : R) : K) = coeff d (τ f) := rfl

def comapSpanIdeal (R : Subalgebra k K) (I : Set K) : Ideal R :=
  Submodule.comap (Algebra.linearMap R K) (Submodule.span R I)

theorem mem_comapSpanIdeal {R : Subalgebra k K} {I : Set K} {x : R} : x ∈ comapSpanIdeal R I ↔ (x : K) ∈ Desingularization.LogRegularModels.spanIn R I := Iff.rfl

theorem mem_rad_iff_mem_radical {R : Subalgebra k K} {I : Set K} {x : R} : (x : K) ∈ Desingularization.LogRegularModels.radical R I ↔ x ∈ (comapSpanIdeal R I).radical := by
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

theorem preservesCoeffs_rad (τ : SeriesAlgHom k K σ) {R : Subalgebra k K} {I : Set K} (hR : PreservesCoeffs τ R) (hI : I ⊆ R)
    (h : ∀ f ∈ I, HasCoeffsIn (Desingularization.LogRegularModels.radical R I) (τ f)) : PreservesCoeffs τ (Desingularization.LogRegularModels.radical R I) := by
  intro f hf d
  have hfR : f ∈ R := hf.1
  set x : R := ⟨f, hfR⟩
  have hx : x ∈ (comapSpanIdeal R I).radical := mem_rad_iff_mem_radical.mp hf
  have key : coeff d (liftRingHom τ hR x) ∈ (comapSpanIdeal R I).radical := by
    rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
    rintro P ⟨hJP, hP⟩
    let ψ : R →+* MvPowerSeries σ (R ⧸ P) := (MvPowerSeries.map (Ideal.Quotient.mk P)).comp (liftRingHom τ hR)
    have hker : comapSpanIdeal R I ≤ RingHom.ker ψ := by
      refine comapSpanIdeal_le hI _ fun s hs => ?_
      rw [RingHom.mem_ker]
      ext e
      rw [coeff_zero]
      change coeff e (MvPowerSeries.map (Ideal.Quotient.mk P) (liftRingHom τ hR ⟨s, hI hs⟩)) = 0
      rw [coeff_map, Ideal.Quotient.eq_zero_iff_mem]
      exact (hP.radical_le_iff.mpr hJP) (mem_rad_iff_mem_radical.mp (h s hs e))
    obtain ⟨n, hn⟩ := hx
    have h0 : ψ x ^ n = 0 := by rw [← map_pow]; exact hker hn
    haveI := hP
    have h1 : ψ x = 0 := eq_zero_of_pow_eq_zero h0
    have := congrArg (coeff d) h1
    change coeff d (MvPowerSeries.map (Ideal.Quotient.mk P) (liftRingHom τ hR x)) = _ at this
    rw [coeff_map, coeff_zero, Ideal.Quotient.eq_zero_iff_mem] at this
    exact this
  exact mem_rad_iff_mem_radical.mpr key

end Desingularization.SemistableReduction.BallFamilies.LiftSeries
