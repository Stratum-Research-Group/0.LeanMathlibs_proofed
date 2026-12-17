import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.SeriesCoefficients
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.HomogeneousSeriesExpansion
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {σ : Type}

def restrictCoeffs (τ : K → MvPowerSeries σ K) {R : Subalgebra k K} (hR : PreservesCoeffs τ R) (f : R) : MvPowerSeries σ R :=
  fun d => ⟨coeff d (τ f), hR _ f.2 d⟩

theorem map_val_injective {R : Subalgebra k K} {F G : MvPowerSeries σ R}
    (h : MvPowerSeries.map (R.val : R →+* K) F = MvPowerSeries.map (R.val : R →+* K) G) : F = G := by
  ext d
  have hd := congrArg (coeff d) h
  rw [coeff_map, coeff_map] at hd
  exact hd

theorem map_val_restrictCoeffs (τ : K → MvPowerSeries σ K) {R : Subalgebra k K} (hR : PreservesCoeffs τ R) (f : R) :
    MvPowerSeries.map (R.val : R →+* K) (restrictCoeffs τ hR f) = τ f := by
  ext d
  rw [coeff_map]
  rfl

noncomputable def restrictCoeffsRingHom (τ : K →ₐ[k] MvPowerSeries σ K) {R : Subalgebra k K} (hR : PreservesCoeffs τ R) :
    R →+* MvPowerSeries σ R where
  toFun := restrictCoeffs τ hR
  map_one' := map_val_injective (by rw [map_val_restrictCoeffs, OneMemClass.coe_one, map_one, map_one])
  map_mul' f g := map_val_injective (by rw [map_val_restrictCoeffs, map_mul, map_val_restrictCoeffs, map_val_restrictCoeffs, MulMemClass.coe_mul, map_mul])
  map_zero' := map_val_injective (by rw [map_val_restrictCoeffs, map_zero, ZeroMemClass.coe_zero, map_zero])
  map_add' f g := map_val_injective (by rw [map_val_restrictCoeffs, map_add, map_val_restrictCoeffs, map_val_restrictCoeffs, AddMemClass.coe_add, map_add])

def idealOfSpan (R : Subalgebra k K) (I : Set K) : Ideal R :=
  Submodule.comap (Algebra.linearMap R K) (Submodule.span R I)

theorem mem_idealOfSpan {R : Subalgebra k K} {I : Set K} {x : R} : x ∈ idealOfSpan R I ↔ (x : K) ∈ spanIn R I := Iff.rfl

theorem mem_radicalIn_iff {R : Subalgebra k K} {I : Set K} {x : R} : (x : K) ∈ radicalIn R I ↔ x ∈ (idealOfSpan R I).radical := by
  constructor
  · rintro ⟨-, n, hn⟩
    exact ⟨n, by rw [mem_idealOfSpan, SubmonoidClass.coe_pow]; exact hn⟩
  · rintro ⟨n, hn⟩
    rw [mem_idealOfSpan, SubmonoidClass.coe_pow] at hn
    exact ⟨x.2, n, hn⟩

theorem idealOfSpan_le {R : Subalgebra k K} {I : Set K} (hI : I ⊆ R) (L : Ideal R)
    (hL : ∀ s (hs : s ∈ I), (⟨s, hI hs⟩ : R) ∈ L) : idealOfSpan R I ≤ L := by
  intro y hy
  have hle : Submodule.span R I ≤ Submodule.map (Algebra.linearMap R K) L :=
    Submodule.span_le.mpr fun s hs => ⟨⟨s, hI hs⟩, hL s hs, rfl⟩
  obtain ⟨z, hz, hzy⟩ := hle hy
  have hzy' : z = y := Subtype.ext hzy
  rwa [← hzy']

theorem preservesCoeffs_radicalIn (τ : K →ₐ[k] MvPowerSeries σ K) {R : Subalgebra k K} {I : Set K} (hR : PreservesCoeffs τ R) (hI : I ⊆ R)
    (h : ∀ f ∈ I, CoeffsMem (radicalIn R I) (τ f)) : PreservesCoeffs τ (radicalIn R I) := by
  intro f hf d
  have hfR : f ∈ R := hf.1
  set x : R := ⟨f, hfR⟩
  have hx : x ∈ (idealOfSpan R I).radical := mem_radicalIn_iff.mp hf
  have key : coeff d (restrictCoeffsRingHom τ hR x) ∈ (idealOfSpan R I).radical := by
    rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
    rintro P ⟨hJP, hP⟩
    let ψ : R →+* MvPowerSeries σ (R ⧸ P) := (MvPowerSeries.map (Ideal.Quotient.mk P)).comp (restrictCoeffsRingHom τ hR)
    have hker : idealOfSpan R I ≤ RingHom.ker ψ := by
      refine idealOfSpan_le hI _ fun s hs => ?_
      rw [RingHom.mem_ker]
      ext e
      rw [coeff_zero]
      change coeff e (MvPowerSeries.map (Ideal.Quotient.mk P) (restrictCoeffsRingHom τ hR ⟨s, hI hs⟩)) = 0
      rw [coeff_map, Ideal.Quotient.eq_zero_iff_mem]
      exact (hP.radical_le_iff.mpr hJP) (mem_radicalIn_iff.mp (h s hs e))
    obtain ⟨n, hn⟩ := hx
    have h0 : ψ x ^ n = 0 := by rw [← map_pow]; exact hker hn
    have := hP
    have h1 : ψ x = 0 := eq_zero_of_pow_eq_zero h0
    have h2 := congrArg (coeff d) h1
    change coeff d (MvPowerSeries.map (Ideal.Quotient.mk P) (restrictCoeffsRingHom τ hR x)) = _ at h2
    rw [coeff_map, coeff_zero, Ideal.Quotient.eq_zero_iff_mem] at h2
    exact h2
  exact mem_radicalIn_iff.mpr key

end
end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.HomogeneousSeriesExpansion
