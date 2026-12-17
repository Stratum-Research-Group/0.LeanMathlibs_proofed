import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CoefficientsInAdjoin
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CoeffLifting
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {σ : Type}

def liftSeries (τ : K → MvPowerSeries σ K) {R : Subalgebra vk.integer K} (hR : MapsCoeffsInto τ R) (f : R) : MvPowerSeries σ R :=
  fun d => ⟨coeff d (τ f), hR _ f.2 d⟩

theorem map_val_liftFun (τ : K → MvPowerSeries σ K) {R : Subalgebra vk.integer K} (hR : MapsCoeffsInto τ R) (f : R) :
    MvPowerSeries.map (R.val : R →+* K) (liftSeries τ hR f) = τ f := by
  ext d; rw [coeff_map]; rfl

theorem coe_coeff_liftFun (τ : K → MvPowerSeries σ K) {R : Subalgebra vk.integer K} (hR : MapsCoeffsInto τ R) (f : R) (d : σ →₀ ℕ) :
    ((coeff d (liftSeries τ hR f) : R) : K) = coeff d (τ f) := rfl

theorem eq_of_map_val_eq {R : Subalgebra vk.integer K} {F G : MvPowerSeries σ R}
    (h : MvPowerSeries.map (R.val : R →+* K) F = MvPowerSeries.map (R.val : R →+* K) G) : F = G := by
  ext d
  have := congrArg (coeff d) h
  rw [coeff_map, coeff_map] at this
  exact this

noncomputable def liftRingHom (τ : PowerSeriesHom vk K σ) {R : Subalgebra vk.integer K} (hR : MapsCoeffsInto τ R) : R →+* MvPowerSeries σ R where
  toFun := liftSeries τ hR
  map_one' := eq_of_map_val_eq (by rw [map_val_liftFun, map_one, OneMemClass.coe_one, map_one])
  map_mul' f g := eq_of_map_val_eq (by rw [map_val_liftFun, map_mul, map_val_liftFun, map_val_liftFun, MulMemClass.coe_mul, map_mul])
  map_zero' := eq_of_map_val_eq (by rw [map_val_liftFun, map_zero, ZeroMemClass.coe_zero, map_zero])
  map_add' f g := eq_of_map_val_eq (by rw [map_val_liftFun, RingHom.map_add, map_val_liftFun, map_val_liftFun, AddMemClass.coe_add]; exact map_add τ _ _)

theorem coe_coeff_liftHom (τ : PowerSeriesHom vk K σ) {R : Subalgebra vk.integer K} (hR : MapsCoeffsInto τ R) (f : R) (d : σ →₀ ℕ) :
    ((coeff d (liftRingHom τ hR f) : R) : K) = coeff d (τ f) := rfl

def idealOfSpan (R : Subalgebra vk.integer K) (I : Set K) : Ideal R :=
  Submodule.comap (Algebra.linearMap R K) (Submodule.span R I)

theorem mem_idealOfSpan {R : Subalgebra vk.integer K} {I : Set K} {x : R} : x ∈ idealOfSpan R I ↔ (x : K) ∈ span R I := Iff.rfl

theorem coe_mem_radical_iff {R : Subalgebra vk.integer K} {I : Set K} {x : R} : (x : K) ∈ radical R I ↔ x ∈ (idealOfSpan R I).radical := by
  constructor
  · rintro ⟨-, n, hn⟩
    exact ⟨n, by rw [mem_idealOfSpan, SubmonoidClass.coe_pow]; exact hn⟩
  · rintro ⟨n, hn⟩
    rw [mem_idealOfSpan, SubmonoidClass.coe_pow] at hn
    exact ⟨x.2, n, hn⟩

theorem ideal_le_of_forall_mem {R : Subalgebra vk.integer K} {I : Set K} (hI : I ⊆ R) (L : Ideal R)
    (hL : ∀ s (hs : s ∈ I), (⟨s, hI hs⟩ : R) ∈ L) : idealOfSpan R I ≤ L := by
  intro y hy
  have hle : Submodule.span R I ≤ Submodule.map (Algebra.linearMap R K) L :=
    Submodule.span_le.mpr fun s hs => ⟨⟨s, hI hs⟩, hL s hs, rfl⟩
  obtain ⟨z, hz, hzy⟩ := hle hy
  have : z = y := Subtype.ext hzy
  rwa [← this]

theorem mapsCoeffsInto_radical (τ : PowerSeriesHom vk K σ) {R : Subalgebra vk.integer K} {I : Set K} (hR : MapsCoeffsInto τ R) (hI : I ⊆ R)
    (h : ∀ f ∈ I, HasCoeffsIn (radical R I) (τ f)) : MapsCoeffsInto τ (radical R I) := by
  intro f hf d
  have hfR : f ∈ R := hf.1
  set x : R := ⟨f, hfR⟩
  have hx : x ∈ (idealOfSpan R I).radical := coe_mem_radical_iff.mp hf
  have key : coeff d (liftRingHom τ hR x) ∈ (idealOfSpan R I).radical := by
    rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
    rintro P ⟨hJP, hP⟩
    let ψ : R →+* MvPowerSeries σ (R ⧸ P) := (MvPowerSeries.map (Ideal.Quotient.mk P)).comp (liftRingHom τ hR)
    have hker : idealOfSpan R I ≤ RingHom.ker ψ := by
      refine ideal_le_of_forall_mem hI _ fun s hs => ?_
      rw [RingHom.mem_ker]
      ext e
      rw [coeff_zero]
      change coeff e (MvPowerSeries.map (Ideal.Quotient.mk P) (liftRingHom τ hR ⟨s, hI hs⟩)) = 0
      rw [coeff_map, Ideal.Quotient.eq_zero_iff_mem]
      exact (hP.radical_le_iff.mpr hJP) (coe_mem_radical_iff.mp (h s hs e))
    obtain ⟨n, hn⟩ := hx
    have h0 : ψ x ^ n = 0 := by rw [← map_pow]; exact hker hn
    haveI := hP
    have h1 : ψ x = 0 := eq_zero_of_pow_eq_zero h0
    have h2 := congrArg (coeff d) h1
    change coeff d (MvPowerSeries.map (Ideal.Quotient.mk P) (liftRingHom τ hR x)) = _ at h2
    rw [coeff_map, coeff_zero, Ideal.Quotient.eq_zero_iff_mem] at h2
    exact h2
  exact coe_mem_radical_iff.mpr key

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CoeffLifting
