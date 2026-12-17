import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.MonomialSaturation
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.SaturatedMonomialAlgebra
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.CoordinateMonomials
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SaturatedMonomialAlgebra
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ToricChartLocalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.StableNormOnToricChart
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.AwayToricChart (laurentMonomial)
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SaturatedMonomialChart (saturation isIntegral_of_le laurentMonomial_add laurentMonomial_zero)
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']

theorem coordinateMonomial_zero {p : ℕ} {π : IdealSheaf k K} {U : PointSpace k K} (c : ZariskiChart p π U) : coordinateMonomial (K' := K') c 0 = 1 := by
  unfold coordinateMonomial
  simp

variable {p : ℕ} {π : IdealSheaf k K} {U : PointSpace k K} (c : ZariskiChart p π U) {l : ℕ} (v : Fin l → K')

def SupportedOnLogCoordinates (q : (Fin c.n → ℤ) × (Fin l → ℤ)) : Prop := ∀ i, i ∉ c.C.xs → q.1 i = 0

theorem laurentMonomial_zero : laurentMonomial c v 0 = 1 := by
  unfold laurentMonomial
  rw [Prod.fst_zero, Prod.snd_zero, coordinateMonomial_zero, Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SaturatedMonomialChart.laurentMonomial_zero, one_mul]

variable {c v}

theorem laurentMonomial_add (hx0 : ∀ i ∈ c.C.xs, algebraMap K K' ((c.xA i : c.A) : K) ≠ 0) (hv0 : ∀ j, v j ≠ 0)
    {q q' : (Fin c.n → ℤ) × (Fin l → ℤ)} (hq : SupportedOnLogCoordinates c q) (hq' : SupportedOnLogCoordinates c q') :
    laurentMonomial c v (q + q') = laurentMonomial c v q * laurentMonomial c v q' := by
  unfold laurentMonomial
  rw [Prod.fst_add, Prod.snd_add, ← coordinateMonomial_mul c hx0 hq hq', Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SaturatedMonomialChart.laurentMonomial_add hv0]
  ring

theorem supportedOnLogCoordinates_add {q q' : (Fin c.n → ℤ) × (Fin l → ℤ)} (hq : SupportedOnLogCoordinates c q) (hq' : SupportedOnLogCoordinates c q') :
    SupportedOnLogCoordinates c (q + q') :=
  fun i hi => by rw [Prod.fst_add, Pi.add_apply, hq i hi, hq' i hi, add_zero]

theorem laurentMonomial_nsmul (hx0 : ∀ i ∈ c.C.xs, algebraMap K K' ((c.xA i : c.A) : K) ≠ 0) (hv0 : ∀ j, v j ≠ 0)
    {q : (Fin c.n → ℤ) × (Fin l → ℤ)} (hq : SupportedOnLogCoordinates c q) (m : ℕ) : laurentMonomial c v (m • q) = laurentMonomial c v q ^ m := by
  induction m with
  | zero => rw [zero_smul, laurentMonomial_zero, pow_zero]
  | succ m ih =>
    have hs : SupportedOnLogCoordinates c (m • q) := fun i hi => by
      rw [Prod.smul_fst, Pi.smul_apply, hq i hi, smul_zero]
    rw [succ_nsmul, laurentMonomial_add hx0 hv0 hs hq, ih, pow_succ]

theorem supportedOnLogCoordinates_of_mem_saturation {M0 : AddSubmonoid ((Fin c.n → ℤ) × (Fin l → ℤ))} (hM : ∀ q ∈ M0, SupportedOnLogCoordinates c q)
    {q : (Fin c.n → ℤ) × (Fin l → ℤ)} (hq : q ∈ saturation M0) : SupportedOnLogCoordinates c q := by
  obtain ⟨m, hm, hmq⟩ := hq
  intro i hi
  have h := hM _ hmq i hi
  rw [Prod.smul_fst, Pi.smul_apply, nsmul_eq_mul] at h
  exact (mul_eq_zero.1 h).resolve_left (by exact_mod_cast hm.ne')

theorem add_mem_saturation {M0 : AddSubmonoid ((Fin c.n → ℤ) × (Fin l → ℤ))} {q q' : (Fin c.n → ℤ) × (Fin l → ℤ)}
    (hq : q ∈ saturation M0) (hq' : q' ∈ saturation M0) : q + q' ∈ saturation M0 := by
  obtain ⟨m, hm, hmq⟩ := hq
  obtain ⟨m', hm', hmq'⟩ := hq'
  refine ⟨m * m', Nat.mul_pos hm hm', ?_⟩
  rw [smul_add, mul_comm m m', mul_smul, mul_comm m' m, mul_smul]
  exact M0.add_mem (M0.nsmul_mem hmq m') (M0.nsmul_mem hmq' m)

theorem zero_mem_saturation (M0 : AddSubmonoid ((Fin c.n → ℤ) × (Fin l → ℤ))) :
    (0 : (Fin c.n → ℤ) × (Fin l → ℤ)) ∈ saturation M0 :=
  ⟨1, one_pos, by rw [smul_zero]; exact M0.zero_mem⟩

theorem mem_saturation_of_mem {M0 : AddSubmonoid ((Fin c.n → ℤ) × (Fin l → ℤ))} {q : (Fin c.n → ℤ) × (Fin l → ℤ)}
    (hq : q ∈ M0) : q ∈ saturation M0 := ⟨1, one_pos, by rw [one_smul]; exact hq⟩
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SaturatedMonomialAlgebra
