import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPowerBounds
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.FontaineThetaExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PointOfMultiplicativeSeminorm

open NNReal Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

universe u

variable {p : ℕ} [hp : Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem exists_ringHom_valuation_eq_teichmuller (V : PerfectCompleteValuation p O) (hF : SeminormEqEvalZMod V) {N : ℕ} {Ω : Type*} [CommRing Ω]
    (nΩ : Ω → ℝ≥0) (hn : IsMulUltrametricSeminorm nΩ) (hn1 : ∀ a, nΩ a ≤ 1) (θ : WittVector p (PerfectClosureMvPolynomial p N) →+* Ω)
    (hp1 : nΩ (θ (p : WittVector p (PerfectClosureMvPolynomial p N))) < 1) :
    ∃ τ : PerfectClosureMvPolynomial p N →+* O, ∀ a, V.v (τ a) = nΩ (θ (WittVector.teichmuller p a)) := by
  set T := WittVector.teichmuller p (R := PerfectClosureMvPolynomial p N)
  set ι := PerfectClosure.of (MvPolynomial (Fin (N + 1)) (ZMod p)) p
  set β0 : MvPolynomial (Fin (N + 1)) (ZMod p) → ℝ≥0 := fun f => nΩ (θ (T (ι f))) with hβ0
  have hs : IsMulUltrametricSeminorm β0 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [hβ0, map_zero, T, WittVector.teichmuller_zero, hn.1]
    · simp only [hβ0, map_one, hn.2.1]
    · intro x y; simp only [hβ0, map_mul, hn.2.2.1]
    · intro x y
      simp only [hβ0, map_add]
      exact teichmuller_add_le_max nΩ hn hn1 θ hp1 _ _
  obtain ⟨τ0, hτ0⟩ := hF (N + 1) β0 hs (fun f => hn1 _)
  set σ0 : MvPolynomial (Fin (N + 1)) (ZMod p) →+* O :=
    MvPolynomial.eval₂Hom (ZMod.castHom (dvd_refl p) O) τ0
  refine ⟨PerfectClosure.lift _ p O σ0, fun a => ?_⟩
  have hof : ∀ f, PerfectClosure.lift _ p O σ0 (ι f) = σ0 f := by
    intro f
    have h := (PerfectClosure.lift _ p O).symm_apply_apply σ0
    exact congrArg (fun g : MvPolynomial (Fin (N + 1)) (ZMod p) →+* O => g f) h
  obtain ⟨n, y, hy⟩ := IsPRadical.pow_mem ι p a
  have hpn : p ^ n ≠ 0 := pow_ne_zero _ hp.out.ne_zero
  apply (pow_left_inj₀ (zero_le) (zero_le) hpn).mp
  rw [← map_pow, ← map_pow, ← hy, hof, ← seminorm_pow hn, ← map_pow, ← map_pow, ← hy]
  exact (hτ0 y).symm

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PointOfMultiplicativeSeminorm
