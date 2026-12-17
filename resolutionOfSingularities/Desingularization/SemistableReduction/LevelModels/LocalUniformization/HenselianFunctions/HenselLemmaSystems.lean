import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.HenselApproximation
open MvPolynomial
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
namespace MultivariateHensel

theorem isUnit_of_sub_mem_of_le_jacobson {C : Type*} [CommRing C] {I : Ideal C} (hI : I ≤ Ideal.jacobson ⊥) {a b : C}
    (ha : IsUnit a) (h : b - a ∈ I) : IsUnit b := by
  obtain ⟨u, hu⟩ := ha.exists_left_inv
  have h1 := Ideal.mem_jacobson_bot.1 (hI h) u
  have : (b - a) * u + 1 = b * u := by linear_combination -hu
  rw [this] at h1
  exact isUnit_of_mul_isUnit_left h1

end MultivariateHensel
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MultivariateHensel

theorem henselLift_unique : HenselLiftUnique := by
  intro A C _ _ _ I m G y y' hI hs h0 hy
  choose n hn e using fun i => exists_aeval_add_eq_add_sum_pderiv I y (y' - y) hy (G i)
  let M : Matrix (Fin m) (Fin m) C := fun i j => aeval y (pderiv j (G i)) + n i j
  have hM : IsUnit M.det :=
    isUnit_of_sub_mem_of_le_jacobson hI hs.2 (det_sub_det_mem I _ _ fun i j => by simpa [M, jacobian] using hn i j)
  have h1 : M.mulVec (y' - y) = 0 := by
    funext i
    have := e i
    rw [add_sub_cancel, h0 i, hs.1 i, zero_add] at this
    exact this.symm
  have h2 : M.det • (y' - y) = 0 := by
    have := congrArg M.adjugate.mulVec h1
    rwa [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_zero] at this
  exact sub_eq_zero.1 (hM.smul_eq_zero.1 h2)

theorem hensel_lemma_systems : HenselLemmaForSystems := by
  intro A C _ _ _ I _ m G y₀ h0 hd
  obtain ⟨y, hy⟩ := exists_seq_aeval_mem_pow_succ I G _ hd y₀ (by simp) h0
  have hc : ∀ i {a b : ℕ}, a ≤ b → y b i - y a i ∈ I ^ a := by
    intro i a b hab
    induction b, hab using Nat.le_induction with
    | base => simp
    | succ b hab ih =>
      have := add_mem (Ideal.pow_le_pow_right (show a ≤ b + 1 by omega) ((hy b).2.2 i)) ih
      simpa using this
  have hL : ∀ i, ∃ L : C, ∀ n, L - y n i ∈ I ^ n := by
    intro i
    obtain ⟨L, hL⟩ := IsPrecomplete.prec (I := I) (M := C) inferInstance (f := fun n => y n i)
      (fun {a b} hab => by
        refine SModEq.symm (SModEq.sub_mem.2 ?_)
        simpa using hc i hab)
    refine ⟨L, fun n => ?_⟩
    have := SModEq.sub_mem.1 (hL n).symm
    simpa using this
  choose L hL using hL
  have hL0 : ∀ i, L i - y₀ i ∈ I := fun i => by
    have := add_mem (show L i - y 1 i ∈ I by simpa using hL i 1) ((hy 1).2.1 i)
    simpa using this
  refine ⟨L, ⟨fun i => ?_, ?_⟩, hL0⟩
  · refine IsHausdorff.haus (I := I) (M := C) inferInstance _ fun n => ?_
    have h1 := add_mem (aeval_sub_aeval_mem_of_sub_mem (I ^ n) (y n) L (fun j => hL j n) (G i))
      (Ideal.pow_le_pow_right (Nat.le_succ n) ((hy n).1 i))
    refine SModEq.sub_mem.2 ?_
    simpa using h1
  · exact isUnit_of_sub_mem_of_le_jacobson (IsAdicComplete.le_jacobson_bot I) hd (det_jacobian_sub_det_mem I G y₀ L hL0)

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
