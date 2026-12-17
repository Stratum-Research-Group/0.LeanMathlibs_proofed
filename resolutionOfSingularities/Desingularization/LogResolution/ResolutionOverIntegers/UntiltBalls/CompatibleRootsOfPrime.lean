import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.CompatiblePowerRoots
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.FontaineThetaExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

open NNReal Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CompletedAlgebraicClosure

theorem hasCompleteExtensionWithCompatibleRoots_of_prime (p : ℕ) [Fact p.Prime] : HasCompleteExtensionWithCompatibleRoots p := by
  intro N w hw hle h0 h1
  have : Fact (∃ g, 0 < w g ∧ w g < 1) := ⟨⟨_, h0, h1⟩⟩
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hι : ∀ g, mapCompletedAlgClosure w hw g ∈ closedUnitBall (CompletedAlgClosure w hw) := fun g => by
    rw [mem_closedUnitBall, norm_mapCompletedAlgClosure]
    exact_mod_cast hle g
  let ιB : MvPolynomial (Fin N) ℤ →+* closedUnitBall (CompletedAlgClosure w hw) := (mapCompletedAlgClosure w hw).codRestrict _ hι
  let cL : AlgClosureOfCompletion w hw →+* CompletedAlgClosure w hw := UniformSpace.Completion.coeRingHom
  let jL : MvPolynomial (Fin N) ℤ →+* AlgClosureOfCompletion w hw :=
    (algebraMap (CompletedFrac w hw) (AlgClosureOfCompletion w hw)).comp (mapCompletedFrac w hw)
  have hjL : ∀ g, ‖jL g‖ ≤ 1 := fun g => by
    show ‖algebraMap (CompletedFrac w hw) (AlgClosureOfCompletion w hw) (mapCompletedFrac w hw g)‖ ≤ 1
    rw [norm_algebraMap_algClosureOfCompletion, norm_mapCompletedFrac]
    exact_mod_cast hle g
  have hcL : ∀ x : AlgClosureOfCompletion w hw, ‖cL x‖ = ‖x‖ := fun x => UniformSpace.Completion.norm_coe x
  obtain ⟨s, hs0, hsp, hs1⟩ := exists_compatible_pow_roots_norm_le_one p hp (jL (p : MvPolynomial (Fin N) ℤ)) (hjL _)
  choose t ht0 htp ht1 using fun i : Fin N => exists_compatible_pow_roots_norm_le_one p hp (jL (MvPolynomial.X i)) (hjL _)
  have mem : ∀ x : AlgClosureOfCompletion w hw, ‖x‖ ≤ 1 → cL x ∈ closedUnitBall (CompletedAlgClosure w hw) := fun x hx => by
    rw [mem_closedUnitBall, hcL]
    exact hx
  have hpC : ((p : closedUnitBall (CompletedAlgClosure w hw)) : CompletedAlgClosure w hw) = mapCompletedAlgClosure w hw (p : MvPolynomial (Fin N) ℤ) := by
    rw [map_natCast]
    simp
  have hnp : ‖((p : closedUnitBall (CompletedAlgClosure w hw)) : CompletedAlgClosure w hw)‖ = w (p : MvPolynomial (Fin N) ℤ) := by
    rw [hpC, norm_mapCompletedAlgClosure]
  refine ⟨closedUnitBall (CompletedAlgClosure w hw), inferInstance, fun a => ‖(a : CompletedAlgClosure w hw)‖₊, ιB,
    fun k => ⟨cL (s k), mem _ (hs1 k)⟩, fun i k => ⟨cL (t i k), mem _ (ht1 i k)⟩,
    ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · simp
  · intro x y
    simp
  · intro x y
    show ‖((x : CompletedAlgClosure w hw) + (y : CompletedAlgClosure w hw))‖₊ ≤ max ‖(x : CompletedAlgClosure w hw)‖₊ ‖(y : CompletedAlgClosure w hw)‖₊
    exact IsUltrametricDist.nnnorm_add_le_max _ _
  · intro a
    rw [← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_one]
    exact a.2
  · intro g
    exact NNReal.coe_injective (by rw [coe_nnnorm]; exact norm_mapCompletedAlgClosure w hw g)
  · refine isAdicComplete_closedUnitBall _ (fun e => ?_) (by rw [hnp]; exact_mod_cast h1)
    have h := hnp
    rw [e, ZeroMemClass.coe_zero, norm_zero] at h
    exact h0.ne' (by exact_mod_cast h.symm)
  · apply Subtype.ext
    show cL (s 0) = ((p : closedUnitBall (CompletedAlgClosure w hw)) : CompletedAlgClosure w hw)
    rw [hs0, map_natCast jL, map_natCast cL]
    simp
  · intro k
    apply Subtype.ext
    rw [SubmonoidClass.coe_pow]
    show cL (s (k + 1)) ^ p = cL (s k)
    rw [← map_pow, hsp]
  · intro i
    apply Subtype.ext
    show cL (t i 0) = mapCompletedAlgClosure w hw (MvPolynomial.X i)
    rw [ht0]
    rfl
  · intro i k
    apply Subtype.ext
    rw [SubmonoidClass.coe_pow]
    show cL (t i (k + 1)) ^ p = cL (t i k)
    rw [← map_pow, htp]

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
