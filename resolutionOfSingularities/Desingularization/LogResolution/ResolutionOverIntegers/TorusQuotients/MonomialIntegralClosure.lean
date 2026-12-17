import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.MonomialClosureBlowup
open scoped BigOperators Pointwise
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.CubeBlowupMonomiality
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CubeExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CubeVariety Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem idealPow_spanIn {π : IdealSheaf k K} {R : Subalgebra k K} {S : Set K} (h : π R = spanIn R S) (n : ℕ) :
    idealPow π n R = spanIn R (S ^ n) := by
  unfold idealPow
  rw [h]
  unfold spanIn
  rw [Submodule.span_eq, Submodule.span_pow]

theorem pow_subset_boundaryMonoid {π : IdealSheaf k K} {R : Subalgebra k K} (hπ : π R ⊆ R) {S : Set K} (hS : S ⊆ boundaryMonoid π R) :
    ∀ n : ℕ, S ^ n ⊆ boundaryMonoid π R
  | 0 => by
      rw [pow_zero]
      intro x hx
      rw [Set.mem_one.1 hx]
      exact one_mem_boundaryMonoid hπ
  | n + 1 => by
      rw [pow_succ]
      rintro _ ⟨a, ha, b, hb, rfl⟩
      exact mul_mem_boundaryMonoid (pow_subset_boundaryMonoid hπ hS n ha) (hS hb)

theorem isMonomialIdealAt_idealPow {π : IdealSheaf k K} {R : Subalgebra k K} (hπ : π R ⊆ R) (h : IsMonomialIdealAt π π R) (n : ℕ) :
    IsMonomialIdealAt π (idealPow π n) R := by
  have he := idealPow_spanIn h n
  refine isMonomialIdealAt_of_subset_spanIn ⟨_, he⟩ (T := (π R ∩ boundaryMonoid π R) ^ n) ?_ ?_
  · intro x hx
    refine ⟨?_, pow_subset_boundaryMonoid hπ Set.inter_subset_right n hx⟩
    rw [he]
    exact Submodule.subset_span hx
  · rw [he]

theorem isMonomialIdealAt_self_of_isPrincipalAt {π : IdealSheaf k K} {R : Subalgebra k K} (hπ : π R ⊆ R) (hne : ∃ f ∈ π R, f ≠ 0)
    (h : IsPrincipalAt π R) : IsMonomialIdealAt π π R := by
  obtain ⟨g, hg⟩ := h
  have hgπ : g ∈ π R := by
    rw [hg]
    exact Submodule.subset_span rfl
  have hg0 : g ≠ 0 := by
    rintro rfl
    obtain ⟨f, hf, hf0⟩ := hne
    rw [hg] at hf
    obtain ⟨a, ha⟩ := mem_spanIn_singleton_iff.1 hf
    exact hf0 (by rw [← ha, mul_zero])
  have hgM : g ∈ boundaryMonoid π R := by
    refine ⟨hπ hgπ, hg0, fun x hx => ⟨hπ hx, 1, ?_⟩⟩
    rw [pow_one, ← hg]
    exact hx
  refine isMonomialIdealAt_of_subset_spanIn ⟨_, hg⟩ (T := {g}) ?_ ?_
  · intro x hx
    rw [Set.mem_singleton_iff.1 hx]
    exact ⟨hgπ, hgM⟩
  · rw [hg]
end

theorem exists_monomial_integralClosure_eq_idealPow_of_isMonomial (k : Type u) [CommRing k] (hI : IdealSheafProperties k) (hV : VarietyProperties k) {K K' : Type u} [Field K]
    [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K'] [Algebra K K'] [IsScalarTower k K K']
    (F₀ : EquivariantBoundaryVariety k K 0) (hmono : ∀ R ∈ F₀.X, IsMonomialIdealAt F₀.π F₀.π R) (l : ℕ) (X' : FrameOverBase F₀ l K') (c : ℕ) :
    ∃ M : IdealSheaf k K, IsCoherentIdeal F₀.X M ∧ (∀ R ∈ F₀.X, IsMonomialIdealAt F₀.π M R) ∧
      ∀ R' ∈ X'.F.X, ∀ R ∈ F₀.X, Dominates (comapBase R') R → idealIntegralClosure R (M R) = idealIntegralClosure R (idealPow F₀.π c R) :=
  ⟨idealPow F₀.π c, (hI.ops F₀.idl F₀.idl).2.2.1 c,
    fun R hR => isMonomialIdealAt_idealPow (subset_of_isCoherentIdeal hV F₀.var F₀.idl R hR) (hmono R hR) c, fun _ _ _ _ _ => rfl⟩

theorem exists_monomial_integralClosure_eq_idealPow_of_isPrincipalAt (k : Type u) [CommRing k] (hI : IdealSheafProperties k) (hV : VarietyProperties k) {K K' : Type u} [Field K]
    [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K'] [Algebra K K'] [IsScalarTower k K K']
    (F₀ : EquivariantBoundaryVariety k K 0) (hprin : ∀ R ∈ F₀.X, IsPrincipalAt F₀.π R) (l : ℕ) (X' : FrameOverBase F₀ l K') (c : ℕ) :
    ∃ M : IdealSheaf k K, IsCoherentIdeal F₀.X M ∧ (∀ R ∈ F₀.X, IsMonomialIdealAt F₀.π M R) ∧
      ∀ R' ∈ X'.F.X, ∀ R ∈ F₀.X, Dominates (comapBase R') R → idealIntegralClosure R (M R) = idealIntegralClosure R (idealPow F₀.π c R) := by
  refine exists_monomial_integralClosure_eq_idealPow_of_isMonomial k hI hV F₀ (fun R hR => ?_) l X' c
  refine isMonomialIdealAt_self_of_isPrincipalAt (subset_of_isCoherentIdeal hV F₀.var F₀.idl R hR) ?_ (hprin R hR)
  obtain ⟨A, hA, hRA, hAX⟩ := hV.pt F₀.var hR
  obtain ⟨S, -, -, ⟨f, hfS, hf0⟩, hS⟩ := F₀.idl A hA hAX
  exact ⟨f, by rw [hS R hRA]; exact Submodule.subset_span hfS, hf0⟩

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.CubeBlowupMonomiality

namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
universe w

theorem cubeOpenInMonomialBlowup_of_monomialClosure (k : Type w) [CommRing k] (hI : IdealSheafProperties k) (hV : VarietyProperties k) (hC : CubeOpenInMonomialBlowupOfMonomialClosure k) : CubeOpenInMonomialBlowup k := by
  intro K K' K'' _ _ _ _ _ _ _ _ _ _ _ _ _ _ F₀ l X' c₀ μ G'' hc htr hadj hprin₀ hprin hdeg hμ
  obtain ⟨M, hMi, hMm, hMe⟩ := CubeBlowupMonomiality.exists_monomial_integralClosure_eq_idealPow_of_isPrincipalAt k hI hV F₀ hprin₀ l X' c₀
  exact hC K K' K'' F₀ l X' c₀ μ G'' M hc htr hadj hprin hdeg hμ hMi hMm hMe

theorem radiusTorsorOpenInMonomialBlowup_of_monomialClosure (k : Type w) [CommRing k] (hI : IdealSheafProperties k) (hV : VarietyProperties k) (hT : RadiusTorsorOpenInMonomialBlowupOfMonomialClosure k) : RadiusTorsorOpenInMonomialBlowup k := by
  intro K K' K'' _ _ _ _ _ _ _ _ _ _ _ _ _ _ F₀ l X' Nn Dd r T G'' hr hprin₀ hprin hN hD hNi hDi hND hmon hnorm htr
    hadj hdeg hT1
  obtain ⟨a, d, b, hd, hn⟩ := hnorm
  obtain ⟨M, hMi, hMm, hMe⟩ := CubeBlowupMonomiality.exists_monomial_integralClosure_eq_idealPow_of_isPrincipalAt k hI hV F₀ hprin₀ l X' a
  exact hT K K' K'' F₀ l X' Nn Dd r T G'' a d b M hr hprin hN hD hNi hDi hND hmon hd hn htr hadj hdeg hT1
    hMi hMm hMe

theorem cubeOpenInMonomialBlowup_of_cubeOpenInBlowupOfCubeIdeal (k : Type w) [CommRing k] (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hV : VarietyProperties k) (hI : IdealSheafProperties k)
    (hG : CubeOpenInBlowupOfCubeIdeal k) : CubeOpenInMonomialBlowup k :=
  cubeOpenInMonomialBlowup_of_monomialClosure k hI hV (CubeBlowupMonomiality.cubeOpenInMonomialBlowupOfMonomialClosure_of_cubeIdeal k hB hV hG)

theorem radiusTorsorOpenInMonomialBlowup_of_torsorIdeal (k : Type w) [CommRing k] (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hV : VarietyProperties k) (hI : IdealSheafProperties k)
    (hG : RadiusTorsorOpenInBlowupOfTorsorIdeal k) : RadiusTorsorOpenInMonomialBlowup k :=
  radiusTorsorOpenInMonomialBlowup_of_monomialClosure k hI hV (CubeBlowupMonomiality.radiusTorsorMonomialBlowupOfMonomialClosure_of_torsorIdeal k hB hV hG)

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
