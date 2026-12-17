import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.MonicReesPolynomials
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.ValuationSections
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.IdealIntegralClosureSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.IntegralOverIdeal
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.PushforwardInIntegralClosure
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

universe u

section

set_option synthInstance.maxHeartbeats 200000 in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.integralOverIdeal_of_mem_pushforward {W N : Scheme.{u}} (g : W ⟶ N) [QuasiCompact g] (L : N.IdealSheafData) (d : ℕ)
    (hsurj : Function.Surjective g) (hval : ValuativeCriterion.Existence g)
    (hsec : ∀ y : N, y ∉ L.support → ∃ (P : Scheme.{u}) (j : P ⟶ N) (_ : IsOpenImmersion j) (s : P ⟶ W),
      s ≫ g = j ∧ y ∈ Set.range j)
    (V : N.affineOpens) {x : Γ(N, V.1)} (hx : x ∈ (((L.comap g) ^ d).map g).ideal V) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.IsIntegralOverIdeal (L.ideal V ^ d) x := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [pow_zero, Ideal.one_eq_top]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.IsIntegralOverIdeal.of_mem Submodule.mem_top
  by_contra hne
  obtain ⟨p, hp, 𝒱, φ, hφ, hφx⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.exists_valuation_of_not_integralOverIdeal (L.ideal V ^ d) hne
  have hxp : x ∉ p := by
    intro hxp'
    apply hφx
    have h0 : φ x = 0 := by
      apply Subtype.ext
      rw [hφ, Ideal.Quotient.eq_zero_iff_mem.2 hxp', map_zero]; rfl
    rw [h0]; exact zero_mem _
  have hyV := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.fromSpec_mem_self V.2 ⟨p, hp⟩
  have hyx : V.2.fromSpec ⟨p, hp⟩ ∈ N.basicOpen x := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.fromSpec_mem_basicOpen_iff V.2 _ x).2 hxp
  by_cases hyL : V.2.fromSpec ⟨p, hp⟩ ∈ L.support
  · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.false_of_mem_support_basicOpen g L hd hsurj V hx _ hyV hyx hyL
  · obtain ⟨P, j, hj, s, hsj, hyj⟩ := hsec _ hyL
    refine hφx (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.map_mem_of_valuation_section g L d hval V hx p 𝒱 (FractionRing (Γ(N, V.1) ⧸ p)) φ
      ((algebraMap _ _).comp (Ideal.Quotient.mk p)) (fun a => hφ a) (fun a => ?_) P j s hsj hyj)
    rw [RingHom.comp_apply, IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.PushforwardInIntegralClosure
