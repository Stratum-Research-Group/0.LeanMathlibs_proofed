import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.UniversalAmbientField
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.LocalUniformizationCriterion
open scoped NNReal

namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussExtensionTransfer.ThicknessInvariance

open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts

universe u

theorem isThick_of_ringEquiv {p : ℕ} {H K : Type u} [Field H] [Field K] {vH : Valuation H ℝ≥0} {vK : Valuation K ℝ≥0}
    (e : H ≃+* K) (he : ∀ y, vK (e y) = vH y) (h : Desingularization.LogResolution.ThickLocalUniformization.IsThick p vH) : Desingularization.LogResolution.ThickLocalUniformization.IsThick p vK := by
  intro m b hb
  have hb' : Desingularization.LogResolution.ThickLocalUniformization.IsPIndependent p (fun i => e.symm (b i)) := by
    intro a ha i
    have h1 : ∑ i, b i * (e (a i)) ^ p = 0 := by
      have := congrArg e ha
      simpa [map_sum, map_mul, map_pow] using this
    have := hb (fun i => e (a i)) h1 i
    simpa using this
  obtain ⟨c, hc, hcb⟩ := h m _ hb'
  refine ⟨c, hc, fun a i => ?_⟩
  have h2 := hcb (fun j => e.symm (a j)) i
  have e1 : ∀ y, vH (e.symm y) = vK y := fun y => by rw [← he, RingEquiv.apply_symm_apply]
  have e2 : (∑ j, e.symm (b j) * e.symm (a j) ^ p) = e.symm (∑ j, b j * a j ^ p) := by
    simp [map_sum, map_mul, map_pow]
  rw [e2, e1, e1] at h2
  exact h2

theorem trdeg_lt_alephZero_of_essFiniteType {k K : Type u} [Field k] [Field K] [Algebra k K] (hK : Algebra.EssFiniteType k K) :
    Algebra.trdeg k K < Cardinal.aleph0 := by
  have : Algebra.IsAlgebraic (Algebra.EssFiniteType.subalgebra k K) K :=
    IsLocalization.isAlgebraic K (Algebra.EssFiniteType.submonoid k K)
  have := Algebra.IsAlgebraic.trdeg_le_cardinalMk (R := k) (A := K)
    (s := (Algebra.EssFiniteType.finset k K : Set K))
  exact lt_of_le_of_lt (by simpa using this) Cardinal.natCast_lt_aleph0

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussExtensionTransfer.ThicknessInvariance

namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussExtensionTransfer

open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions

universe u

theorem localMonomializationOverGroundOfCharP_of_fFiniteCharPos (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] : LocalMonomializationOverGroundOfCharP k := by
  classical
  intro hE Ω _ _ _ _ g K₀ _hG Q hTh A hAff Ψ hΨ
  set p := ringExpChar k with hp
  obtain ⟨hpP, hcP⟩ := Desingularization.LogResolution.ringExpChar_prime_and_charP_of_one_lt k Desingularization.LogResolution.FFiniteCharPos.pos
  have : Fact p.Prime := ⟨hpP⟩
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  have hk : ∀ c : PrimeField Ω, algebraMap (PrimeField Ω) Ω c ∈ (⊥ : Subfield Ω) := fun c => c.2
  set κ' := Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.movedGround g Q with hκ'
  set L := Q.fieldRange with hL
  have hpΩ : ringExpChar Ω = p := Desingularization.LogResolution.ringExpChar_eq_of_algebra k Ω
  by_cases htriv : ∀ f ∈ L, f ≠ 0 → normValuation Ω f = 1
  · exact localUniformizationOfTrivialValuation_of_charP p hk κ' L ⟨A, hAff⟩ htriv A hAff Ψ hΨ
  push Not at htriv
  obtain ⟨f₀, hf₀L, hf₀0, hf₀1⟩ := htriv
  have hκL : ∀ c : κ', algebraMap κ' Ω c ∈ L.toSubfield := fun c => hAff.le_toSubalgebra (hAff.ground_subset _ c.2)
  let L' : IntermediateField κ' Ω := L.toSubfield.toIntermediateField hκL
  have hL' : (L' : Set Ω) = L := rfl
  have : CharP κ' p := (κ'.subtype).charP Subtype.val_injective p
  obtain ⟨_, hfin⟩ := hAff.1.2.1
  have : ExpChar κ' p := ExpChar.prime hpP
  have hfin' : (frobenius κ' p).Finite := by
    rw [← Desingularization.LogResolution.frobenius_congr_expChar κ' hpΩ]; exact hfin
  have : Desingularization.LogResolution.FrobeniusFinite κ' := (Desingularization.LogResolution.FrobeniusFinite.iff_finite_frobenius κ' p).2 hfin'
  have : Desingularization.LogResolution.FFiniteCharPos κ' := Desingularization.LogResolution.FFiniteCharPos.of_charP_of_frobeniusFinite κ' p
  have hEss : Algebra.EssFiniteType κ' L' := AffineModelMonomials.essFiniteType_of_isAffineModel hk hL' hAff
  obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.1 (ThicknessInvariance.trdeg_lt_alephZero_of_essFiniteType hEss)
  have hV : Desingularization.IsRankOneFunctionFieldValuation κ' (Desingularization.restrict (normValuation Ω) L') := by
    refine ⟨hEss, AffineModelMonomials.restrict_algebraMap_eq_one_of_isAffineModel hAff, ⟨f₀, hf₀L⟩, ?_, hf₀1⟩
    show normValuation Ω f₀ ≠ 0
    simpa using hf₀0
  let e : L ≃+* L' :=
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun x => ⟨x.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  have hThick : Desingularization.LogResolution.ThickLocalUniformization.IsThick (ringExpChar κ') (Desingularization.restrict (normValuation Ω) L') := by
    have h1 : ringExpChar κ' = ringExpChar Ω := (Desingularization.LogResolution.ringExpChar_eq_of_algebra κ' Ω).symm
    rw [h1]
    exact ThicknessInvariance.isThick_of_ringEquiv e (fun _ => rfl) hTh
  have hPlus := hE m κ' m le_rfl L' (Desingularization.restrict (normValuation Ω) L') hV hThick hm
  exact ((localUniformizationOverGroundIff_of_charP p hk κ' L L' hL' ⟨A, hAff⟩).1 hPlus) A hAff Ψ hΨ

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussExtensionTransfer
