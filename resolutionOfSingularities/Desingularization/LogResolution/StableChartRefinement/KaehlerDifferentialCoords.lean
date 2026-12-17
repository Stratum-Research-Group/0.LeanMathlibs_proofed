import Desingularization.LogResolution.StableChartRefinement.DerivationExtensionClosure
import Desingularization.LogResolution.StableChartRefinement.AdjoinTupleCenterRing
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.DerivationExtension
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.LocalUniformizationCharts Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.LogJacobian

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem kaehlerD_eq_sum_smul_kaehlerD_coordInField (hD : DualDerivationsExistUnique k Ω w) {K : IntermediateField k Ω} (C : ValuationChart w K)
    {d : C.CoordinateIndex → Derivation k K Ω} (hd : C.IsDualDerivations d) (c : C.CoordinateIndex → K → K)
    (hc : ∀ l f, (c l f : Ω) = d l f / C.logNormalizer l) (f : K) :
    KaehlerDifferential.D k K f = ∑ l, c l f • KaehlerDifferential.D k K (coordInField C l) := by
  rw [← sub_eq_zero]
  refine (Module.forall_dual_apply_eq_zero_iff K _).1 fun φ => ?_
  let D₁ : Derivation k K K := φ.compDer (KaehlerDifferential.D k K)
  let D₂ : Derivation k K Ω := (Algebra.linearMap K Ω).compDer D₁
  have h2 : ∀ g, D₂ g = ((φ (KaehlerDifferential.D k K g) : K) : Ω) := fun _ => rfl
  have hsp := ((hD K C).2 d hd).2.2.2.2 D₂ (coordInField C) (fun _ => rfl) f
  rw [map_sub, map_sum, sub_eq_zero]
  apply Subtype.ext
  rw [← h2, hsp]
  push_cast
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [LinearMap.map_smul, smul_eq_mul, IntermediateField.coe_mul, hc, ← h2]
  ring

theorem apply_algHom_eq_sum_mul_apply_coordInField (hD : DualDerivationsExistUnique k Ω w) {K : IntermediateField k Ω} (C : ValuationChart w K)
    {d : C.CoordinateIndex → Derivation k K Ω} (hd : C.IsDualDerivations d) (c : C.CoordinateIndex → K → K)
    (hc : ∀ l f, (c l f : Ω) = d l f / C.logNormalizer l) {E : IntermediateField k Ω} (P : K →ₐ[k] Ω)
    (hPE : ∀ f, P f ∈ E) (D : Derivation k E Ω) (f : K) :
    D ⟨P f, hPE f⟩ = ∑ l, P (c l f) * D ⟨P (coordInField C l), hPE _⟩ := by
  let Pe : K →ₐ[k] E := P.codRestrict E.toSubalgebra hPE
  have hPe : ∀ g, Pe g = ⟨P g, hPE g⟩ := fun _ => rfl
  letI : Algebra K E := Pe.toRingHom.toAlgebra
  have hal : ∀ g, algebraMap K E g = ⟨P g, hPE g⟩ := fun _ => rfl
  haveI : IsScalarTower k K E := IsScalarTower.of_algebraMap_eq fun c => by
    apply Subtype.ext
    show algebraMap k Ω c = P (algebraMap k K c)
    rw [P.commutes]
  have hkc := kaehlerD_eq_sum_smul_kaehlerD_coordInField hD C hd c hc f
  have hm := congrArg (KaehlerDifferential.map k k K E) hkc
  rw [KaehlerDifferential.map_D, map_sum] at hm
  have hL := congrArg D.liftKaehlerDifferential hm
  rw [Derivation.liftKaehlerDifferential_comp_D, map_sum, hal] at hL
  rw [hL]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [LinearMap.map_smul, KaehlerDifferential.map_D, ← algebraMap_smul E, LinearMap.map_smul,
    Derivation.liftKaehlerDifferential_comp_D, hal, hal, Algebra.smul_def]
  rfl

end Desingularization.LogResolution.PushedBall.DerivationExtension
