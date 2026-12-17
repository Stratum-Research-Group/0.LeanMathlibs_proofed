import Desingularization.SemistableReduction.StableCharts.CenteredPoints
import Desingularization.SemistableReduction.StableCharts.HenselianIdentityPrinciple
open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.ExistsChartTowerInvertingActions
open Desingularization.HenselianFunctions.IsHenselianFunction

section
variable {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F]
variable {B B₀ B' B₀' B'' B₀'' : Type u} [CommRing B] [CommRing B₀] [CommRing B'] [CommRing B₀']
  [CommRing B''] [CommRing B₀'']

def IsHenselianMap (J : Ideal B) (J' : Ideal B') (κ : B₀ →+* B) (κ' : B₀' →+* B') (Ξ : (B →+* F) → (B' →+* F)) :
    Prop :=
  ∃ τ : B' →+* B ⧸ J, (∀ b a, Ideal.Quotient.mk J a = τ b → Desingularization.HenselianFunctions.IsHenselianFunctionWithResidue J (fun π => Ξ π b) a) ∧
    (∀ b ∈ J', τ b = 0) ∧ ∀ c, ∃ c', τ (κ' c) = Ideal.Quotient.mk J (κ c')

theorem isHenselianFunction_comp_of_isHenselianMap {J : Ideal B} {J' : Ideal B'} {κ : B₀ →+* B} {κ' : B₀' →+* B'}
    {Ξ : (B →+* F) → (B' →+* F)} (hΞ : IsHenselianMap J J' κ κ' Ξ) {f : (B' →+* F) → F} (hf : Desingularization.HenselianFunctions.IsHenselianFunction J' f) :
    Desingularization.HenselianFunctions.IsHenselianFunction J (fun π => f (Ξ π)) := by
  obtain ⟨τ, h1, h2, -⟩ := hΞ
  obtain ⟨b, hb⟩ := hf
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (τ b)
  exact ⟨a, ((Desingularization.HenselianFunctions.henselian_function_axioms.2.2.2 B F J) B' J' Ξ τ h1 h2).2 f b a hb ha⟩

theorem isHenselianFunction_apply_of_isHenselianMap {J : Ideal B} {J' : Ideal B'} {κ : B₀ →+* B} {κ' : B₀' →+* B'}
    {Ξ : (B →+* F) → (B' →+* F)} (hΞ : IsHenselianMap J J' κ κ' Ξ) (b : B') : Desingularization.HenselianFunctions.IsHenselianFunction J (fun π => Ξ π b) := by
  obtain ⟨τ, h1, -, -⟩ := hΞ
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (τ b)
  exact ⟨a, h1 b a ha⟩

theorem exists_isHenselianFunctionWithResidue_apply_const {J : Ideal B} {J' : Ideal B'} {κ : B₀ →+* B} {κ' : B₀' →+* B'}
    {Ξ : (B →+* F) → (B' →+* F)} (hΞ : IsHenselianMap J J' κ κ' Ξ) (c : B₀') :
    ∃ c', Desingularization.HenselianFunctions.IsHenselianFunctionWithResidue J (fun π => Ξ π (κ' c)) (κ c') := by
  obtain ⟨τ, h1, -, h3⟩ := hΞ
  obtain ⟨c', hc'⟩ := h3 c
  exact ⟨c', h1 _ _ hc'.symm⟩

theorem isHenselianMap_comp {J : Ideal B} {J' : Ideal B'} {J'' : Ideal B''} {κ : B₀ →+* B} {κ' : B₀' →+* B'}
    {κ'' : B₀'' →+* B''} {Ξ : (B →+* F) → (B' →+* F)} {Ξ' : (B' →+* F) → (B'' →+* F)}
    (h : IsHenselianMap J J' κ κ' Ξ) (h' : IsHenselianMap J' J'' κ' κ'' Ξ') : IsHenselianMap J J'' κ κ'' (fun π => Ξ' (Ξ π)) := by
  obtain ⟨τ, h1, h2, h3⟩ := h
  obtain ⟨τ', h1', h2', h3'⟩ := h'
  have hc := (Desingularization.HenselianFunctions.henselian_function_axioms.2.2.2 B F J) B' J' Ξ τ h1 h2
  refine ⟨(Ideal.Quotient.lift J' τ h2).comp τ', fun b a ha => ?_, fun b hb => ?_, fun c => ?_⟩
  · obtain ⟨a', ha'⟩ := Ideal.Quotient.mk_surjective (τ' b)
    refine hc.2 (fun π' => Ξ' π' b) a' a (h1' b a' ha') ?_
    rw [ha, RingHom.comp_apply, ← ha', Ideal.Quotient.lift_mk]
  · rw [RingHom.comp_apply, h2' b hb, map_zero]
  · obtain ⟨c', hc'⟩ := h3' c
    obtain ⟨c'', hc''⟩ := h3 c'
    exact ⟨c'', by rw [RingHom.comp_apply, hc', Ideal.Quotient.lift_mk, hc'']⟩

theorem isHenselianMap_precomp_ringHom {J : Ideal B} {J' : Ideal B'} {κ : B₀ →+* B} {κ' : B₀' →+* B'} (φ : B' →+* B)
    (hJ : ∀ b ∈ J', φ b ∈ J) (hκ : ∀ c, ∃ c', φ (κ' c) = κ c') :
    IsHenselianMap J J' κ κ' (fun π : B →+* F => π.comp φ) := by
  refine ⟨(Ideal.Quotient.mk J).comp φ, fun b a ha => ?_, fun b hb => ?_, fun c => ?_⟩
  · exact Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_of_sub_mem (Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_apply (I := J) (F := F) (φ b)) (Ideal.Quotient.eq.1 ha.symm)
  · rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
    exact hJ b hb
  · obtain ⟨c', hc'⟩ := hκ c
    exact ⟨c', by rw [RingHom.comp_apply, hc']⟩

end
end Desingularization.SemistableReduction.FormalFlows.ExistsChartTowerInvertingActions
