import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.IntegralClosureIdealCoefficientMaps
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.TrivialPropositions
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.GlobalBlowupProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.AdmissibleIdealProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.NormalizationFiniteness
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.ModelProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.TaylorExpansionStability
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.FiniteNormalization.TaylorExpansion.CoefficientsOnCharts
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.SeriesSubring
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
open Desingularization.SemistableReduction.FiniteNormalization.GlobalBlowup Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra
universe u

section
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {K : Type u} [Field K] [Algebra k K] {σ : Type}

theorem mapsCoeffsInto_integralClosureIdeal_of_isPoint_or_isAffineChart (hB : SpecLocalizationProperties vk) (hIc : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.IntegralClosureProperties vk K) (hL : CoeffSpanFGOfFiniteLevel vk) (hMS : MoveOfLevelMapsToFiniteLevel vk) [Finite σ] (τ : PowerSeriesHom vk K σ)
    {R : Subalgebra vk.integer K} {I : Set K}
    (hR : IsPoint R ∨ GlobalPrincipalization.IsAffineChart R) (hτ : MapsFieldOfDefinitionToPowerSeries vk ⇑τ) (hn : IsNormal R) (hk : MapsCoeffsInto τ R) (hI : I ⊆ R)
    (hIfg : ∃ S : Set K, S.Finite ∧ span R S = span R I)
    (h : ∀ f ∈ I, HasCoeffsIn (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R I) (τ f)) : MapsCoeffsInto τ (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R I) := by
  intro f hf d
  have hfR : f ∈ R := (hIc.sub hn hI hf).1
  rw [hIc.val]
  intro O hO hRO
  obtain ⟨hOloc, -, hOp⟩ := hB.val hO
  have hkO : ∀ r ∈ R, HasCoeffsIn (O : Set K) (τ r) := fun r hr d => hRO (hk r hr d)
  obtain ⟨T, hTsubI, hTfin, hTspan⟩ := hB.fin_span hIfg hI
  obtain ⟨g, -, hgspan⟩ := hOp (insert 0 T) (hTfin.insert 0) ⟨0, Set.mem_insert _ _⟩
  have hIO : span O I = span O {g} := by
    rw [← hgspan]
    change ((Submodule.span O I : Set K)) = Submodule.span O (insert 0 T)
    congr 1
    refine le_antisymm (Submodule.span_le.2 fun i hi => ?_) (Submodule.span_le.2 ?_)
    · have h1 : i ∈ span R T := by rw [hTspan]; exact Submodule.subset_span hi
      exact Submodule.span_mono (Set.subset_insert _ _) (mem_span_of_le_of_mem_span hRO h1)
    · rintro t (rfl | ht)
      · exact Submodule.zero_mem _
      · exact Submodule.subset_span (hTsubI ht)
  have hiclO : ∀ y ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R I, y ∈ span O {g} := fun y hy => hIO ▸ (hIc.val.1 hy O hO hRO)
  by_cases hg : g = 0
  · have hf0 : f = 0 := by
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (hiclO f hf)
      rw [← ha, hg, smul_zero]
    rw [hf0, map_zero, map_zero]; exact Submodule.zero_mem _
  have divO : ∀ y ∈ span O {g}, y / g ∈ O := by
    intro y hy
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
    rw [Subalgebra.smul_def, smul_eq_mul, mul_div_assoc, div_self hg, mul_one]; exact a.2
  have hIg : ∀ i ∈ I, HasCoeffsIn (O : Set K) (C g⁻¹ * τ i) := fun i hi d => by
    rw [coeff_C_mul, inv_mul_eq_div]; exact divO _ (hiclO _ (h i hi d))
  have hE := hasCoeffsIn_C_inv_pow_mul_of_mem_span_pow (R := R) τ hkO hIg
  obtain ⟨e0, he0⟩ := exists_coeff_forall_mem_span_coeff hB hL hR hRO hO (hMS τ hτ f) (hk f hfR)
  set b := coeff e0 (τ f) with hbdef
  suffices hb : b / g ∈ O by
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (he0 d)
    rw [hIO]
    refine Submodule.mem_span_singleton.2 ⟨a * ⟨b / g, hb⟩, ?_⟩
    rw [← ha, Subalgebra.smul_def, Subalgebra.smul_def, smul_eq_mul, smul_eq_mul, Subalgebra.coe_mul]
    field_simp
  by_contra hb
  have hb0 : b ≠ 0 := fun h0 => hb (by rw [h0, zero_div]; exact O.zero_mem)
  have hβ : g / b ∈ nonunitsIn O := by
    refine ⟨?_, ?_⟩
    · rcases hO (b / g) with h1 | h1
      · exact absurd h1 hb
      · rwa [inv_div] at h1
    · rintro ⟨-, -, h3⟩; rw [inv_div] at h3; exact hb h3
  obtain ⟨n, c, -, hc, heq⟩ := hf
  set H1 : MvPowerSeries σ K := C b⁻¹ * τ f with hH1
  have hH1c : HasCoeffsIn (O : Set K) H1 := fun d => by
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (he0 d)
    rw [hH1, coeff_C_mul, ← ha, Subalgebra.smul_def, smul_eq_mul]
    rw [show b⁻¹ * ((a : K) * b) = a by field_simp]; exact a.2
  have hH1e0 : coeff e0 H1 = 1 := by rw [hH1, coeff_C_mul]; exact inv_mul_cancel₀ hb0
  have term : ∀ i ∈ Finset.range n, -(C (b⁻¹ ^ n) * (τ (c (n - i)) * τ f ^ i)) =
      C (-(g / b) ^ (n - i)) * ((C (g⁻¹ ^ (n - i)) * τ (c (n - i))) * H1 ^ i) := by
    intro i hi
    obtain ⟨m, hm⟩ : ∃ m, n = m + i := ⟨n - i, (Nat.sub_add_cancel (Finset.mem_range.1 hi).le).symm⟩
    have hmi : n - i = m := by omega
    rw [hmi, hm]
    have hs : b⁻¹ ^ (m + i) = (g / b) ^ m * g⁻¹ ^ m * b⁻¹ ^ i := by
      rw [pow_add, div_pow, inv_pow, inv_pow, inv_pow]; field_simp
    rw [hs, hH1]
    simp only [map_mul, map_neg, map_pow, mul_pow]
    ring
  have hτeq : τ f ^ n + ∑ i ∈ Finset.range n, τ (c (n - i)) * τ f ^ i = 0 := by
    have := congrArg τ heq
    simpa only [map_add, map_sum, map_mul, map_pow, map_zero] using this
  have key : H1 ^ n = ∑ i ∈ Finset.range n,
      C (-(g / b) ^ (n - i)) * ((C (g⁻¹ ^ (n - i)) * τ (c (n - i))) * H1 ^ i) := by
    rw [← Finset.sum_congr rfl term, Finset.sum_neg_distrib, ← Finset.mul_sum]
    have h2 : τ f ^ n = -∑ i ∈ Finset.range n, τ (c (n - i)) * τ f ^ i := eq_neg_of_add_eq_zero_left hτeq
    rw [hH1, mul_pow, ← map_pow, h2]; ring
  refine false_of_isUnitIn_coeff_of_pow_mem_nonunitsIn hB hOloc hH1c e0 (by rw [hH1e0]; exact ⟨O.one_mem, one_ne_zero, by
    rw [inv_one]; exact O.one_mem⟩) n _ (fun d => ?_) key
  rw [← mem_span_nonunitsIn_iff hB hOloc, map_sum]
  refine Submodule.sum_mem _ fun i hi => ?_
  rw [coeff_C_mul]
  have hP : HasCoeffsIn (O : Set K) ((C (g⁻¹ ^ (n - i)) * τ (c (n - i))) * H1 ^ i) :=
    hasCoeffsIn_mul (O := O.toSubring) (hE _ _ (hc _))
      ((mem_seriesSubring (O := O.toSubring)).1 (pow_mem ((mem_seriesSubring (O := O.toSubring)).2 hH1c) i))
  have hpos : 0 < n - i := Nat.sub_pos_of_lt (Finset.mem_range.1 hi)
  have hβn : -(g / b) ^ (n - i) ∈ Submodule.span O (nonunitsIn O) := by
    refine Submodule.neg_mem _ ?_
    obtain ⟨m, hm⟩ : ∃ m, n - i = m + 1 := ⟨n - i - 1, by omega⟩
    rw [hm, pow_succ]
    have := Submodule.smul_mem (Submodule.span O (nonunitsIn O)) (⟨(g / b) ^ m, ?_⟩ : O)
      (Submodule.subset_span hβ)
    · rwa [Subalgebra.smul_def, smul_eq_mul] at this
    · exact O.pow_mem hβ.1 m
  have := Submodule.smul_mem (Submodule.span O (nonunitsIn O)) (⟨_, hP d⟩ : O) hβn
  rwa [Subalgebra.smul_def, smul_eq_mul, mul_comm] at this

end
end Desingularization.SemistableReduction.FiniteNormalization.TaylorExpansion.CoefficientsOnCharts
