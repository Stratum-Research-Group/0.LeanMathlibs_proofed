import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.CoherenceAtChartsAndPoints
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.GoingDownHeightOne
import Desingularization.SemistableReduction.LogChartAlgebra.NormalIntersectionHeightOne
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals
namespace DiscreteBaseLocalization
variable {k : Type u} [Field k]

variable {vk : Valuation k ℝ≥0} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem specLocalization_of_isDiscreteBase (hN : IsDiscreteBase vk) : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties vk := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.specLocalizationProperties_of_isCoherentAtChartsAndPoints k (isCoherentAtChartsAndPoints_of_isDiscreteBase hN)

variable {K : Type u} [Field K] [Algebra k K]

theorem mem_localizationAt_of_mul_eq {R : Subalgebra vk.integer K} {P : Ideal R} (a b : R) (hb : b ∉ P) (x : K) (h : x * b = a) :
    x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt R P := by
  have hb0 : (b : K) ≠ 0 := fun h0 => hb (by
    rw [show b = 0 from Subtype.ext h0]; exact P.zero_mem)
  have : x = a * (b : K)⁻¹ := by rw [← h, mul_inv_cancel_right₀ hb0]
  rw [this]
  exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl a.2)) (Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩))

theorem exists_mul_eq_of_mem_localizationAt {A : Subalgebra vk.integer K} {p : Ideal A} (hp : p.IsPrime) {x : K}
    (hx : x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) : ∃ a b : A, b ∉ p ∧ x * b = a := by
  obtain ⟨a, b, hb, rfl⟩ := (Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.mem_localizationAt_iff hp).1 hx
  have hb0 : (b : K) ≠ 0 := fun h => hb (by rw [show b = 0 from Subtype.ext h]; exact p.zero_mem)
  exact ⟨a, b, hb, div_mul_cancel₀ _ hb0⟩

theorem principalIdealTheoremAtPoint_of_isDiscreteBase (hN : IsDiscreteBase vk) : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.PrincipalIdealTheoremAtPoint vk := by
  intro K _ _ R hR f _ P hP
  have : IsNoetherianRing R := hN.isNoetherianRing_of_isPoint R hR
  exact Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ P hP

theorem localizationHeightLeOneIsRankOne_of_isDiscreteBase (hN : IsDiscreteBase vk) : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalizationHeightLeOneIsRankOne vk := by
  classical
  intro K _ _ R hR P hPp hh hP0
  have i2 : IsNoetherianRing R := hN.isNoetherianRing_of_isPoint R hR
  have i3 : IsFractionRing R K := ((specLocalization_of_isDiscreteBase hN).pt hR).2.2.2.2.1
  have i4 : IsIntegrallyClosed R := ((specLocalization_of_isDiscreteBase hN).pt hR).2.2.2.2.2.1
  obtain ⟨y, hyP, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP0
  have hval : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsValuationSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt R P) := by
    intro x
    obtain ⟨a, b, hb, h | h⟩ := Desingularization.SemistableReduction.LevelSubrings.HeightOneLocalization.exists_mul_eq_or_inv_mul_eq_of_height_le_one (F := K) P hh hP0 x
    · exact Or.inl (mem_localizationAt_of_mul_eq a b hb x h)
    · exact Or.inr (mem_localizationAt_of_mul_eq a b hb _ h)
  have hyK : (y : K) ≠ 0 := fun h => hy0 (Subtype.ext h)
  refine ⟨hval, fun htop => ?_, fun O' _ hO => ?_⟩
  · have hm : (y : K)⁻¹ ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt R P := by rw [htop]; trivial
    obtain ⟨a, b, hb, e⟩ := exists_mul_eq_of_mem_localizationAt hPp hm
    refine hb ?_
    have : b = a * y := Subtype.ext (by
      show (b : K) = (a : K) * (y : K)
      rw [← e]; field_simp)
    rw [this]
    exact P.mul_mem_left a hyP
  · by_cases hEq : O' = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt R P
    · exact Or.inl hEq
    right
    obtain ⟨z, hzO', hzO⟩ : ∃ z ∈ O', z ∉ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt R P := by
      by_contra hcon
      push Not at hcon
      exact hEq (le_antisymm hcon hO)
    have hz0 : z ≠ 0 := fun h => hzO (h ▸ Subalgebra.zero_mem _)
    obtain ⟨a, b, hb, e⟩ := exists_mul_eq_of_mem_localizationAt hPp ((hval z).resolve_left hzO)
    have hb0 : (b : K) ≠ 0 := fun h0 => hb (by rw [show b = 0 from Subtype.ext h0]; exact P.zero_mem)
    have haP : a ∈ P := by
      by_contra h
      refine hzO (mem_localizationAt_of_mul_eq b a h z ?_)
      rw [← e]; field_simp
    have ha0 : (a : K) ≠ 0 := by rw [← e]; exact mul_ne_zero (inv_ne_zero hz0) hb0
    have hainv : (a : K)⁻¹ ∈ O' := by
      have : (a : K)⁻¹ = z * (b : K)⁻¹ := by rw [← e]; field_simp
      rw [this]
      exact O'.mul_mem hzO' (hO (Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)))
    rw [eq_top_iff]
    intro t _
    rcases hval t with ht | ht
    · exact hO ht
    by_cases ht0 : t = 0
    · rw [ht0]; exact O'.zero_mem
    obtain ⟨c, d, hd, e2⟩ := exists_mul_eq_of_mem_localizationAt hPp ht
    have hd0 : (d : K) ≠ 0 := fun h0 => hd (by rw [show d = 0 from Subtype.ext h0]; exact P.zero_mem)
    have hc0 : c ≠ 0 := by
      intro h
      have : (c : K) = 0 := by rw [h]; rfl
      rw [← e2] at this
      exact mul_ne_zero (inv_ne_zero ht0) hd0 this
    obtain ⟨n, s, u, hs, e3⟩ := Desingularization.SemistableReduction.LevelSubrings.HeightOneLocalization.exists_mul_pow_eq_mul_of_height_le_one P hh c a hc0 haP
    have hs0 : (s : K) ≠ 0 := fun h0 => hs (by rw [show s = 0 from Subtype.ext h0]; exact P.zero_mem)
    have e3' : (s : K) * (a : K) ^ n = (c : K) * (u : K) := congrArg Subtype.val e3
    have h1 : (d : K) = t * (c : K) := by rw [← e2]; field_simp
    have h2 : t = (d : K) * (u : K) * (s : K)⁻¹ * ((a : K)⁻¹) ^ n := by
      calc t = t * ((s : K) * (a : K) ^ n) * ((s : K)⁻¹ * ((a : K)⁻¹) ^ n) := by
            rw [mul_assoc, inv_pow, mul_mul_mul_comm, mul_inv_cancel₀ hs0, mul_inv_cancel₀ (pow_ne_zero n ha0), one_mul, mul_one]
        _ = t * ((c : K) * (u : K)) * ((s : K)⁻¹ * ((a : K)⁻¹) ^ n) := by rw [e3']
        _ = (d : K) * (u : K) * (s : K)⁻¹ * ((a : K)⁻¹) ^ n := by rw [h1]; ring
    rw [h2]
    have hin : ∀ r : R, (r : K) ∈ O' := fun r => hO (Algebra.subset_adjoin (Or.inl r.2))
    exact O'.mul_mem (O'.mul_mem (O'.mul_mem (hin d) (hin u)) (hO (Algebra.subset_adjoin (Or.inr ⟨s, hs, rfl⟩))))
      (O'.pow_mem hainv n)

theorem pointEqInterHeightOneLocalizations_of_isDiscreteBase (hN : IsDiscreteBase vk) : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.PointEqInterHeightOneLocalizations vk := by
  intro K _ _ R x hR hx
  have i2 : IsNoetherianRing R := hN.isNoetherianRing_of_isPoint R hR
  have i3 : IsFractionRing R K := ((specLocalization_of_isDiscreteBase hN).pt hR).2.2.2.2.1
  have i4 : IsIntegrallyClosed R := ((specLocalization_of_isDiscreteBase hN).pt hR).2.2.2.2.2.1
  obtain ⟨a, ha⟩ := Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.normalEqInfLocalizationsHeightOne R K x fun q hq hq1 => exists_mul_eq_of_mem_localizationAt hq (hx q hq hq1)
  rw [ha]
  exact a.2

end DiscreteBaseLocalization

theorem principalIdealTheoremAtPoint_atAllLevels : IsTrueOnDiscreteSubfieldsOver.{u} fun _ _ vk _ => Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.PrincipalIdealTheoremAtPoint vk :=
  fun _ _ _ _ L => DiscreteBaseLocalization.principalIdealTheoremAtPoint_of_isDiscreteBase (isDiscreteBase_discreteSubfieldOver L)

theorem localizationHeightLeOneIsRankOne_atAllLevels : IsTrueOnDiscreteSubfieldsOver.{u} fun _ _ vk _ => Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalizationHeightLeOneIsRankOne vk :=
  fun _ _ _ _ L => DiscreteBaseLocalization.localizationHeightLeOneIsRankOne_of_isDiscreteBase (isDiscreteBase_discreteSubfieldOver L)

theorem pointEqInterHeightOneLocalizations_atAllLevels : IsTrueOnDiscreteSubfieldsOver.{u} fun _ _ vk _ => Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.PointEqInterHeightOneLocalizations vk :=
  fun _ _ _ _ L => DiscreteBaseLocalization.pointEqInterHeightOneLocalizations_of_isDiscreteBase (isDiscreteBase_discreteSubfieldOver L)

end Desingularization.SemistableReduction.LevelIdeals
