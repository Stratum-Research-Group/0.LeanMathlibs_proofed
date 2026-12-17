import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.AppendedGenerators
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ResidueCharNonUnit
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SplitChartBlowup

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates

variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]

theorem sncOfSncSubfamilyOnSplitChart : SncOfSncSubfamilyOnSplitChart.{u} p := by
  classical
  intro K _ _ _ π m D S A' R₁ r₁ b Q' Q₁' e α₁ β₁ hsplit ⟨T'⟩ hbd ⟨T₁⟩ hbd₁ hR₁ hαN hsnc
  have hp : Nat.Prime p.p := Fact.out
  have hpu : ¬ IsUnit ((p : ℕ) : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) := ResidueCharacteristic.not_isUnit_residueChar p
  have hM := chartMonomialExpansionProperties_powerSeriesBaseRing.{u} p
  have hG := chartPointGoodAndSncIffFree_powerSeriesBaseRing.{u} p hM
  have hα' : unitMonomial e (Fin.append α₁ 0) ∈ nonUnitsIn R₁ := by
    rw [unitMonomial_append, unitMonomial_zero, mul_one]; exact hαN
  obtain ⟨n, t, htQ, htN, htgen, htind⟩ :=
    ((hG K π (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.restrictDivisors D S) A' p Q₁' _ α₁ β₁ hp hpu T₁ hbd₁ R₁ hR₁ hαN).2.2).1 hsnc
  refine ((hG K π D A' p Q' e _ _ hp hpu T' hbd R₁ hR₁ hα').2.2).2 ?_
  have hAR : A' ≤ R₁ := by
    obtain ⟨P, -, rfl⟩ := hR₁; exact fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hmem : ∀ q ∈ Q', unitMonomial e q ∈ R₁ := fun q hq =>
    hAR (T'.emem q hq)
  have h5 := (hM K A' p Q' e _ _ hp hpu T' R₁ hR₁ hα').2.2.2.2.1
  have hshift : ∀ x, IsUnitIn R₁ (unitMonomial e x) → ∃ f ∈ Q', IsUnitIn R₁ (unitMonomial e f) ∧ x + f ∈ Q' := fun x hx =>
    Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.FreeModuloUnitsSplitting.exists_add_mem_of_isUnitIn_unitMonomial T'.toric.2.2 h5 x hx
  have he₂R : ∀ j : Fin b, ((e (Fin.natAdd r₁ j) : Kˣ) : K) ∈ R₁ := fun j => by
    have := hmem _ (single_natAdd_mem hsplit j zero_le_one)
    rwa [unitMonomial_single, zpow_one] at this
  set B : Finset (Fin b) := Finset.univ.filter (fun j : Fin b => ((e (Fin.natAdd r₁ j) : Kˣ) : K) ∈ nonUnitsIn R₁) with hBdef
  have hBiff : ∀ j, j ∈ B ↔ ((e (Fin.natAdd r₁ j) : Kˣ) : K) ∈ nonUnitsIn R₁ := fun j => by simp [hBdef]
  set eB : Fin B.card → Fin b := fun k => (B.equivFin.symm k : Fin b) with heBdef
  have hinj : Function.Injective eB := fun k k' h => B.equivFin.symm.injective (Subtype.ext h)
  have hmemB : ∀ k, eB k ∈ B := fun k => (B.equivFin.symm k).2
  have hsurj : ∀ j ∈ B, ∃ k, eB k = j := fun j hj => ⟨B.equivFin ⟨j, hj⟩, by simp [heBdef]⟩
  have hunit₂ : ∀ y : Fin b → ℤ, (∀ j ∈ B, y j = 0) →
      IsUnitIn R₁ (unitMonomial (fun j => e (Fin.natAdd r₁ j)) y) := by
    intro y hy
    rw [unitMonomial_eq_prod]
    refine isUnitIn_prod _ _ fun j _ => ?_
    by_cases hj : j ∈ B
    · rw [hy j hj, zpow_zero]; exact isUnitIn_one _
    · exact isUnitIn_zpow (isUnitIn_of_not_mem_nonUnitsIn (he₂R j) (fun h => hj ((hBiff j).2 h))) _
  have hsp : ∀ x : Fin (r₁ + b) → ℤ, unitMonomial e x = unitMonomial (fun i => e (Fin.castAdd b i)) (fun i => x (Fin.castAdd b i)) *
      unitMonomial (fun j => e (Fin.natAdd r₁ j)) (fun j => x (Fin.natAdd r₁ j)) := fun x => by
    simp only [unitMonomial_eq_prod]; rw [Fin.prod_univ_add]
  refine ⟨n + B.card, appendedGenerators t eB, fun i => ?_, fun i => ?_, fun a ha => ?_, fun c c' bb bb' hbu hbu' heq => ?_⟩
  · refine Fin.addCases (fun i₀ => ?_) (fun k => ?_) i
    · simp only [appendedGenerators, Fin.append_left]
      rw [hsplit]
      refine ⟨by simpa [Fin.append_left] using htQ i₀, fun j => by simp [Fin.append_right]⟩
    · simp only [appendedGenerators, Fin.append_right]; exact single_natAdd_mem hsplit _ zero_le_one
  · refine Fin.addCases (fun i₀ => ?_) (fun k => ?_) i
    · simp only [appendedGenerators, Fin.append_left]
      rw [unitMonomial_append, unitMonomial_zero, mul_one]; exact htN i₀
    · simp only [appendedGenerators, Fin.append_right]
      rw [unitMonomial_single, zpow_one]; exact (hBiff _).1 (hmemB k)
  · have ha' := (hsplit a).1 ha
    obtain ⟨b₁, hb₁U, c₁, hc₁⟩ := htgen _ ha'.1
    refine ⟨Fin.append b₁ (fun j => if j ∈ B then 0 else a (Fin.natAdd r₁ j)), ?_,
      Fin.append c₁ (fun k => (a (Fin.natAdd r₁ (eB k))).toNat), ?_⟩
    · rw [unitMonomial_append]; exact isUnitIn_mul hb₁U (hunit₂ _ (fun j hj => by simp [hj]))
    · funext x
      refine Fin.addCases (fun i => ?_) (fun j => ?_) x
      · rw [Pi.add_apply, sum_smul_appendedGenerators_castAdd, Fin.append_left]
        simp only [Fin.append_left]
        have := congrFun hc₁ i
        rw [this, Pi.add_apply]
      · rw [Pi.add_apply, sum_smul_appendedGenerators_natAdd, Fin.append_right]
        simp only [Fin.append_right]
        by_cases hj : j ∈ B
        · obtain ⟨k₀, rfl⟩ := hsurj _ hj
          rw [if_pos hj, zero_add, Finset.sum_eq_single k₀]
          · simp [Int.toNat_of_nonneg (ha'.2 _)]
          · intro k _ hk; rw [if_neg]; exact fun h => hk (hinj h.symm)
          · intro h; exact absurd (Finset.mem_univ k₀) h
        · rw [if_neg hj, Finset.sum_eq_zero, add_zero]
          intro k _; rw [if_neg]; intro h; exact hj (h ▸ hmemB k)
  · have hz : ∀ x, IsUnitIn R₁ (unitMonomial e x) → ∀ j ∈ B, x (Fin.natAdd r₁ j) = 0 := fun x hx j hj =>
      apply_natAdd_eq_zero_of_isUnitIn hsplit hmem hshift hx ((hBiff j).1 hj)
    have h₂ : ∀ k, c (Fin.natAdd n k) = c' (Fin.natAdd n k) := by
      intro k
      have := congrFun heq (Fin.natAdd r₁ (eB k))
      rw [Pi.add_apply, Pi.add_apply, sum_smul_appendedGenerators_natAdd_of_injective t hinj, sum_smul_appendedGenerators_natAdd_of_injective t hinj,
        hz bb hbu _ (hmemB k), hz bb' hbu' _ (hmemB k)] at this
      exact_mod_cast (by simpa using this)
    have hb₁ : ∀ x, IsUnitIn R₁ (unitMonomial e x) →
        IsUnitIn R₁ (unitMonomial (fun i => e (Fin.castAdd b i)) (fun i => x (Fin.castAdd b i))) := by
      intro x hx
      have hx2 := hunit₂ (fun j => x (Fin.natAdd r₁ j)) (fun j hj => hz x hx j hj)
      have e1 : unitMonomial (fun i => e (Fin.castAdd b i)) (fun i => x (Fin.castAdd b i)) =
          unitMonomial e x * (unitMonomial (fun j => e (Fin.natAdd r₁ j)) (fun j => x (Fin.natAdd r₁ j)))⁻¹ := by
        rw [hsp x, mul_assoc, mul_inv_cancel₀ hx2.2.1, mul_one]
      rw [e1]; exact isUnitIn_mul hx (isUnitIn_inv hx2)
    have h₁ : (fun i => c (Fin.castAdd B.card i)) = (fun i => c' (Fin.castAdd B.card i)) := by
      refine htind _ _ _ _ (hb₁ bb hbu) (hb₁ bb' hbu') ?_
      funext x
      have := congrFun heq (Fin.castAdd b x)
      rw [Pi.add_apply, Pi.add_apply, sum_smul_appendedGenerators_castAdd, sum_smul_appendedGenerators_castAdd] at this
      simpa [Finset.sum_apply] using this
    funext i
    exact Fin.addCases (fun i₀ => congrFun h₁ i₀) (fun k => h₂ k) i

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SplitChartBlowup
