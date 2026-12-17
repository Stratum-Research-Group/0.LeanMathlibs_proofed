import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.MonomialFormChartRingAdjoin
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.AdjoinedChartRings
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationLeOneSubalgebra

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
  {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω}

theorem boundaryCoord_injective (C : ValuationChart w K) : Function.Injective C.x := by
  intro i j hij
  by_contra hne
  have hv : ∀ l, w (C.x l) ≠ 0 := fun l => by simpa using C.boundaryCoord_ne_zero l
  let b : Fin C.r → ℤ := Pi.single i 1 - Pi.single j 1
  have hb : ∀ l, w (C.x l) ^ b l =
      (if l = i then w (C.x l) else 1) / (if l = j then w (C.x l) else 1) := by
    intro l
    simp only [b, Pi.sub_apply, Pi.single_apply]
    split_ifs with h1 h2 h2
    · exact absurd (h1.symm.trans h2) hne
    · simp
    · simp [zpow_neg, div_eq_mul_inv]
    · simp
  have h1 : ∏ l, w (C.x l) ^ b l = 1 := by
    rw [Finset.prod_congr rfl (fun l _ => hb l), Finset.prod_div_distrib, Finset.prod_ite_eq',
      Finset.prod_ite_eq']
    simp only [Finset.mem_univ, if_true]
    rw [hij, div_self (hv j)]
  have h2 := congrFun (C.valIndep.2 b 1 one_ne_zero (by rw [map_one]; exact h1)) i
  simp [b, hne] at h2

noncomputable def chartSubringAdjoin (C : ValuationChart w K) (a : Fin N → Ω) : Subring (supAdjoinRange K a) :=
  Subring.comap ((supAdjoinRange K a).val : supAdjoinRange K a →+* Ω) (chartRingAdjoin C a).toSubring

noncomputable def boundaryParameters (C : ValuationChart w K) (a : Fin N → Ω) : Finset (supAdjoinRange K a) := by
  classical exact Finset.univ.image fun l => (⟨C.x l, mem_supAdjoinRange_of_mem_chartRingAdjoin C _ (ring_le_chartRingAdjoin C (C.x_mem l).1)⟩ : supAdjoinRange K a)

theorem mem_boundaryParameters_iff (C : ValuationChart w K) (x : supAdjoinRange K a) : x ∈ boundaryParameters C a ↔ (x : Ω) ∈ Set.range C.x := by
  classical
  simp only [boundaryParameters, Finset.mem_image, Finset.mem_univ, true_and, Set.mem_range]
  constructor
  · rintro ⟨l, rfl⟩; exact ⟨l, rfl⟩
  · rintro ⟨l, hl⟩; exact ⟨l, Subtype.ext hl⟩

theorem exists_prod_boundaryParameters_zpow_eq_laurentMonomial (C : ValuationChart w K) (m : Fin C.r → ℤ) :
    ∃ b : supAdjoinRange K a → ℤ, (((∏ y ∈ boundaryParameters C a, y ^ b y : supAdjoinRange K a)) : Ω) = laurentMonomial C.x m := by
  classical
  let xL : Fin C.r → supAdjoinRange K a := fun l => ⟨C.x l, mem_supAdjoinRange_of_mem_chartRingAdjoin C _ (ring_le_chartRingAdjoin C (C.x_mem l).1)⟩
  have hinj : Function.Injective xL := fun i j h => boundaryCoord_injective C (congrArg Subtype.val h)
  refine ⟨fun y => if h : ∃ l, xL l = y then m h.choose else 0, ?_⟩
  have hX : boundaryParameters C a = Finset.univ.image xL := rfl
  rw [hX, Finset.prod_image (fun i _ j _ h => hinj h)]
  have : ∀ l, (if h : ∃ l', xL l' = xL l then m h.choose else 0) = m l := by
    intro l
    have h : ∃ l', xL l' = xL l := ⟨l, rfl⟩
    rw [dif_pos h, hinj h.choose_spec]
  simp only [this]
  rw [laurentMonomial]
  change (supAdjoinRange K a).val _ = _
  rw [map_prod]
  exact Finset.prod_congr rfl fun l _ => by rw [map_zpow₀]; rfl

theorem exists_eq_mul_prod_boundaryParameters_zpow (C : ValuationChart w K) (f : supAdjoinRange K a) (γ : k) (u₀ : Ω) (hu : u₀ ∈ chartRingAdjoin C a) (hu1 : w u₀ = 1)
    (m : Fin C.r → ℤ) (hf : (f : Ω) = algebraMap k Ω γ * u₀ * laurentMonomial C.x m) :
    ∃ u ∈ chartSubringAdjoin C a, restrictValuation w (supAdjoinRange K a) u = 1 ∧ ∃ b : supAdjoinRange K a → ℤ,
      f = algebraMap k (supAdjoinRange K a) γ * u * ∏ y ∈ boundaryParameters C a, y ^ b y := by
  obtain ⟨b, hb⟩ := exists_prod_boundaryParameters_zpow_eq_laurentMonomial (a := a) C m
  refine ⟨⟨u₀, mem_supAdjoinRange_of_mem_chartRingAdjoin C _ hu⟩, hu, hu1, b, Subtype.ext ?_⟩
  rw [hf, IntermediateField.coe_mul, IntermediateField.coe_mul, hb]
  rfl

end Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.AdjoinedChartRings
