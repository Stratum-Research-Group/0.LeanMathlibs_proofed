import Desingularization.LogResolution.ValuationCharts.MonomialProductCharts
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.LocalUniformizationCharts.ProductChart
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.LocalMonomialization.AdjoinFractions

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
  {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω}

theorem monomialCoords_injective (C : ValuationChart w K) : Function.Injective C.x := by
  intro i j hij
  by_contra hne
  have hv : ∀ l, w (C.x l) ≠ 0 := fun l => by simpa using C.monomialCoords_ne_zero l
  let b : Fin C.r → ℤ := Pi.single i 1 - Pi.single j 1
  have hb : ∀ l, w (C.x l) ^ b l = (if l = i then w (C.x l) else 1) / (if l = j then w (C.x l) else 1) := by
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
  have h2 := congrFun (C.valIndep.2 b h1) i
  simp [b, hne] at h2

def productChartSubring (C : ValuationChart w K) (a : Fin N → Ω) : Subring (adjoinRange K a) :=
  Subring.comap ((adjoinRange K a).val : adjoinRange K a →+* Ω) (productChartSubalgebra C a).toSubring

noncomputable def boundaryParams (C : ValuationChart w K) (a : Fin N → Ω) : Finset (adjoinRange K a) := by
  classical exact Finset.univ.image fun l => (⟨C.x l, mem_adjoinRange_of_mem_productChartSubalgebra C _ (centerRing_le_productChartSubalgebra C (C.x_mem l).1)⟩ : adjoinRange K a)

theorem mem_boundaryParams_iff (C : ValuationChart w K) (x : adjoinRange K a) : x ∈ boundaryParams C a ↔ (x : Ω) ∈ Set.range C.x := by
  classical
  simp only [boundaryParams, Finset.mem_image, Finset.mem_univ, true_and, Set.mem_range]
  constructor
  · rintro ⟨l, rfl⟩; exact ⟨l, rfl⟩
  · rintro ⟨l, hl⟩; exact ⟨l, Subtype.ext hl⟩

theorem exists_prod_boundaryParams_zpow_eq_laurentMonomial (C : ValuationChart w K) (m : Fin C.r → ℤ) :
    ∃ b : adjoinRange K a → ℤ, (((∏ y ∈ boundaryParams C a, y ^ b y : adjoinRange K a)) : Ω) = laurentMonomial C.x m := by
  classical
  let xL : Fin C.r → adjoinRange K a := fun l => ⟨C.x l, mem_adjoinRange_of_mem_productChartSubalgebra C _ (centerRing_le_productChartSubalgebra C (C.x_mem l).1)⟩
  have hinj : Function.Injective xL := fun i j h => monomialCoords_injective C (congrArg Subtype.val h)
  refine ⟨fun y => if h : ∃ l, xL l = y then m h.choose else 0, ?_⟩
  have hX : boundaryParams C a = Finset.univ.image xL := rfl
  rw [hX, Finset.prod_image (fun i _ j _ h => hinj h)]
  have : ∀ l, (if h : ∃ l', xL l' = xL l then m h.choose else 0) = m l := by
    intro l
    have h : ∃ l', xL l' = xL l := ⟨l, rfl⟩
    rw [dif_pos h, hinj h.choose_spec]
  simp only [this]
  rw [laurentMonomial]
  change (adjoinRange K a).val _ = _
  rw [map_prod]
  exact Finset.prod_congr rfl fun l _ => by rw [map_zpow₀]; rfl

theorem exists_unit_mul_prod_boundaryParams_zpow (C : ValuationChart w K) (f : adjoinRange K a) (u₀ : Ω) (hu : u₀ ∈ productChartSubalgebra C a) (hu1 : w u₀ = 1)
    (m : Fin C.r → ℤ) (hf : (f : Ω) = u₀ * laurentMonomial C.x m) :
    ∃ u ∈ productChartSubring C a, Desingularization.restrict w (adjoinRange K a) u = 1 ∧ ∃ b : adjoinRange K a → ℤ, f = u * ∏ y ∈ boundaryParams C a, y ^ b y := by
  obtain ⟨b, hb⟩ := exists_prod_boundaryParams_zpow_eq_laurentMonomial (a := a) C m
  refine ⟨⟨u₀, mem_adjoinRange_of_mem_productChartSubalgebra C _ hu⟩, hu, hu1, b, Subtype.ext ?_⟩
  rw [hf, IntermediateField.coe_mul, hb]

end Desingularization.LogResolution.LocalUniformizationCharts.ProductChart
