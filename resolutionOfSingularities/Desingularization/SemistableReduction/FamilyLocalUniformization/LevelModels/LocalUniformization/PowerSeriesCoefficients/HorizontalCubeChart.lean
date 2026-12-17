import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.AdjoinVars
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.DimensionFormula.ExponentSubmonoid
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.LogCharts
universe u

section
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

def _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.horizontalCubeChart (i : K →ₐ[k] K') (A1 : Subalgebra vk.integer K) {m : ℕ} (v : Fin m → K') : Subalgebra vk.integer K' :=
  Algebra.adjoin vk.integer ((Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.adjoinVars i A1 v : Set K') ∪ {f | ∃ b, f = (v b)⁻¹})

theorem _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.adjoinVars_le_horizontalCubeChart (i : K →ₐ[k] K') (A1 : Subalgebra vk.integer K) {m : ℕ} (v : Fin m → K') : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.adjoinVars i A1 v ≤ Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.horizontalCubeChart i A1 v :=
  fun _ hx => Algebra.subset_adjoin (Or.inl hx)

theorem _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.map_mem_horizontalCubeChart {i : K →ₐ[k] K'} {A1 : Subalgebra vk.integer K} {m : ℕ} {v : Fin m → K'} {x : K} (hx : x ∈ A1) : i x ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.horizontalCubeChart i A1 v :=
  Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.adjoinVars_le_horizontalCubeChart i A1 v (Algebra.subset_adjoin (Or.inl (Subalgebra.mem_map.2 ⟨x, hx, rfl⟩)))

theorem _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.mem_horizontalCubeChart {i : K →ₐ[k] K'} {A1 : Subalgebra vk.integer K} {m : ℕ} {v : Fin m → K'} (b : Fin m) : v b ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.horizontalCubeChart i A1 v :=
  Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.adjoinVars_le_horizontalCubeChart i A1 v (Algebra.subset_adjoin (Or.inr ⟨b, rfl⟩))

theorem _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.inv_mem_horizontalCubeChart {i : K →ₐ[k] K'} {A1 : Subalgebra vk.integer K} {m : ℕ} {v : Fin m → K'} (b : Fin m) : (v b)⁻¹ ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.horizontalCubeChart i A1 v :=
  Algebra.subset_adjoin (Or.inr ⟨b, rfl⟩)

theorem _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.prod_mem_adjoinVars (i : K →ₐ[k] K') (A1 : Subalgebra vk.integer K) {m : ℕ} (v : Fin m → K') : ∏ b, v b ∈ Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.adjoinVars i A1 v :=
  Subalgebra.prod_mem _ fun b _ => Algebra.subset_adjoin (Or.inr ⟨b, rfl⟩)

theorem _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.horizontalCubeChart_eq_away (i : K →ₐ[k] K') (A1 : Subalgebra vk.integer K) {m : ℕ} (v : Fin m → K') (hv0 : ∀ b, v b ≠ 0) :
    Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.horizontalCubeChart i A1 v = Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.adjoinVars i A1 v) (∏ b, v b) := by
  classical
  apply le_antisymm
  · apply Algebra.adjoin_le
    rintro x (hx | ⟨b, rfl⟩)
    · exact Algebra.subset_adjoin (Or.inl hx)
    · have hP : ∏ c ∈ Finset.univ.erase b, v c ≠ 0 := Finset.prod_ne_zero_iff.2 fun c _ => hv0 c
      have e : (v b)⁻¹ = (∏ c ∈ Finset.univ.erase b, v c) * (∏ c, v c)⁻¹ := by
        rw [← Finset.mul_prod_erase Finset.univ v (Finset.mem_univ b), mul_inv, mul_left_comm, mul_inv_cancel₀ hP, mul_one]
      show (v b)⁻¹ ∈ Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.adjoinVars i A1 v) (∏ b, v b)
      rw [e]
      exact Subalgebra.mul_mem _
        (Algebra.subset_adjoin (Or.inl (Subalgebra.prod_mem _ fun c _ => Algebra.subset_adjoin (Or.inr ⟨c, rfl⟩))))
        (Algebra.subset_adjoin (Or.inr rfl))
  · apply Algebra.adjoin_le
    rintro x (hx | rfl)
    · exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.adjoinVars_le_horizontalCubeChart i A1 v hx
    · show (∏ b, v b)⁻¹ ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.horizontalCubeChart i A1 v
      rw [← Finset.prod_inv_distrib]
      exact Subalgebra.prod_mem _ fun b _ => Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.inv_mem_horizontalCubeChart b

theorem _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.isAffineChart_horizontalCubeChart (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties vk) (i : K →ₐ[k] K') {A1 : Subalgebra vk.integer K} (hA1 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A1) {m : ℕ} (v : Fin m → K')
    (hv : AlgebraicIndependent i.fieldRange v) (hgen : IntermediateField.adjoin k (Set.range i ∪ Set.range v) = ⊤) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.horizontalCubeChart i A1 v) := by
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.horizontalCubeChart_eq_away i A1 v fun b => hv.ne_zero b]
  exact (hB.away_chart (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.isAffineChart_adjoinVars i hA1 v hv hgen) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.prod_mem_adjoinVars i A1 v) (Finset.prod_ne_zero_iff.2 fun b _ => hv.ne_zero b)).1

theorem _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.mem_spec_horizontalCubeChart_of_dominates (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties vk) (i : K →ₐ[k] K') {m : ℕ} (v : Fin m → K') (N : Fin m → ℕ) {A1 y : Subalgebra vk.integer K} {g : K}
    (hy : y ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A1) (hg : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn y g) (hch : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.horizontalCubeChart i A1 v)) {y' : Subalgebra vk.integer K'}
    (hy' : y' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.cubeChartOfGenerator i y g v N)) (hdom : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates y' (y.map (i.restrictScalars vk.integer))) : y' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.horizontalCubeChart i A1 v) := by
  have hyA1 := hB.spec_iff.1 hy
  have hA1y : A1 ≤ y := hyA1.2.1
  have hig : i g ≠ 0 := (map_ne_zero i).2 hg.2.1
  set D := Algebra.adjoin vk.integer ((y.map (i.restrictScalars vk.integer) : Set K') ∪ Set.range v ∪ Set.range (fun b => i g ^ N b / v b)) with hD
  have hiD : ∀ x ∈ y, i x ∈ D :=
    fun x hx => Algebra.subset_adjoin (Or.inl (Or.inl (Subalgebra.mem_map.2 ⟨x, hx, rfl⟩)))
  have hvD : ∀ b, v b ∈ D := fun b => Algebra.subset_adjoin (Or.inl (Or.inr ⟨b, rfl⟩))
  have hqD : ∀ b, i g ^ N b / v b ∈ D := fun b => Algebra.subset_adjoin (Or.inr ⟨b, rfl⟩)
  have hinv : ∀ b, (v b)⁻¹ = i g⁻¹ ^ N b * (i g ^ N b / v b) := by
    intro b
    rw [map_inv₀, div_eq_mul_inv, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hig, one_pow, one_mul]
  apply Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.LogCharts.SaturatedExponents.mem_spec_of_le_normalization hB hch hy' (D := D)
  · refine le_trans ?_ (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.le_normalize D)
    apply Algebra.adjoin_le
    rintro x (hx | ⟨b, rfl⟩)
    · have : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.adjoinVars i A1 v ≤ D := Algebra.adjoin_le (by
        rintro z (⟨w, hw, rfl⟩ | ⟨b, rfl⟩)
        exacts [hiD w (hA1y hw), hvD b])
      exact this hx
    · show (v b)⁻¹ ∈ D
      rw [hinv]; exact D.mul_mem (D.pow_mem (hiD _ hg.2.2) _) (hqD b)
  · intro T hT hdomT
    have hAT := Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.le_of_mem_spec hB hT
    have hiT : ∀ x ∈ y, i x ∈ T := by
      intro x hx
      obtain ⟨a', ha', b', hb', hbu, rfl⟩ := hyA1.2.2 x hx
      have hbT : i b' ∈ T := hAT (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.map_mem_horizontalCubeChart hb')
      have hby' : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn y' (i b') := ⟨hdom.1 (Subalgebra.mem_map.2 ⟨b', hA1y hb', rfl⟩), (map_ne_zero i).2 hbu.2.1,
        by rw [← map_inv₀]; exact hdom.1 (Subalgebra.mem_map.2 ⟨_, hbu.2.2, rfl⟩)⟩
      have hbU : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn T (i b') := by
        by_contra hc; exact (hdomT.2 ⟨hbT, hc⟩).2 hby'
      rw [div_eq_mul_inv, map_mul, map_inv₀]; exact T.mul_mem (hAT (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.map_mem_horizontalCubeChart ha')) hbU.2.2
    apply Algebra.adjoin_le
    rintro x ((⟨z, hz, rfl⟩ | ⟨b, rfl⟩) | ⟨b, rfl⟩)
    · exact hiT z hz
    · exact hAT (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.mem_horizontalCubeChart b)
    · show i g ^ N b / v b ∈ T
      rw [div_eq_mul_inv]; exact T.mul_mem (T.pow_mem (hiT g hg.1) _) (hAT (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.inv_mem_horizontalCubeChart b))
end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood
