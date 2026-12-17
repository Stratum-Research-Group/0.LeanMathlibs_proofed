import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.TaylorBoundaryCoefficients
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries

namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.CubeSquareResolves
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]
variable {K : Type u} [Field K] [Algebra k K]

noncomputable def rescaledSubst {σ σ' : Type} (v : K) (g : σ → MvPowerSeries σ' K) : σ → MvPowerSeries σ' K :=
  fun i => C v⁻¹ * rescale (fun _ => v) (g i)

theorem constantCoeff_rescale {σ : Type} (a : σ → K) (F : MvPowerSeries σ K) :
    constantCoeff (rescale a F) = constantCoeff F := by
  rw [← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply, coeff_rescale]
  simp

theorem constantCoeff_rescaledSubst {σ σ' : Type} (v : K) (g : σ → MvPowerSeries σ' K) (hg : ∀ i, constantCoeff (g i) = 0) (i : σ) :
    constantCoeff (rescaledSubst v g i) = 0 := by
  simp [rescaledSubst, constantCoeff_rescale, hg i]

theorem rescale_subst {σ σ' : Type} [Finite σ] {v : K} (hv : v ≠ 0) (g : σ → MvPowerSeries σ' K)
    (hg : ∀ i, constantCoeff (g i) = 0) (F : MvPowerSeries σ K) :
    rescale (fun _ => v) (subst g F) = subst (rescaledSubst v g) (rescale (fun _ => v) F) := by
  have hg' : HasSubst g := hasSubst_of_constantCoeff_zero hg
  have hsx : HasSubst ((fun _ : σ' => v) • (X : σ' → MvPowerSeries σ' K)) := HasSubst.smul_X _
  have hsx2 : HasSubst ((fun _ : σ => v) • (X : σ → MvPowerSeries σ K)) := HasSubst.smul_X _
  have hgs : HasSubst (rescaledSubst v g) := hasSubst_of_constantCoeff_zero (constantCoeff_rescaledSubst v g hg)
  rw [rescale_eq_subst, rescale_eq_subst, subst_comp_subst_apply hg' hsx, subst_comp_subst_apply hsx2 hgs]
  congr 1
  funext i
  rw [← rescale_eq_subst]
  show _ = subst (rescaledSubst v g) (v • (X i : MvPowerSeries σ K))
  rw [← coe_substAlgHom hgs, map_smul, coe_substAlgHom hgs, subst_X hgs, rescaledSubst, smul_eq_C_mul, ← mul_assoc,
    ← map_mul, mul_inv_cancel₀ hv, map_one, one_mul]

theorem coeff_rescale_inv_mul {σ σ' : Type} (v : K) (g : σ → MvPowerSeries σ' K) (i : σ) (d : σ' →₀ ℕ) :
    coeff d (rescaledSubst v g i) = v⁻¹ * (v ^ Finsupp.degree d * coeff d (g i)) := by
  simp only [rescaledSubst, coeff_C_mul, coeff_rescale]
  congr 2
  simp [Finsupp.prod, Finsupp.degree, Finset.prod_pow_eq_pow_sum]
  rfl

theorem hasCoeffsInWithoutConstant_rescaledSubst {σ σ' : Type} {S : Subalgebra vk.integer K} {v : K} (hv : v ∈ S) (hv0 : v ≠ 0)
    {g : σ → MvPowerSeries σ' K} (hg : HasCoeffsInWithoutConstant (S : Set K) g) : HasCoeffsInWithoutConstant (S : Set K) (rescaledSubst v g) := by
  intro i
  refine ⟨fun d => ?_, constantCoeff_rescaledSubst v g (fun i => (hg i).2) i⟩
  rw [coeff_rescale_inv_mul]
  by_cases hd : d = 0
  · subst hd
    rw [coeff_zero_eq_constantCoeff_apply, (hg i).2]
    simp
  · have hdeg : Finsupp.degree d ≠ 0 := by
      intro h; exact hd ((Finsupp.degree_eq_zero_iff d).1 h)
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hdeg
    rw [hn, pow_succ, mul_comm (v ^ n) v, mul_assoc, ← mul_assoc v⁻¹, inv_mul_cancel₀ hv0, one_mul]
    exact S.mul_mem (S.pow_mem hv n) ((hg i).1 d)

theorem coeff_subst_mem_nonunitsIn (hSA : CoeffSpanProperties vk) {σ σ' : Type} [Finite σ] {x : Subalgebra vk.integer K}
    (hx : span x (nonunitsIn x) = nonunitsIn x) {h : σ → MvPowerSeries σ' K} (hh : HasCoeffsInWithoutConstant (x : Set K) h)
    {F : MvPowerSeries σ K} (hF : ∀ e, e ≠ 0 → coeff e F ∈ nonunitsIn x) :
    ∀ d, d ≠ 0 → coeff d (subst h F) ∈ nonunitsIn x := by
  classical
  intro d hd
  have hhs : HasSubst h := hasSubst_of_constantCoeff_zero (fun i => (hh i).2)
  set G : MvPowerSeries σ K := F - C (constantCoeff F) with hG
  have hGc : HasCoeffsIn (span x (nonunitsIn x)) G := by
    intro e
    rw [hx]
    by_cases he : e = 0
    · subst he
      have : coeff (0 : σ →₀ ℕ) G = 0 := by
        rw [hG, map_sub, coeff_zero_C, coeff_zero_eq_constantCoeff_apply, sub_self]
      rw [this]
      refine ⟨x.zero_mem, fun hu => hu.2.1 rfl⟩
    · have : coeff e G = coeff e F := by
        rw [hG, map_sub, coeff_C, if_neg he, sub_zero]
      rw [this]; exact hF e he
  have h1 := hSA.coefIn_subst (R := x) (S := nonunitsIn x) hh hGc d
  rw [hx] at h1
  have h2 : subst h G = subst h F - C (constantCoeff F) := by
    rw [hG, ← coe_substAlgHom hhs, map_sub, coe_substAlgHom hhs, subst_C]
  rw [h2, map_sub, coeff_C, if_neg hd, sub_zero] at h1
  exact h1

theorem finsuppProd_const_eq_pow_degree {σ : Type} (d : σ →₀ ℕ) (v : K) : d.prod (fun _ n => v ^ n) = v ^ d.degree := by
  rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum]; rfl

theorem coeff_rescale_const {σ : Type} (v : K) (F : MvPowerSeries σ K) (d : σ →₀ ℕ) :
    coeff d (rescale (fun _ => v) F) = v ^ d.degree * coeff d F := by
  rw [coeff_rescale, finsuppProd_const_eq_pow_degree]

noncomputable def rescaleComp {σ : Type} (v : K) (β : PowerSeriesHom vk K σ) : PowerSeriesHom vk K σ :=
  ((rescaleAlgHom (fun _ => v)).restrictScalars k).comp β

theorem rescaleComp_apply {σ : Type} (v : K) (β : PowerSeriesHom vk K σ) (f : K) : rescaleComp v β f = rescaleBy (fun _ => v) β f :=
  rescaleAlgHom_apply _ _

theorem isDeformationMap_rescaleComp {σ : Type} (v : K) (β : PowerSeriesHom vk K σ) (hβ : IsDeformationMap β) : IsDeformationMap (rescaleComp v β) := by
  intro f; rw [rescaleComp_apply, rescaleBy, constantCoeff_rescale]; exact hβ f

theorem span_self (x : Subalgebra vk.integer K) : span x (x : Set K) = (x : Set K) :=
  Set.Subset.antisymm (span_subset subset_rfl) (subset_span _ _)

theorem mem_radical_of_mem_span {R : Subalgebra vk.integer K} {I : Set K} (hI : span R I ⊆ R) {f : K} (hf : f ∈ span R I) :
    f ∈ radical R I :=
  ⟨hI hf, 1, by rw [pow_one]; exact hf⟩

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.CubeSquareResolves
