import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.JacobianMatrixDeterminant
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section

open IntermediateField Matrix
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.LogJacobians
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem div_eq_sum_of_isDualDerivationBasis (hD : DualDerivationsExist k Ω w) {L : IntermediateField k Ω} (C : ValuationChart w L)
    {d : C.CoordinateIndex → Derivation k L Ω} (hd : C.IsDualDerivationBasis d) {τ : C.CoordinateIndex → L} (hτ : ∀ i, (τ i : Ω) = C.coord i)
    (D : Derivation k L Ω) (f : L) (ν : Ω) :
    D f / ν = ∑ j, d j f / ν * (D (τ j) / C.logScale j) := by
  rw [((hD L C).2 d hd).2.2.2.2 D τ hτ f, Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem exists_isLogJacobian (hD : DualDerivationsExist k Ω w) {K : IntermediateField k Ω} (C C' : ValuationChart w K) :
    ∃ J, C.IsLogJacobian C' J := by
  obtain ⟨d, hd⟩ := (hD K C').1
  exact ⟨_, indexEquiv C C', d, coordInField C, hd, fun i => rfl, rfl⟩

theorem sq_mul_apply_eq_sub {K : IntermediateField k Ω} (D : Derivation k K Ω) (f b : K) :
    (b : Ω) ^ 2 * D f = D (f * b) * b - ((f * b : K) : Ω) * D b := by
  rw [D.leibniz]
  simp only [Algebra.smul_def, IntermediateField.algebraMap_apply, IntermediateField.coe_mul]
  ring

section
variable {K : IntermediateField k Ω} (D : Derivation k K Ω) (S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) Ω)

def HasLogDerivIn (f : K) : Prop := (f : Ω) ≠ 0 ∧ D f / f ∈ S

theorem HasLogDerivIn.one : HasLogDerivIn D S 1 := ⟨by simp, by simp⟩

theorem HasLogDerivIn.mul {f g : K} (hf : HasLogDerivIn D S f) (hg : HasLogDerivIn D S g) : HasLogDerivIn D S (f * g) := by
  obtain ⟨hf0, hf1⟩ := hf
  obtain ⟨hg0, hg1⟩ := hg
  refine ⟨by push_cast; exact mul_ne_zero hf0 hg0, ?_⟩
  have : D (f * g) / ((f * g : K) : Ω) = D g / g + D f / f := by
    rw [D.leibniz]
    simp only [Algebra.smul_def, IntermediateField.algebraMap_apply, IntermediateField.coe_mul]
    field_simp
  rw [this]
  exact add_mem hg1 hf1

theorem HasLogDerivIn.inv {f : K} (hf : HasLogDerivIn D S f) : HasLogDerivIn D S f⁻¹ := by
  obtain ⟨hf0, hf1⟩ := hf
  have hK : f ≠ 0 := fun h => hf0 (by simp [h])
  refine ⟨by simpa using hf0, ?_⟩
  have : D f⁻¹ / ((f⁻¹ : K) : Ω) = -(D f / f) := by
    rw [D.leibniz_inv]
    simp only [Algebra.smul_def, IntermediateField.algebraMap_apply, IntermediateField.coe_inv]
    push_cast
    field_simp
  rw [this]
  exact neg_mem hf1

theorem HasLogDerivIn.pow {f : K} (hf : HasLogDerivIn D S f) (n : ℕ) : HasLogDerivIn D S (f ^ n) := by
  induction n with
  | zero => simpa using HasLogDerivIn.one D S
  | succ n ih => rw [pow_succ]; exact ih.mul D S hf

theorem HasLogDerivIn.zpow {f : K} (hf : HasLogDerivIn D S f) (n : ℤ) : HasLogDerivIn D S (f ^ n) := by
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [zpow_natCast]; exact hf.pow D S m
  · rw [_root_.zpow_neg, zpow_natCast]; exact (hf.pow D S m).inv D S

theorem HasLogDerivIn.prod {ι : Type*} (s : Finset ι) {F : ι → K} (h : ∀ i ∈ s, HasLogDerivIn D S (F i)) :
    HasLogDerivIn D S (∏ i ∈ s, F i) :=
  Finset.prod_induction F (HasLogDerivIn D S) (fun _ _ ha hb => ha.mul D S hb) (HasLogDerivIn.one D S) h

end

theorem logDeriv_mem_ring_of_isMonomial (hD : DualDerivationsExist k Ω w) {K : IntermediateField k Ω} (C : ValuationChart w K)
    {d : C.CoordinateIndex → Derivation k K Ω} (hd : C.IsDualDerivationBasis d) (j : C.CoordinateIndex) (f : K) (hf : C.IsMonomial (f : Ω)) :
    d j f / f ∈ C.R := by
  obtain ⟨γ, hγ, ε, hε, hε1, a, hfa⟩ := hf
  have hD1 := ((hD K C).2 d hd).1
  set γK : K := algebraMap k K γ
  set εK : K := ⟨ε, C.mem_field_of_mem_ring hε⟩
  set xK : Fin C.r → K := fun l => ⟨C.x l, C.mem_field_of_mem_ring (C.x_mem l).1⟩
  have hfe : f = γK * εK * ∏ l, xK l ^ a l := by
    apply Subtype.ext
    rw [hfa]
    simp only [γK, εK, xK, IntermediateField.coe_mul, IntermediateField.coe_prod]
    congr 1
  have hε0 : ε ≠ 0 := fun h => by simp [h] at hε1
  have h0 : HasLogDerivIn (d j) C.R γK := by
    refine ⟨by simpa [γK] using hγ, ?_⟩
    rw [(d j).map_algebraMap, zero_div]
    exact zero_mem _
  have h1 : HasLogDerivIn (d j) C.R εK := by
    refine ⟨hε0, ?_⟩
    rw [div_eq_mul_inv]
    exact mul_mem (hD1 j εK hε) (C.inv_mem_of_valuation_eq_one hε hε1)
  have h2 : ∀ l, HasLogDerivIn (d j) C.R (xK l) := fun l => by
    refine ⟨C.boundaryCoord_ne_zero l, ?_⟩
    rw [hd j (Sum.inl l) (xK l) rfl]
    split_ifs
    · simp [ValuationChart.logScale, xK, C.boundaryCoord_ne_zero l]
    · simp
  have := ((h0.mul _ _ h1).mul _ _ (HasLogDerivIn.prod _ _ Finset.univ fun l _ => (h2 l).zpow _ _ (a l)))
  rw [← hfe] at this
  exact this.2

end Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.LogJacobians
