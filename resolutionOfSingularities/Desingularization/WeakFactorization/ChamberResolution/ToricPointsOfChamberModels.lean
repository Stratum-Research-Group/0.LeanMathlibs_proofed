import Desingularization.WeakFactorization.ChamberResolution.ChamberIdeals
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.ChamberResolution
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.WeakFactorization.WeightedModels

universe u

section
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]
variable {F : GradedExtension k K L} {C : Chamber F}

theorem single_mem_invertedCone {Ch : ToricChart k K} {Inv : Finset (Fin Ch.dim)} {j : Fin Ch.dim} (hj : j ∈ Inv) :
    Pi.single j 1 ∈ Ch.invertedCone Inv ∧ -Pi.single j 1 ∈ Ch.invertedCone Inv := by
  refine ⟨fun i hi hiInv => ?_, fun i hi hiInv => ?_⟩ <;>
  · have hij : i ≠ j := fun h => hiInv (h ▸ hj)
    simp [hij]

theorem zsmul_mem_invertedCone_of_unit {Ch : ToricChart k K} {Inv : Finset (Fin Ch.dim)} {κ : Fin Ch.dim → ℤ} (h1 : κ ∈ Ch.invertedCone Inv)
    (h2 : -κ ∈ Ch.invertedCone Inv) (c : ℤ) : c • κ ∈ Ch.invertedCone Inv ∧ -(c • κ) ∈ Ch.invertedCone Inv := by
  constructor
  · intro i hi hiInv
    have a := h1 i hi hiInv
    have b := h2 i hi hiInv
    simp only [Pi.neg_apply] at b
    have : κ i = 0 := by omega
    simp [this]
  · intro i hi hiInv
    have a := h1 i hi hiInv
    have b := h2 i hi hiInv
    simp only [Pi.neg_apply] at b
    have : κ i = 0 := by omega
    simp [this]

private lemma tpc_monomial_add (Ch : ToricChart k K) (a b : Fin Ch.dim → ℤ) :
    Ch.monomial (a + b) = Ch.monomial a * Ch.monomial b := by
  simp [ToricChart.monomial, ofAdd_add, map_mul]

private lemma tpc_monomial_neg (Ch : ToricChart k K) (a : Fin Ch.dim → ℤ) :
    Ch.monomial (-a) = (Ch.monomial a)⁻¹ := by
  simp [ToricChart.monomial, ofAdd_neg, map_inv]

private lemma tpc_monomial_ne_zero (Ch : ToricChart k K) (a : Fin Ch.dim → ℤ) : Ch.monomial a ≠ 0 :=
  Units.ne_zero _

private lemma tpc_weight_add (Ch : ToricChart k K) (a b : Fin Ch.dim → ℤ) :
    Ch.weight (a + b) = Ch.weight a + Ch.weight b :=
  map_add Ch.weightHom a b

private lemma tpc_weight_neg (Ch : ToricChart k K) (a : Fin Ch.dim → ℤ) :
    Ch.weight (-a) = -Ch.weight a :=
  map_neg Ch.weightHom a

private lemma tpc_weight_zsmul (Ch : ToricChart k K) (c : ℤ) (a : Fin Ch.dim → ℤ) :
    Ch.weight (c • a) = c * Ch.weight a := by
  show Ch.weightHom (c • a) = c * Ch.weightHom a
  rw [map_zsmul, smul_eq_mul]

private lemma tpc_weight_single (Ch : ToricChart k K) (j : Fin Ch.dim) :
    Ch.weight (Pi.single j 1) = Ch.coordWeight j := by
  show Ch.weightHom (Pi.single j 1) = Ch.coordWeight j
  simp [ToricChart.weightHom, Pi.single_apply]

private lemma tpc_spanIn_subset {R : Subalgebra k K} {X : Set K} (hX : X ⊆ (R : Set K)) :
    LogRegularModels.spanIn R X ⊆ (R : Set K) := by
  intro x hx
  have hx' : x ∈ Submodule.span (↥R) X := hx
  clear hx
  induction hx' using Submodule.span_induction with
  | mem y hy => exact hX hy
  | zero => exact R.zero_mem
  | add y z _ _ hy hz => exact R.add_mem hy hz
  | smul r y _ hy =>
    have : r • y = (r : K) * y := rfl
    rw [this]
    exact R.mul_mem r.2 hy

theorem exists_toricPoint_of_mem_chamberModel [Desingularization.PerfectBaseField k] (hT : ExistsToricPointOnBlowup.{u})
    (hIdl : _root_.Desingularization.LogRegularModels.IsCoherentIdeal C.space (idealProduct (weightIdeal F C.charts) (puncturedInterval (chamberPeriod F C))))
    {Y : _root_.Desingularization.LogRegularModels.Model k K} {I : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {Wd : Wall F Y I} {R R1 R0 : Subalgebra k K}
    (hR : R ∈ chamberModel F C (chamberPeriod F C)) (hR1 : R1 ∈ C.space) (hd : _root_.Desingularization.LogRegularModels.Dominates R R1) (hR0 : R0 ∈ Wd.space)
    {Ch : ToricChart k K} (hCh : Ch.IsChartAt F Wd R0) {Inv : Finset (Fin Ch.dim)} (hP : IsChamberChartPoint F C Ch R1 Inv) :
    ∃ T : ToricPoint Ch R (_root_.Desingularization.LogRegularModels.pullback C.space (chamberIdeal F C)), ∀ j ∈ T.freeCoords, j ∉ Inv := by
  classical
  obtain ⟨hNpos, hNunits⟩ := chamberPeriod_spec F C
  have hNz : (0 : ℤ) < (chamberPeriod F C : ℤ) := by exact_mod_cast hNpos
  obtain ⟨Inv', hInvSub, hP', κ0, hκ0, hnκ0, hwκ0⟩ :=
    hP.exists_enlargement_with_period hR1 (N := (chamberPeriod F C : ℤ)) hNunits
  obtain ⟨g, -, hg⟩ := exists_principal_generators (R := R) hIdl hR hR1 hd hP'
  obtain ⟨hc1, -, -, -, hc5⟩ := hCh
  let Nz : ℤ := (chamberPeriod F C : ℤ)
  let S : Finset ℤ := Finset.Ioo (-Nz) Nz
  let lj : Fin Ch.dim → ℤ := fun j => Ch.coordWeight j % Nz
  let κ : Fin Ch.dim → Fin Ch.dim → ℤ := fun j => (Ch.coordWeight j / Nz) • κ0
  have hlS : ∀ q : ℤ, q % Nz ∈ S := by
    intro q
    have hNz' : (0 : ℤ) < Nz := hNz
    have h1 : 0 ≤ q % Nz := Int.emod_nonneg q (ne_of_gt hNz')
    have h2 : q % Nz < Nz := Int.emod_lt_of_pos q hNz'
    show q % Nz ∈ Finset.Ioo (-Nz) Nz
    rw [Finset.mem_Ioo]
    constructor <;> omega
  have hκ : ∀ c : ℤ, c • κ0 ∈ Ch.invertedCone Inv' ∧ -(c • κ0) ∈ Ch.invertedCone Inv' :=
    fun c => zsmul_mem_invertedCone_of_unit hκ0 hnκ0 c
  have hwκ : ∀ c : ℤ, Ch.weight (c • κ0) = c * Nz := by
    intro c
    rw [tpc_weight_zsmul, hwκ0]
  have hdecomp : ∀ q : ℤ, q = q % Nz + q / Nz * Nz := by
    intro q
    rw [Int.emod_def]
    ring
  have hjdata : ∀ j : Fin Ch.dim, lj j ∈ S ∧ κ j ∈ Ch.invertedCone Inv' ∧
      -κ j ∈ Ch.invertedCone Inv' ∧ Ch.coordWeight j = lj j + Ch.weight (κ j) := by
    intro j
    refine ⟨hlS _, (hκ _).1, (hκ _).2, ?_⟩
    simp only [lj, κ]
    rw [hwκ]
    exact hdecomp _
  have hsurj : ∀ l : ℤ, ∃ m ∈ Ch.invertedCone Inv', Ch.weight m = l := by
    intro l
    obtain ⟨hgm, hgw, -⟩ := hg (l % Nz) (hlS l)
    refine ⟨g (l % Nz) + (l / Nz) • κ0, add_mem_invertedCone Ch hgm (hκ _).1, ?_⟩
    rw [tpc_weight_add, hgw, hwκ]
    exact (hdecomp l).symm
  have hRmem : R ∈ LogRegularModels.normalizedBlowup {R1}
      (idealProduct (fun l R' => LogRegularModels.spanIn R'
        (Ch.monomial '' {m | m ∈ Ch.invertedCone Inv' ∧ Ch.weight m = l})) S) :=
    WeightedModels.mem_normalized_blowup_of_dominates (W := C.space)
      (J := idealProduct (weightIdeal F C.charts) (puncturedInterval (chamberPeriod F C)))
      C.isVariety_space hR hR1 hd (hP'.gradedProduct_Ioo_eq hNpos)
  obtain ⟨T, hTfree, -⟩ := hT Ch Inv' S R1 R hP'.invertedIndices_spec
    (fun j _ _ => ⟨lj j, (hjdata j).1, κ j, (hjdata j).2.1, (hjdata j).2.2.1, (hjdata j).2.2.2⟩)
    (by rw [hc1]; exact hc5) hsurj (sum_Ioo_neg_eq_zero _) hP'.mem_spec hRmem g κ lj
    hg (fun j _ _ => hjdata j)
  have hR1R : R1 ≤ R := hd.1
  have hRloc := (WeightedModels.isLocal_and_dominates_of_mem_normalized_blowup (W := C.space)
      (J := idealProduct (weightIdeal F C.charts) (puncturedInterval (chamberPeriod F C))) hR).1
  have hpull : LogRegularModels.pullback C.space (chamberIdeal F C) R =
      LogRegularModels.spanIn R (chamberIdeal F C R1) :=
    SemistableReduction.BirationalAlgebra.IdealSheaves.pull_eq_spanIn_of_dominates
      (SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties k)
      (SemistableReduction.BirationalAlgebra.ChartProperties.gradingProperties k)
      (SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties k)
      C.isVariety_space hR1 hRloc hd
  have hB : Ch.monomial '' Ch.boundaryExponentsOff (Ch.invertedCone Inv') Inv' ⊆ (R1 : Set K) := by
    rintro _ ⟨m, ⟨hm, hw, -⟩, rfl⟩
    exact hP'.monomial_mem hm hw
  have hW : Ch.monomial '' Ch.weightProductExponents (Ch.invertedCone Inv') S ⊆ (R1 : Set K) :=
    hP'.image_prodSet_subset _
  have hCB : chamberBoundaryIdeal F C R1 ⊆ (R1 : Set K) := fun x hx => hx.1
  have hPeq : idealProduct (weightIdeal F C.charts) (puncturedInterval (chamberPeriod F C)) R1 =
      LogRegularModels.spanIn R1 (Ch.monomial '' Ch.weightProductExponents (Ch.invertedCone Inv') S) :=
    (hP'.span_image_prodSet hNpos).symm
  have hPsub : idealProduct (weightIdeal F C.charts) (puncturedInterval (chamberPeriod F C)) R1 ⊆
      (R1 : Set K) := by
    rw [hPeq]
    exact tpc_spanIn_subset hW
  have hrad1 : LogRegularModels.radical R1
        (pointwiseProduct (Ch.monomial '' Ch.boundaryExponentsOff (Ch.invertedCone Inv') Inv')
          (Ch.monomial '' Ch.weightProductExponents (Ch.invertedCone Inv') S)) =
      LogRegularModels.radical R1 (pointwiseProduct (chamberBoundaryIdeal F C R1)
        (idealProduct (weightIdeal F C.charts) (puncturedInterval (chamberPeriod F C)) R1)) := by
    apply radical_pointwiseProduct_congr hB hW hCB hPsub
    · rw [hP'.divisorIdeal_eq, WeightedModels.radical_spanIn]
    · rw [hPeq, WeightedModels.radical_spanIn]
  have hradR := radical_eq_of_le hR1R (pointwiseProduct_subset hB hW)
    (pointwiseProduct_subset hCB hPsub) hrad1
  have hrad : LogRegularModels.radical R (LogRegularModels.spanIn R
        (Ch.monomial '' Ch.boundaryWeightProductExponentsOff (Ch.invertedCone Inv') Inv' S)) =
      LogRegularModels.radical R (LogRegularModels.pullback C.space (chamberIdeal F C) R) := by
    rw [hpull, WeightedModels.radical_spanIn, image_monomial_boundaryProd, hradR,
      show chamberIdeal F C R1 = LogRegularModels.spanIn R1 (pointwiseProduct (chamberBoundaryIdeal F C R1)
        (idealProduct (weightIdeal F C.charts) (puncturedInterval (chamberPeriod F C)) R1)) from rfl,
      WeightedModels.spanIn_spanIn_of_le hR1R, WeightedModels.radical_spanIn]
  refine ⟨WeightedModels.toricPointOfRadicalEq (D' := LogRegularModels.pullback C.space (chamberIdeal F C))
    T hrad, fun j hj hjInv => ?_⟩
  have hj' : j ∈ T.freeCoords := hj
  obtain ⟨-, -, hnot⟩ := (hTfree j).1 hj'
  apply hnot
  have hjInv' : j ∈ Inv' := hInvSub hjInv
  obtain ⟨hgm, hgw, hgspan⟩ := hg (lj j) (hjdata j).1
  obtain ⟨-, hκm, hnκm, hcw⟩ := hjdata j
  obtain ⟨he, hne⟩ := single_mem_invertedCone (Ch := Ch) hjInv'
  have hinvmem : Ch.monomial (g (lj j) + κ j - Pi.single j 1) ∈ R := by
    apply hR1R
    apply hP'.monomial_mem
    · rw [sub_eq_add_neg]
      exact add_mem_invertedCone Ch (add_mem_invertedCone Ch hgm hκm) hne
    · rw [sub_eq_add_neg, tpc_weight_add, tpc_weight_add, tpc_weight_neg, tpc_weight_single, hgw, hcw]
      ring
  have hxmem : Ch.monomial (Pi.single j 1 - κ j) ∈ LogRegularModels.spanIn R {Ch.monomial (g (lj j))} := by
    rw [← hgspan]
    apply WeightedModels.mem_spanIn_of_mem
    refine ⟨Pi.single j 1 - κ j, ⟨?_, ?_⟩, rfl⟩
    · rw [sub_eq_add_neg]
      exact add_mem_invertedCone Ch he hnκm
    · rw [sub_eq_add_neg, tpc_weight_add, tpc_weight_neg, tpc_weight_single, hcw]
      ring
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp (show Ch.monomial (Pi.single j 1 - κ j) ∈
    Submodule.span (↥R) {Ch.monomial (g (lj j))} from hxmem)
  have hr' : Ch.monomial (Pi.single j 1 - κ j) = (r : K) * Ch.monomial (g (lj j)) := by
    rw [← hr]
    rfl
  have hfeq : Ch.monomial (Pi.single j 1 - κ j - g (lj j)) = (r : K) := by
    rw [sub_eq_add_neg (Pi.single j 1 - κ j), tpc_monomial_add, tpc_monomial_neg, hr',
      mul_assoc, mul_inv_cancel₀ (tpc_monomial_ne_zero _ _), mul_one]
  unfold LogRegularModels.IsUnitIn
  refine ⟨by rw [hfeq]; exact r.2, tpc_monomial_ne_zero _ _, ?_⟩
  rw [← tpc_monomial_neg]
  have hexp : -(Pi.single j 1 - κ j - g (lj j)) = g (lj j) + κ j - Pi.single j 1 := by abel
  rw [hexp]
  exact hinvmem

end

end Desingularization.WeakFactorization.ChamberResolution
