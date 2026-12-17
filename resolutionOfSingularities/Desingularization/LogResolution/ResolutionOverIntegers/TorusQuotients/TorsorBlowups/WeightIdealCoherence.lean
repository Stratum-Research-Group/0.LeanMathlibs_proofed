import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorsorBlowups.TorsorBlowupHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.HomogeneousElements
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.TorsorBlowupLifting
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LastWeightHomogeneity Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm
universe u

theorem exists_homogeneous_chart_generating_weightIdeal {k : Type u} [CommRing k] (hb : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hGrad : GradingProperties k) (hNormalizedBlowupProperties : NormalizedBlowupProperties k)
    {K K' : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
    [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K'] {j : ℕ} {F : EquivariantBoundaryVariety k K j} {W Vt : PointSpace k K}
    {Nn Dd : IdealSheaf k K} {r : ℕ} {T : K'} {F' : EquivariantBoundaryVariety k K' (j + 1)} {mp : IdealSheaf k K'}
    (hS : IsTorsorBlowupOverLogRegular F W Vt Nn Dd r T F' mp) (l : ℤ) {R : Subalgebra k K'} (hR : R ∈ normalizedBlowup F'.X mp) :
    ∃ A S, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A ∧ F'.G.IsHomogeneous A ∧ R ∈ spec A ∧ IsGeneratedOn A (weightIdeal F'.G l) S ∧ (∀ f ∈ S, IsHomogeneous F'.G f) ∧
      ∃ f ∈ S, f ≠ 0 := by
  classical
  obtain ⟨-, -, -, -, -, hr, htors, hisT, hmpI, hmpInv, -⟩ := hS
  obtain ⟨-, -, -, -, hND, hMono⟩ := htors
  obtain ⟨hTtr, -, hX, -, -, hup, hTd, hunit⟩ := hisT
  have hY := hNormalizedBlowupProperties.var F'.var hmpI
  obtain ⟨R0, hR0, -, -, -, -, -, -, hdom⟩ := id hR
  rw [hX] at hR0
  obtain ⟨Aa, m₁, m₂, hD, hR0c⟩ := hR0
  obtain ⟨h₁, h₂, -, -⟩ := RadiusTorsor.ne_zero_and_div_mem_of_isRadiusTorsorChartData hMono hND hD (hb.top hD.1.2.1)
  have hq : m₁ / m₂ ∈ Aa := hb.mem_local.2 (fun R hR => (RadiusTorsor.ne_zero_and_div_mem_of_isRadiusTorsorChartData hMono hND hD hR).2.2.1)
  set u : K' := algebraMap K K' (m₂ / m₁) * T ^ r with hu_def
  have hU0 : IsUnitIn R0 u := hunit Aa m₁ m₂ hD R0 hR0c
  have hR0R : R0 ≤ R := hdom.1
  have huR : u ∈ R := hR0R hU0.1
  have huR' : u⁻¹ ∈ R := hR0R hU0.2.2
  have hu0 : u ≠ 0 := hU0.2.1
  have hT0 : T ≠ 0 := by
    intro h; apply hTtr; rw [h]; exact isAlgebraic_zero
  have hnormR : ∀ x : K', IsIntegral R x → x ∈ R := by
    obtain ⟨⟨s, -, -, hsc, hsY⟩, -⟩ := hY.1
    have hR' := hR
    rw [hsY] at hR'
    obtain ⟨A1, hA1s, hRA1⟩ := Set.mem_iUnion₂.1 hR'
    exact (hb.pt ⟨A1, hsc A1 hA1s, hRA1⟩).2.1
  have hmR : algebraMap K K' (m₁ / m₂) ∈ R := by
    apply hR0R
    apply RadiusTorsor.le_of_mem_spec hR0c
    apply RadiusTorsor.mapToExtensionField_le_radiusTorsorChart
    exact ⟨m₁ / m₂, hq, rfl⟩
  have hTR : T ∈ R := RadiusTorsor.mem_of_radiusTorsorUnit_mem hnormR h₁ h₂ hr huR hmR
  obtain ⟨d₁, hd₁⟩ := hD.2.2.2.2.2.1
  obtain ⟨d₂, hd₂⟩ := hD.2.2.2.2.2.2.1
  set wu : Fin (j + 1) → ℤ := Fin.snoc (d₂ + -d₁) 0 + r • Fin.snoc 0 1 with hwu_def
  have hu : u ∈ F'.G.pc wu := ExtendedGrading.radiusTorsorUnit_mem_piece hup hTd hd₁ hd₂ r
  have hwu : wu (Fin.last j) = r := by simp [hwu_def]
  obtain ⟨invariantChart, hA0c, hA0inv, hRA0, -⟩ := hY.2.2.2 F'.G F'.inv hmpInv R hR
  set B : Subalgebra k K' := Algebra.adjoin k (((⊥ : Subalgebra k K') : Set K') ∪ {u, u⁻¹, T}) with hB
  have hBinv : F'.G.IsHomogeneous B := by
    apply hGrad.adjoin (isHomogeneous_bot F'.G)
    rintro f (rfl | rfl | rfl)
    · exact ⟨wu, hu⟩
    · exact ⟨-wu, F'.G.inv _ _ hu⟩
    · exact ⟨_, hTd⟩
  have hBfg : B.FG := by
    rw [hB, adjoin_bot_union]
    exact ⟨{u, u⁻¹, T}, by simp⟩
  have hBR : B ≤ R := by
    apply Algebra.adjoin_le
    apply Set.union_subset (fun x hx => (bot_le : (⊥ : Subalgebra k K') ≤ R) hx)
    rintro f (rfl | rfl | rfl)
    · exact huR
    · exact huR'
    · exact hTR
  obtain ⟨f, hfA0, ⟨wf, hwf⟩, hfU, hBle⟩ := hGrad.spread hA0inv hBinv hBfg hRA0 hBR
  have hf0 : f ≠ 0 := hfU.2.1
  obtain ⟨hAc, hAspec⟩ := hb.away_chart hA0c hfA0 hf0
  have hAinv : F'.G.IsHomogeneous (away invariantChart f) := by
    apply hGrad.adjoin hA0inv
    rintro g rfl
    exact ⟨-wf, F'.G.inv _ _ hwf⟩
  have hRA : R ∈ spec (away invariantChart f) := by rw [hAspec]; exact ⟨hRA0, hfU⟩
  have huA : u ∈ away invariantChart f := hBle (Algebra.subset_adjoin (Or.inr (Or.inl rfl)))
  have huA' : u⁻¹ ∈ away invariantChart f := hBle (Algebra.subset_adjoin (Or.inr (Or.inr (Or.inl rfl))))
  have hTA : T ∈ away invariantChart f := hBle (Algebra.subset_adjoin (Or.inr (Or.inr (Or.inr rfl))))
  refine ⟨away invariantChart f, {y | y ∈ away invariantChart f ∧ ∃ d : Fin j → ℤ, y ∈ F'.G.pc (Fin.snoc d l)}, hAc, hAinv, hRA,
    ⟨fun y hy => hy.1, fun R1 hR1 => ?_⟩, ?_, ?_⟩
  · apply Set.Subset.antisymm
    · intro x hx
      have hle : Submodule.span R1 {f | f ∈ R1 ∧ ∃ d : Fin j → ℤ, f ∈ F'.G.pc (Fin.snoc d l)} ≤
          Submodule.span R1 {y | y ∈ away invariantChart f ∧ ∃ d : Fin j → ℤ, y ∈ F'.G.pc (Fin.snoc d l)} := by
        apply Submodule.span_le.2
        rintro y ⟨hyR, d, hyd⟩
        exact mem_spanIn_homogeneous_of_lastWeight_unit hGrad F'.G hAinv hR1 hr hu hwu huA huA' hu0 l hyR hyd
      exact hle hx
    · apply Submodule.span_mono
      rintro y ⟨hyA, hd⟩
      exact ⟨RadiusTorsor.le_of_mem_spec hR1 hyA, hd⟩
  · rintro y ⟨-, d, hd⟩; exact ⟨_, hd⟩
  · set n : ℕ := l.natAbs with hn
    have hnn : (0 : ℤ) ≤ (r : ℤ) * n + l := by
      have hr1 : (1 : ℤ) ≤ r := by exact_mod_cast hr
      have h1 : (n : ℤ) ≤ (r : ℤ) * n := by nlinarith [Int.natCast_nonneg n]
      have h2 : -(n : ℤ) ≤ l := by rw [hn]; omega
      linarith
    set e : ℕ := ((r : ℤ) * n + l).toNat with he
    have he' : (e : ℤ) = (r : ℤ) * n + l := Int.toNat_of_nonneg hnn
    refine ⟨(u⁻¹) ^ n * T ^ e, ⟨mul_mem (pow_mem huA' _) (pow_mem hTA _), ?_⟩,
      mul_ne_zero (pow_ne_zero _ (inv_ne_zero hu0)) (pow_ne_zero _ hT0)⟩
    have hw := F'.G.mul _ _ _ _ (ExtendedGrading.pow_mem_piece (F'.G.inv _ _ hu) n) (ExtendedGrading.pow_mem_piece hTd e)
    have hlast : ((n • -wu + e • Fin.snoc 0 1 : Fin (j + 1) → ℤ)) (Fin.last j) = l := by
      rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, Pi.neg_apply, Fin.snoc_last, hwu, nsmul_eq_mul,
        nsmul_eq_mul, he']
      ring
    have e2 := Fin.snoc_init_self (α := fun _ => ℤ) (n • -wu + e • Fin.snoc 0 1)
    rw [hlast] at e2
    exact ⟨Fin.init (n • -wu + e • Fin.snoc 0 1 : Fin (j + 1) → ℤ), by rw [e2]; exact hw⟩

variable (k : Type u) [CommRing k]

theorem weightIdealCoherentHomogeneous_of_chartAxioms (hb : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hGrad : GradingProperties k) (hIdealSheafProperties : IdealSheafProperties k) (hNormalizedBlowupProperties : NormalizedBlowupProperties k) : WeightIdealCoherentHomogeneous k := by
  intro K K' _ _ _ _ _ _ _ _ j F W Vt Nn Dd r T F' mp hS l
  refine ⟨hIdealSheafProperties.loc (fun R hR => ?_), hIdealSheafProperties.inv_loc (fun R hR => ?_)⟩
  · obtain ⟨A, S, hAc, -, hRA, hgen, -, hne⟩ := exists_homogeneous_chart_generating_weightIdeal hb hGrad hNormalizedBlowupProperties hS l hR
    exact ⟨A, S, hAc, hRA, hgen, hne⟩
  · obtain ⟨A, S, hAc, hAinv, hRA, hgen, hhom, -⟩ := exists_homogeneous_chart_generating_weightIdeal hb hGrad hNormalizedBlowupProperties hS l hR
    exact ⟨A, S, hAc, hAinv, hRA, hgen, hhom⟩

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.TorsorBlowupLifting
