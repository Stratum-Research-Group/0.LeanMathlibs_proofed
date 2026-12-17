import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.GoodOverLogChartPoints
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.MonomialsAtPoint
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.VerticalDilatation
open scoped NNReal BigOperators
universe u
namespace Desingularization.SemistableReduction.LevelIdeals.LogChartUnitExponents

variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

private theorem isUnitIn_of_pow_eq_mul {T : Subalgebra g.vE.integer K} {X u v : K} {N : ℕ} (hN : 0 < N) (hX : X ∈ T) (h : X ^ N = u * v)
    (hu : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn T u) (hv : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn T v) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn T X := by
  have hne : X ^ N ≠ 0 := by rw [h]; exact mul_ne_zero hu.2.1 hv.2.1
  have hX0 : X ≠ 0 := fun h0 => hne (by rw [h0, zero_pow hN.ne'])
  refine ⟨hX, hX0, ?_⟩
  have hinv : X⁻¹ = X ^ (N - 1) * (u⁻¹ * v⁻¹) := by
    rw [← mul_inv, ← h]
    obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ]
    field_simp
  rw [hinv]
  exact T.mul_mem (T.pow_mem hX _) (T.mul_mem hu.2.2 hv.2.2)

private theorem isUnitIn_right_of_pow_eq_mul {T : Subalgebra g.vE.integer K} {X u v : K} {N : ℕ} (h : X ^ N = u * v)
    (hX : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn T X) (hu : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn T u) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn T v := by
  have hv : v = X ^ N * u⁻¹ := by rw [h, mul_comm u v, mul_assoc, mul_inv_cancel₀ hu.2.1, mul_one]
  have hv0 : v ≠ 0 := by rw [hv]; exact mul_ne_zero (pow_ne_zero _ hX.2.1) (inv_ne_zero hu.2.1)
  refine ⟨by rw [hv]; exact T.mul_mem (T.pow_mem hX.1 _) hu.2.2, hv0, ?_⟩
  have hinv : v⁻¹ = u * X⁻¹ ^ N := by rw [hv, mul_inv, inv_inv, inv_pow, mul_comm]
  rw [hinv]
  exact T.mul_mem hu.1 (T.pow_mem hX.2.2 _)

theorem monomialTerm_mem_nonunitsIn_of_isCut {L : FunctionFieldForm g K} {A' R ξ : Subalgebra L.valuation.integer L.FormField} {r s m : ℕ} {t : Fin m → Fin r → g.Ebˣ} {e : Fin r → L.FormFieldˣ}
    {z : Fin s → L.FormField} (hP : logChartAlgebra L t e z ≤ A') (hA'R : A' ≤ R) (hcut : IsCut L ξ R) {R₀ Ξ : Subalgebra g.vE.integer K}
    (hdnR : L.restrictSubalgebra R₀ = R) (hle : R₀ ≤ Ξ) (hdnΞ : L.restrictSubalgebra Ξ = ξ) {q : g.Eb × (Fin r → ℤ)} (hq : q ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid g.vE t) (hq0 : q.1 ≠ 0)
    (hX : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm (inclUnits L e) q ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R₀) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm (inclUnits L e) q ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn Ξ := by
  obtain ⟨c, a⟩ := q
  have hc : c ≠ 0 := hq0
  obtain ⟨N, hN, d, hdE, hd0, hv⟩ := exists_pow_valuation_eq_of_isAlgebraic L.E c hc (isAlgebraic_discreteSubfield L.toDiscreteSubfieldOver c)
  have hpw : ∀ s, ((∏ i, t s i ^ (N • a) i : g.Ebˣ) : g.Eb) = ((∏ i, t s i ^ a i : g.Ebˣ) : g.Eb) ^ N := by
    intro s
    rw [← Units.val_pow_eq_pow_val, ← Finset.prod_pow]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Pi.smul_apply, nsmul_eq_mul, mul_comm, zpow_mul, zpow_natCast]
  have hmem : ((⟨d, hdE⟩ : L.E), N • a) ∈ polytopeMonoid L.toDiscreteSubfieldOver t := by
    intro s
    show g.vE (d * ((∏ i, t s i ^ (N • a) i : g.Ebˣ) : g.Eb)) ≤ 1
    rw [hpw, map_mul, ← hv, ← map_mul, ← mul_pow, map_pow]
    exact pow_le_one₀ zero_le (hq s)
  have hcN : c ^ N ≠ 0 := pow_ne_zero _ hc
  have hu : g.vE (c ^ N / d) ≤ 1 := by
    rw [map_div₀, hv, div_self ((g.vE.ne_zero_iff).2 hd0)]
  have hu' : g.vE (d / c ^ N) ≤ 1 := by
    rw [map_div₀, hv, div_self ((g.vE.ne_zero_iff).2 hd0)]
  have hconst : ∀ T : Subalgebra g.vE.integer K, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn T (algebraMap g.Eb K (c ^ N / d)) := fun T =>
    ⟨T.algebraMap_mem (⟨c ^ N / d, hu⟩ : g.vE.integer), (map_ne_zero _).2 (div_ne_zero hcN hd0), by
      rw [← map_inv₀, inv_div]; exact T.algebraMap_mem (⟨d / c ^ N, hu'⟩ : g.vE.integer)⟩
  have h2 : L.incl (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e ((⟨d, hdE⟩ : L.E), N • a)) = algebraMap g.Eb K d * Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial (inclUnits L e) a ^ N := by
    show L.incl (algebraMap L.E L.FormField _ * ((∏ i, e i ^ (N • a) i : L.FormFieldˣ) : L.FormField)) = _
    rw [map_mul, L.compat]
    congr 1
    unfold Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial
    have hpr : (∏ i, inclUnits L e i ^ a i : Kˣ) ^ N = Units.map (L.incl : L.FormField →* K) (∏ i, e i ^ (N • a) i) := by
      rw [map_prod, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [map_zpow, Pi.smul_apply, nsmul_eq_mul, mul_comm, zpow_mul, zpow_natCast]; rfl
    rw [← Units.val_pow_eq_pow_val, hpr]; rfl
  have hXN : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm (inclUnits L e) (c, a) ^ N =
      algebraMap g.Eb K (c ^ N / d) * L.incl (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e ((⟨d, hdE⟩ : L.E), N • a)) := by
    rw [h2]
    show (algebraMap g.Eb K c * Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial (inclUnits L e) a) ^ N = algebraMap g.Eb K (c ^ N / d) * _
    rw [mul_pow, ← mul_assoc, ← map_mul, div_mul_cancel₀ _ hd0, map_pow]
  have hd0' : (⟨d, hdE⟩ : L.E) ≠ 0 := fun h => hd0 (congrArg Subtype.val h)
  have hτmono : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e ((⟨d, hdE⟩ : L.E), N • a) ∈ monomialsAtPoint L R :=
    MonomialIdealExponents.monomialsAtPoint_mono (hP.trans hA'R) (MonomialIdealExponents.monomialTerm_mem_monomialsAtPoint (z := z) ⟨hmem, hd0'⟩)
  have hτnu : ¬ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e ((⟨d, hdE⟩ : L.E), N • a)) := by
    intro hU
    rw [← hdnR] at hU
    exact hX.2 (isUnitIn_of_pow_eq_mul hN hX.1 hXN (hconst R₀) ((isUnitIn_restrictSubalgebra_formField_iff L R₀ _).1 hU))
  have hτξ := hcut _ hτmono hτnu
  rw [← hdnΞ] at hτξ
  have hτΞ := (mem_nonunitsIn_formField_restrictSubalgebra_iff L Ξ _).1 hτξ
  exact ⟨hle hX.1, fun hU => hτΞ.2 (isUnitIn_right_of_pow_eq_mul hXN hU (hconst Ξ))⟩

end Desingularization.SemistableReduction.LevelIdeals.LogChartUnitExponents
