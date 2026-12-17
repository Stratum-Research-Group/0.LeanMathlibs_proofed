import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.VerticalSncPoints
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.TaylorMapDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.UnitFaceAndNormalityDefs
open scoped NNReal
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
universe u

def ExistsLogChartAtSemistablePoint {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g A.K) (B : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelChainFrame L) (s : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE A.K), Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelModel A L B s →
    ∀ S ∈ B.F.X, L.formUniformizer ∈ Desingularization.LogRegularModels.nonUnits S → Desingularization.SemistableReduction.LevelSubrings.IsSemistableAt L.formUniformizer S →
    ∃ (A'' : Subalgebra g.vE.integer A.K) (r c d : ℕ) (e : Fin r → A.Kˣ) (Q : Set (g.Eb × (Fin r → ℤ)))
      (y : Fin c → A.K) (W : Fin d → A.K) (a₀ : g.Eb × (Fin r → ℤ)),
      Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.IsLogChart A.boundaryIdeal A'' e Q y W a₀ ∧ L.baseChangeLocalization S ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A'' ∧
      (∀ q ∈ Q, q.1 ≠ 0 → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn (L.baseChangeLocalization S) (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q) → q.2 = 0) ∧
      ∃ ϖ : g.Eb, ϖ ≠ 0 ∧ g.vE ϖ < 1 ∧
        ∀ q : g.Eb × (Fin r → ℤ), q ∈ Q ↔ g.vE q.1 ≤ 1 ∧ ∀ i, g.vE (q.1 * ϖ ^ q.2 i) ≤ 1

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem isUnitIn_mul_of_isUnitIn_subalgebra {R : Subalgebra g.vE.integer K} {a b : K} (ha : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R a) (hb : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R b) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R (a * b) :=
  ⟨R.mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, by rw [mul_inv]; exact R.mul_mem ha.2.2 hb.2.2⟩

theorem inv_isUnitIn_of_isUnitIn {R : Subalgebra g.vE.integer K} {a : K} (ha : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R a) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R a⁻¹ :=
  ⟨ha.2.2, inv_ne_zero ha.2.1, by rw [inv_inv]; exact ha.1⟩

theorem isUnitIn_div {R : Subalgebra g.vE.integer K} {a b : K} (ha : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R a) (hb : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R b) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R (a / b) := by
  rw [div_eq_mul_inv]; exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnitIn_mul_of_isUnitIn_subalgebra ha (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.inv_isUnitIn_of_isUnitIn hb)

theorem valuation_eq_one_of_isUnitIn_algebraMap (R : Subalgebra g.vE.integer K) (hV : Desingularization.SemistableReduction.LevelSubrings.IsVertical g R) {c : g.Eb}
    (hu : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R (algebraMap g.Eb K c)) : g.vE c = 1 := by
  rcases lt_trichotomy (g.vE c) 1 with h | h | h
  · exact absurd hu (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraMap_mem_nonUnits_of_valuation_lt_one R g.π_ne hV h).2
  · exact h
  · have hlt : g.vE c⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ h
    refine absurd ?_ (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraMap_mem_nonUnits_of_valuation_lt_one R g.π_ne hV hlt).2
    rw [map_inv₀]; exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.inv_isUnitIn_of_isUnitIn hu

theorem laurentMonomial_add_exponent {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) :
    Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial e (a + b) = Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial e a * Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial e b := by
  simp only [Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial, Pi.add_apply, zpow_add, Finset.prod_mul_distrib, Units.val_mul]

theorem laurentMonomial_zero_exponent {r : ℕ} (e : Fin r → Kˣ) : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial e 0 = 1 := by
  simp [Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial]

theorem laurentMonomial_ne_zero {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial e a ≠ 0 :=
  Units.ne_zero _

theorem monomialTerm_eq {r : ℕ} (e : Fin r → Kˣ) (q : g.Eb × (Fin r → ℤ)) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q = algebraMap g.Eb K q.1 * Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial e q.2 := rfl
end

theorem laurentMonomial_sub {K : Type u} [Field K] {r : ℕ}
    (e : Fin r → Kˣ) (a b : Fin r → ℤ) :
    Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial e (a - b) = Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial e a / Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial e b := by
  rw [eq_div_iff (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.laurentMonomial_ne_zero e b), ← Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.laurentMonomial_add_exponent, sub_add_cancel]

theorem isVertical_baseChangeLocalization {kk : Type u} [Field kk] [IsAlgClosed kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE} {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g A.K}
    {B : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelChainFrame L} {s : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE A.K} (hM : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelModel A L B s) {S : Subalgebra kk L.formField} (hS : S ∈ B.F.X)
    (hpi : L.formUniformizer ∈ Desingularization.LogRegularModels.nonUnits S) : Desingularization.SemistableReduction.LevelSubrings.IsVertical g (L.baseChangeLocalization S) := by
  obtain ⟨sp, 𝔰, -, hIdl, -, hDn, hX⟩ := hM.sp
  have hNO' := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.normalizedBlowupLiesOverLevelModel kk g A.K L A.variety sp s 𝔰 A.F.var hM.st.1.1 hIdl hDn
  have hSn : S ∈ Desingularization.LogRegularModels.normalizedBlowup sp.𝒳 𝔰 := hX ▸ hS
  obtain ⟨S0, hS0, -, -, -, -, -, -, hdS0⟩ := id hSn
  have hpi0 : L.formUniformizer ∈ Desingularization.LogRegularModels.nonUnits S0 := ⟨sp.pin S0 hS0, fun hu => hpi.2 ⟨hpi.1, hu.2.1, hdS0.1 hu.2.2⟩⟩
  obtain ⟨R1, -, -, rfl⟩ := sp.vert S0 hS0 hpi0
  have hO : L.subfieldIntegers ⊆ (S : Set L.formField) := fun y ⟨x, _, hx1, hy⟩ =>
    hdS0.1 (show L.incl y ∈ R1 by rw [hy]; exact R1.algebraMap_mem (⟨x, hx1⟩ : g.vE.integer))
  obtain ⟨R', hR', hd'⟩ := hNO'.2 S hSn hO
  have := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isLocalRing_of_mem_normalizedBlowup hR'
  have hpR : algebraMap g.Eb A.K L.ϖ ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R' := by rw [← L.embedding_formUniformizer_eq_uniformizer]; exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.embedding_mem_nonUnits_of_mem_nonUnits L R' hd' hpi
  have hV' : Desingularization.SemistableReduction.LevelSubrings.IsVertical g R' := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraMap_mem_nonUnits_of_valuation_lt_one R' L.ne hpR g.π_lt
  have h1 : (1 : L.baseChangeSubalgebra S) ∉ L.extendedMaximalIdeal S := fun h => (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.coe_mem_nonUnits_of_mem_nonUnitIdeal L R' hV' hd' h).2 ⟨R'.one_mem, one_ne_zero, by simp⟩
  have h := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.embedding_mem_nonunitsIn_baseChangeLocalization L S h1 hpi
  rw [L.embedding_formUniformizer_eq_uniformizer] at h
  exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraMap_mem_nonUnits_of_valuation_lt_one _ L.ne h g.π_lt

theorem sncOfSemistable_of_existsLogChartAtSemistablePoint {kk : Type u} [Field kk] [IsAlgClosed kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) (hCS : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsLogChartAtSemistablePoint g)
    (hCG : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.PointsOfLogChartGood (vk := g.vE)) (hChartExponentMemUnitFaceGroup : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.ChartExponentMemUnitFaceGroup (vk := g.vE))
    (hExponentEqZeroOfIsUnitTerm : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.ExponentEqZeroOfIsUnitTerm (vk := g.vE)) (hSI : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.SemistableIffSimplexMonoid (vk := g.vE)) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.SncOfSemistable g := by
  intro A L B s hM S hS hpi hss
  have hV : Desingularization.SemistableReduction.LevelSubrings.IsVertical g (L.baseChangeLocalization S) := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isVertical_baseChangeLocalization hM hS hpi
  obtain ⟨A'', r, c, d, e, Q, y, W, a₀, hlc, hR, hcen, ϖ, hϖ0, hϖ1, hQ⟩ := hCS A L B s hM S hS hpi hss
  have hPt : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsPoint (L.baseChangeLocalization S) := ⟨A'', hlc.1, hR⟩
  obtain ⟨C, φ, hsurj, c2, c3, -, c5, c6, -⟩ := hCG A.K A.boundaryIdeal A'' r c d e Q y W a₀ hlc (L.baseChangeLocalization S) hR
  have hinj : Function.Injective φ := by
    refine (injective_iff_map_eq_zero φ).2 fun a ha => ?_
    obtain ⟨c0, hc0, hu⟩ := c5 a ha
    have hcl := hChartExponentMemUnitFaceGroup A.K A.boundaryIdeal A'' r c d e Q y W a₀ hlc (L.baseChangeLocalization S) hR (c0, a) hc0 hu
    have hle : AddSubgroup.closure {a | ∃ b ∈ Q, b.1 ≠ 0 ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn (L.baseChangeLocalization S) (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e b) ∧ a = b.2}
        ≤ ⊥ := by
      rw [AddSubgroup.closure_le]
      rintro _ ⟨b, hb, hb0, hbu, rfl⟩
      exact AddSubgroup.mem_bot.2 (hcen b hb hb0 hbu)
    exact AddSubgroup.mem_bot.1 (hle hcl)
  let φe : (Fin r → ℤ) ≃+ (Fin C.r → ℤ) := AddEquiv.ofBijective φ ⟨hinj, hsurj⟩
  have hr : r = C.r := by
    have h := φe.toIntLinearEquiv.finrank_eq
    simpa using h
  subst hr
  choose ca hca0 hcaU using c6
  have hcav : ∀ a, g.vE (ca a) ≠ 0 := fun a => (Valuation.ne_zero_iff _).2 (hca0 a)
  have hν : ∀ a b, g.vE (ca (a + b)) = g.vE (ca a) * g.vE (ca b) := by
    intro a b
    have hU := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnitIn_div (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnitIn_mul_of_isUnitIn_subalgebra (hcaU a) (hcaU b)) (hcaU (a + b))
    have heq : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial e a / Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm C.e (ca a, φ a) *
        (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial e b / Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm C.e (ca b, φ b)) /
        (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial e (a + b) / Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm C.e (ca (a + b), φ (a + b))) =
        algebraMap g.Eb A.K (ca (a + b) / (ca a * ca b)) := by
      simp only [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.monomialTerm_eq, map_add, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.laurentMonomial_add_exponent, map_div₀, map_mul]
      have := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.laurentMonomial_ne_zero e a
      have := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.laurentMonomial_ne_zero e b
      have := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.laurentMonomial_ne_zero C.e (φ a)
      have := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.laurentMonomial_ne_zero C.e (φ b)
      have := (map_ne_zero (algebraMap g.Eb A.K)).2 (hca0 a)
      have := (map_ne_zero (algebraMap g.Eb A.K)).2 (hca0 b)
      have := (map_ne_zero (algebraMap g.Eb A.K)).2 (hca0 (a + b))
      field_simp
    rw [heq] at hU
    have h1 := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.valuation_eq_one_of_isUnitIn_algebraMap _ hV hU
    rw [map_div₀, map_mul] at h1
    exact (div_eq_one_iff_eq (mul_ne_zero (hcav a) (hcav b))).1 h1
  have hν0 : g.vE (ca 0) = 1 := by
    have h := hν 0 0
    rw [add_zero] at h
    exact mul_left_cancel₀ (hcav 0) (h.symm.trans (mul_one _).symm) |>.symm |>.symm
  let χ : Fin C.r → g.Ebˣ := fun i => Units.mk0 (ca (Pi.single i 1))⁻¹ (inv_ne_zero (hca0 _))
  have hχ0 : ∀ i, g.vE (χ i : g.Eb) ≠ 0 := fun i => (Valuation.ne_zero_iff _).2 (Units.ne_zero _)
  have hχv : ∀ a : Fin C.r → ℤ, g.vE ((∏ i, χ i ^ a i : g.Ebˣ) : g.Eb) = ∏ i, g.vE (χ i : g.Eb) ^ a i := by
    intro a
    rw [Units.coe_prod, map_prod]
    simp only [Units.val_zpow_eq_zpow_val, map_zpow₀]
  let Pf : (Fin C.r → ℤ) → ℝ≥0 := fun a => g.vE ((∏ i, χ i ^ a i : g.Ebˣ) : g.Eb) * g.vE (ca a)
  have Padd : ∀ a b, Pf (a + b) = Pf a * Pf b := by
    intro a b
    simp only [Pf, hχv, hν, Pi.add_apply]
    rw [Finset.prod_congr rfl (fun i _ => zpow_add₀ (hχ0 i) (a i) (b i)), Finset.prod_mul_distrib]
    ring
  have P0 : Pf 0 = 1 := by simp [Pf, hν0]
  have P1 : ∀ j, Pf (Pi.single j 1) = 1 := by
    intro j
    simp only [Pf, hχv]
    rw [Finset.prod_eq_single j (fun i _ hij => by rw [Pi.single_eq_of_ne hij, zpow_zero]) (by simp)]
    rw [Pi.single_eq_same, zpow_one]
    simp only [χ, Units.val_mk0, map_inv₀]
    exact inv_mul_cancel₀ (hcav _)
  have Psingle : ∀ j (n : ℤ), Pf (Pi.single j n) = 1 := by
    intro j n
    induction n using Int.induction_on with
    | zero => rw [Pi.single_zero]; exact P0
    | succ n ih => rw [Pi.single_add, Padd, ih, P1, one_mul]
    | pred n ih =>
      have h := Padd (Pi.single j (-(n : ℤ) - 1)) (Pi.single j 1)
      rw [← Pi.single_add, sub_add_cancel, ih, P1, mul_one] at h
      exact h.symm
  have Pall : ∀ a, Pf a = 1 := by
    intro a
    rw [← Finset.univ_sum_single a]
    exact Finset.sum_induction _ (fun x => Pf x = 1) (fun x y hx hy => by rw [Padd, hx, hy, one_mul]) P0
      (fun i _ => Psingle i (a i))
  have hmemQ : ∀ q q'' : g.Eb × (Fin C.r → ℤ), q.2 = q''.2 → g.vE q.1 = g.vE q''.1 → q'' ∈ C.monoid → q ∈ C.monoid := by
    intro q q'' h2 hv hq'' s
    have h := hq'' s
    rw [map_mul, ← hv, ← h2, ← map_mul] at h
    exact h
  refine (hSI A.K A.boundaryIdeal (L.baseChangeLocalization S) hPt C).2 (Or.inr ⟨φe.symm, χ, ϖ, hϖ0, hϖ1, fun q' => ?_⟩)
  have hφa : φ (φe.symm q'.2) = q'.2 := φe.apply_symm_apply q'.2
  have hPa : g.vE ((∏ i, χ i ^ (φe.symm q'.2) i : g.Ebˣ) : g.Eb) * g.vE (ca (φe.symm q'.2)) = 1 := Pall _
  by_cases h0 : q'.1 = 0
  · constructor
    · intro _
      exact ⟨by simp [h0], fun i => by simp [h0]⟩
    · intro _ s
      simp [h0]
  constructor
  · intro hq'
    obtain ⟨q, hq, f0, hf0, hq1, hf01, hf0U, hU⟩ := c3 q' hq' h0
    have hf02 : f0.2 = 0 := hcen f0 hf0 hf01 hf0U
    have hf0n : g.vE f0.1 = 1 := by
      have h := hf0U
      rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.monomialTerm_eq, hf02, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.laurentMonomial_zero_exponent, mul_one] at h
      exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.valuation_eq_one_of_isUnitIn_algebraMap _ hV h
    have hκ0 : q'.1 * f0.1 / (q.1 * ca q.2) ≠ 0 :=
      div_ne_zero (mul_ne_zero h0 hf01) (mul_ne_zero hq1 (hca0 _))
    have hT : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn (L.baseChangeLocalization S) (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm C.e (q'.1 * f0.1 / (q.1 * ca q.2), q'.2 - φ q.2)) := by
      have h := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnitIn_mul_of_isUnitIn_subalgebra hU (hcaU q.2)
      convert h using 1
      simp only [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.monomialTerm_eq, hf02, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.laurentMonomial_zero_exponent, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.laurentMonomial_sub, map_div₀, map_mul]
      have := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.laurentMonomial_ne_zero e q.2
      have := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.laurentMonomial_ne_zero C.e q'.2
      have := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.laurentMonomial_ne_zero C.e (φ q.2)
      have := (map_ne_zero (algebraMap g.Eb A.K)).2 hq1
      have := (map_ne_zero (algebraMap g.Eb A.K)).2 (hca0 q.2)
      have := (map_ne_zero (algebraMap g.Eb A.K)).2 hf01
      field_simp
    have h2 : q'.2 - φ q.2 = 0 := hExponentEqZeroOfIsUnitTerm A.K A.boundaryIdeal (L.baseChangeLocalization S) hPt C _ hκ0 hT
    have hq2 : q'.2 = φ q.2 := sub_eq_zero.1 h2
    have haq : φe.symm q'.2 = q.2 := by rw [hq2]; exact φe.symm_apply_apply q.2
    have hκn : g.vE (q'.1 * f0.1 / (q.1 * ca q.2)) = 1 := by
      have h := hT
      rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.monomialTerm_eq, h2, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.laurentMonomial_zero_exponent, mul_one] at h
      exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.valuation_eq_one_of_isUnitIn_algebraMap _ hV h
    have hv' : g.vE q'.1 = g.vE q.1 * g.vE (ca q.2) := by
      rw [map_div₀, map_mul, map_mul, hf0n, mul_one] at hκn
      exact (div_eq_one_iff_eq (mul_ne_zero ((Valuation.ne_zero_iff _).2 hq1) (hcav _))).1 hκn
    obtain ⟨hq1le, hqi⟩ := (hQ q).1 hq
    rw [haq] at hPa ⊢
    refine ⟨?_, fun i => ?_⟩
    · calc g.vE (q'.1 * ((∏ i, χ i ^ q.2 i : g.Ebˣ) : g.Eb))
          = g.vE q.1 * (g.vE ((∏ i, χ i ^ q.2 i : g.Ebˣ) : g.Eb) * g.vE (ca q.2)) := by rw [map_mul, hv']; ring
        _ = g.vE q.1 := by rw [hPa, mul_one]
        _ ≤ 1 := hq1le
    · calc g.vE (q'.1 * ((∏ i, χ i ^ q.2 i : g.Ebˣ) : g.Eb) * ϖ ^ q.2 i)
          = g.vE (q.1 * ϖ ^ q.2 i) * (g.vE ((∏ i, χ i ^ q.2 i : g.Ebˣ) : g.Eb) * g.vE (ca q.2)) := by
            rw [map_mul, map_mul, map_mul, hv']; ring
        _ = g.vE (q.1 * ϖ ^ q.2 i) := by rw [hPa, mul_one]
        _ ≤ 1 := hqi i
  · rintro ⟨hl1, hl2⟩
    have hcc : (q'.1 * ((∏ i, χ i ^ (φe.symm q'.2) i : g.Ebˣ) : g.Eb), φe.symm q'.2) ∈ Q := (hQ _).2 ⟨hl1, hl2⟩
    have hcc0 : q'.1 * ((∏ i, χ i ^ (φe.symm q'.2) i : g.Ebˣ) : g.Eb) ≠ 0 := mul_ne_zero h0 (Units.ne_zero _)
    obtain ⟨q'', hq'', hq''0, hq''2, hU⟩ := c2 _ hcc hcc0
    have hq''2' : q''.2 = φ (φe.symm q'.2) := hq''2
    have hT := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnitIn_div hU (hcaU (φe.symm q'.2))
    have heq : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e (q'.1 * ((∏ i, χ i ^ (φe.symm q'.2) i : g.Ebˣ) : g.Eb), φe.symm q'.2) /
        Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm C.e q'' / (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial e (φe.symm q'.2) /
          Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm C.e (ca (φe.symm q'.2), φ (φe.symm q'.2))) =
        algebraMap g.Eb A.K (q'.1 * ((∏ i, χ i ^ (φe.symm q'.2) i : g.Ebˣ) : g.Eb) * ca (φe.symm q'.2) / q''.1) := by
      rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.monomialTerm_eq, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.monomialTerm_eq, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.monomialTerm_eq, hq''2']
      simp only [map_div₀, map_mul]
      have := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.laurentMonomial_ne_zero e (φe.symm q'.2)
      have := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.laurentMonomial_ne_zero C.e (φ (φe.symm q'.2))
      have := (map_ne_zero (algebraMap g.Eb A.K)).2 hq''0
      have := (map_ne_zero (algebraMap g.Eb A.K)).2 (hca0 (φe.symm q'.2))
      have := (map_ne_zero (algebraMap g.Eb A.K)).2 hcc0
      field_simp
    rw [heq] at hT
    have hn := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.valuation_eq_one_of_isUnitIn_algebraMap _ hV hT
    rw [map_div₀, map_mul, map_mul, mul_assoc, hPa, mul_one] at hn
    have hv'' : g.vE q'.1 = g.vE q''.1 := (div_eq_one_iff_eq ((Valuation.ne_zero_iff _).2 hq''0)).1 hn
    exact hmemQ q' q'' (by rw [hq''2', hφa]) hv'' hq''

theorem verticalSncPointsGoodOrSemistable_of_logCharts {kk : Type u} [Field kk] [IsAlgClosed kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) (hCh : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsLogChartOfMultOne g) (hCS : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsLogChartAtSemistablePoint g)
    (hCG : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.PointsOfLogChartGood (vk := g.vE)) (hChartExponentMemUnitFaceGroup : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.ChartExponentMemUnitFaceGroup (vk := g.vE))
    (hExponentEqZeroOfIsUnitTerm : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.ExponentEqZeroOfIsUnitTerm (vk := g.vE)) (hSI : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.SemistableIffSimplexMonoid (vk := g.vE)) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.VerticalSncPointsGoodOrSemistable g :=
  Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.verticalSncPointsGoodOrSemistable_of_existsLogChart g hCh hCG (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.sncOfSemistable_of_existsLogChartAtSemistablePoint g hCS hCG hChartExponentMemUnitFaceGroup hExponentEqZeroOfIsUnitTerm hSI)

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
