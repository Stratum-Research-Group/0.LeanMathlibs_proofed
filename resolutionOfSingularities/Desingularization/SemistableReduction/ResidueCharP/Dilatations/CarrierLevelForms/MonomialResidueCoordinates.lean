import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.ChartLocalRingLift
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.LogChartAxioms
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.Dilatation

variable {kk : Type u} [Field kk] {g : RankOneBase kk} {X : DilatationContext g}

private theorem isUnitIn_mul_of_isUnitIn_of_isUnitIn {F : Type u} [Field F] [Algebra kk F] {R : Subalgebra kk F} {x y : F} (hx : Desingularization.LogRegularModels.IsUnitIn R x) (hy : Desingularization.LogRegularModels.IsUnitIn R y) :
    Desingularization.LogRegularModels.IsUnitIn R (x * y) :=
  ⟨mul_mem hx.1 hy.1, mul_ne_zero hx.2.1 hy.2.1, by rw [mul_inv]; exact mul_mem hx.2.2 hy.2.2⟩

private theorem isUnitIn_inv_of_isUnitIn {F : Type u} [Field F] [Algebra kk F] {R : Subalgebra kk F} {x : F} (hx : Desingularization.LogRegularModels.IsUnitIn R x) : Desingularization.LogRegularModels.IsUnitIn R x⁻¹ :=
  ⟨hx.2.2, inv_ne_zero hx.2.1, by rw [inv_inv]; exact hx.1⟩

private theorem isUnitIn_pow_of_isUnitIn {F : Type u} [Field F] [Algebra kk F] {R : Subalgebra kk F} {x : F} (hx : Desingularization.LogRegularModels.IsUnitIn R x) (n : ℕ) : Desingularization.LogRegularModels.IsUnitIn R (x ^ n) :=
  ⟨pow_mem hx.1 n, pow_ne_zero n hx.2.1, by rw [← inv_pow]; exact pow_mem hx.2.2 n⟩

theorem laurentMonomial_eq_prod {F : Type u} [Field F] {r : ℕ} (e : Fin r → Fˣ) (a : Fin r → ℤ) : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e a = ∏ i, (e i : F) ^ a i := by
  simp [Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial, Units.coe_prod, Units.val_zpow_eq_zpow_val]

private theorem prod_zpow_add {F : Type u} [Field F] {r : ℕ} (e : Fin r → Fˣ) (a b : Fin r → ℤ) :
    ∏ i, (e i : F) ^ (a + b) i = (∏ i, (e i : F) ^ a i) * ∏ i, (e i : F) ^ b i := by
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by rw [Pi.add_apply, zpow_add₀ (Units.ne_zero _)]

private theorem prod_zpow_neg {F : Type u} [Field F] {r : ℕ} (e : Fin r → Fˣ) (a : Fin r → ℤ) :
    ∏ i, (e i : F) ^ (-a) i = (∏ i, (e i : F) ^ a i)⁻¹ := by
  rw [← Finset.prod_inv_distrib]
  exact Finset.prod_congr rfl fun i _ => by rw [Pi.neg_apply, zpow_neg]

private theorem prod_zpow_nsmul {F : Type u} [Field F] {r : ℕ} (e : Fin r → Fˣ) (a : Fin r → ℤ) (n : ℕ) :
    ∏ i, (e i : F) ^ (n • a) i = (∏ i, (e i : F) ^ a i) ^ n := by
  rw [← Finset.prod_pow]
  exact Finset.prod_congr rfl fun i _ => by rw [Pi.smul_apply, nsmul_eq_mul, zpow_mul', zpow_natCast]

private theorem prod_zpow_ne_zero {F : Type u} [Field F] {r : ℕ} (e : Fin r → Fˣ) (a : Fin r → ℤ) : ∏ i, (e i : F) ^ a i ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (Units.ne_zero _)

private theorem prod_zpow_single {F : Type u} [Field F] {r : ℕ} (e : Fin r → Fˣ) (i : Fin r) :
    ((∏ j, e j ^ (Pi.single i (1 : ℤ) : Fin r → ℤ) j : Fˣ) : F) = e i := by
  rw [Finset.prod_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zpow_zero]) (fun h => absurd (Finset.mem_univ i) h)]
  simp

theorem residueChart_eq_residueImage (hρ : IsResidueMap X.L X.ξ X.ρ) {P : LocalData X} {M : ℕ} (hS : BlowupRingCondition M P) : P.residueImage = imageSubalgebra X.ρ P.unitFractionAlgebra := by
  ext z
  show z ∈ imageSubalgebra X.ρ P.centerDilatedAlgebra ↔ _
  rw [mem_residueImage_iff_exists_lift hρ, mem_residueImage_iff_exists_lift hρ]
  constructor
  · rintro ⟨f, hf, hl⟩
    obtain ⟨c, hc, hd⟩ := hS.resA f hf
    refine ⟨c, hc, ?_⟩
    have := lift_sub hl ((lift_zero_iff_mem_nonunitsIn hρ).2 hd)
    rwa [sub_sub_cancel, sub_zero] at this
  · rintro ⟨f, hf, hl⟩
    exact ⟨f, chartAlgebra_le_chartLocalRing hf, hl⟩

theorem isPoint_of_mem_normalizedBlowup [Desingularization.PerfectBaseField kk] {𝒬 : List X.L.FormField} (hX : X.Hypotheses 𝒬) {T : Subalgebra kk X.K'} (hT : T ∈ Desingularization.LogRegularModels.normalizedBlowup X.F'.X X.a) : Desingularization.SemistableReduction.BirationalAlgebra.IsPoint T := by
  obtain ⟨hv, -⟩ := Desingularization.SemistableReduction.LevelIdeals.ChartAxioms.normalizedBlowupIsVariety kk X.K' X.A.j X.F' X.F'.X X.a X.F'.var X.F'.inv hX.st.1.1 hX.st.1.2.1
  obtain ⟨A, hA, hR, -⟩ := (Desingularization.SemistableReduction.LevelIdeals.ChartAxioms.normalVarietyProperties kk).pt hv hT
  exact ⟨A, hA, hR⟩

theorem prod_zpow_mem_of_mem_exponents {F : Type u} [Field F] [Algebra kk F] {R : Subalgebra kk F} {πR : Set F} (C : Desingularization.LogRegularModels.LogCoordinates R πR) {a : Fin C.r → ℤ} (ha : a ∈ C.Q) :
    ((∏ i, C.e i ^ a i : Fˣ) : F) ∈ R := by
  by_cases h0 : a = 0
  · subst h0; simp [one_mem]
  · have : ((∏ i, C.e i ^ a i : Fˣ) : F) ∈ Desingularization.LogRegularModels.nonUnits R := by
      rw [C.maxl]; exact Submodule.subset_span (Or.inl ⟨a, ha, h0, rfl⟩)
    exact this.1

theorem existsCoordinatesOfMonomialResidue [Desingularization.PerfectBaseField kk] (g : RankOneBase kk) : ExistsCoordinatesOfMonomialResidue g := by
  intro X D hD hX P M hP hS hT hz
  have hρ := hX.res
  have hTe := residueChart_eq_residueImage hρ hS
  rw [← hTe] at hT hz
  obtain ⟨z, hjz, hzm, hzπ⟩ := hz
  obtain ⟨C, hC⟩ := (hX.snc _ hT).1
  have hpt := isPoint_of_mem_normalizedBlowup hX hT
  have hMonomialDivisorUnitMulMonomial := Desingularization.SemistableReduction.LevelIdeals.ChartAxioms.monomialDivisorUnitTimesMonomial kk
  have hMonomialUnitExpZero := Desingularization.SemistableReduction.LevelIdeals.ChartAxioms.monomialUnitExponentZero kk
  obtain ⟨a, haQ, hau⟩ := hMonomialDivisorUnitMulMonomial X.K' _ P.residueImage hpt C z hzm
  rw [laurentMonomial_eq_prod] at hau
  have ha0 : ∀ i, 0 ≤ a i := (hC a).1 haQ
  obtain ⟨a₀, ha₀Q, hord, hrad⟩ := C.bdry
  have ha₀1 : ∀ i, 1 ≤ a₀ i := by
    intro i
    obtain ⟨m, hm⟩ := hord (Pi.single i 1) ((hC _).2 fun l => by
      by_cases h : l = i
      · subst h; simp
      · simp [Pi.single_eq_of_ne h])
    have h1 := (hC _).1 hm i
    rw [Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, nsmul_eq_mul] at h1
    have h0 := (hC a₀).1 ha₀Q i
    by_contra hc
    have : a₀ i = 0 := by omega
    rw [this, mul_zero] at h1
    omega
  have hzT : z ∈ P.residueImage := hzm.1
  have hzrad : z ∈ Desingularization.LogRegularModels.radical P.residueImage (Desingularization.LogRegularModels.pullback X.F'.X X.F'.π P.residueImage) :=
    ⟨hzT, 1, by rw [pow_one]; exact Submodule.subset_span hzπ⟩
  rw [hrad] at hzrad
  obtain ⟨-, n, hn⟩ := hzrad
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 hn
  have hm₀T : ((∏ i, C.e i ^ a₀ i : X.K'ˣ) : X.K') ∈ P.residueImage := prod_zpow_mem_of_mem_exponents C ha₀Q
  have hm₀E : ((∏ i, C.e i ^ a₀ i : X.K'ˣ) : X.K') = ∏ i, (C.e i : X.K') ^ a₀ i := by rw [← laurentMonomial_eq_prod]; rfl
  have ht' : (t : X.K') * ∏ i, (C.e i : X.K') ^ a₀ i = z ^ n := by rw [← hm₀E, ← ht]; rfl
  have hz0 : z ≠ 0 := hzm.2.1
  have ht0 : (t : X.K') ≠ 0 := by
    intro h; rw [h, zero_mul] at ht'; exact pow_ne_zero n hz0 ht'.symm
  have htm : (t : X.K') ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X.F'.X X.F'.π) P.residueImage := by
    refine ⟨t.2, ht0, fun f hf => ?_⟩
    obtain ⟨hfT, k, hk⟩ := hzm.2.2 hf
    obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.1 hk
    refine ⟨hfT, k * n, ?_⟩
    have hs' : (s : X.K') * z = f ^ k := by rw [← hs]; rfl
    have hc : (s : X.K') ^ n * ((∏ i, C.e i ^ a₀ i : X.K'ˣ) : X.K') ∈ P.residueImage := mul_mem (pow_mem s.2 n) hm₀T
    have : f ^ (k * n) = ((⟨_, hc⟩ : P.residueImage) : X.K') * (t : X.K') := by
      show f ^ (k * n) = (s : X.K') ^ n * ((∏ i, C.e i ^ a₀ i : X.K'ˣ) : X.K') * (t : X.K')
      rw [pow_mul, ← hs', mul_pow, ← ht', hm₀E]; ring
    rw [this]
    exact Submodule.smul_mem _ (⟨_, hc⟩ : P.residueImage) (Submodule.mem_span_singleton_self _)
  obtain ⟨a', ha'Q, ha'u⟩ := hMonomialDivisorUnitMulMonomial X.K' _ P.residueImage hpt C _ htm
  rw [laurentMonomial_eq_prod] at ha'u
  have hEa := prod_zpow_ne_zero C.e a
  have hEa' := prod_zpow_ne_zero C.e a'
  have hEa₀ := prod_zpow_ne_zero C.e a₀
  have key : ∏ i, (C.e i : X.K') ^ (n • a + -a₀ + -a') i = ((t : X.K') / ∏ i, (C.e i : X.K') ^ a' i) * ((z / ∏ i, (C.e i : X.K') ^ a i) ^ n)⁻¹ := by
    rw [prod_zpow_add, prod_zpow_add, prod_zpow_neg, prod_zpow_neg, prod_zpow_nsmul, div_pow, inv_div, ← ht']
    field_simp
  have hu0 : Desingularization.LogRegularModels.IsUnitIn P.residueImage (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e (n • a + -a₀ + -a')) := by
    rw [laurentMonomial_eq_prod, key]; exact isUnitIn_mul_of_isUnitIn_of_isUnitIn ha'u (isUnitIn_inv_of_isUnitIn (isUnitIn_pow_of_isUnitIn hau n))
  have hb := hMonomialUnitExpZero X.K' _ P.residueImage hpt C _ hu0
  have hna : ∀ i, (n : ℤ) * a i = a₀ i + a' i := by
    intro i
    have := congrFun hb i
    rw [Pi.add_apply, Pi.add_apply, Pi.neg_apply, Pi.neg_apply, Pi.smul_apply, nsmul_eq_mul, Pi.zero_apply] at this
    linarith
  have ha'0 : ∀ i, 0 ≤ a' i := (hC a').1 ha'Q
  have ha1 : ∀ i, 1 ≤ a i := by
    intro i
    have h1 := hna i; have h2 := ha₀1 i; have h3 := ha'0 i; have h4 := ha0 i
    by_contra hc
    have : a i = 0 := by omega
    rw [this, mul_zero] at h1
    omega
  have hlift : ∀ w ∈ P.residueImage, ∃ f ∈ P.unitFractionAlgebra, X.IsLiftOf f w := fun w hw => (mem_residueImage_iff_exists_lift hρ).1 (hTe ▸ hw)
  have heT : ∀ i, (C.e i : X.K') ∈ P.residueImage := by
    intro i
    have : (C.e i : X.K') ∈ Desingularization.LogRegularModels.nonUnits P.residueImage := by
      rw [C.maxl]; refine Submodule.subset_span (Or.inl ⟨Pi.single i 1, (hC _).2 fun l => ?_, fun h => ?_, (prod_zpow_single C.e i).symm⟩)
      · by_cases h : l = i
        · subst h; simp
        · simp [Pi.single_eq_of_ne h]
      · have := congrFun h i; simp at this
    exact this.1
  have hyT : ∀ i, C.y i ∈ P.residueImage := fun i => by
    have : C.y i ∈ Desingularization.LogRegularModels.nonUnits P.residueImage := by rw [C.maxl]; exact Submodule.subset_span (Or.inr ⟨i, rfl⟩)
    exact this.1
  have hWMemResidueImage : ∀ i, C.W i ∈ P.residueImage := fun i => by
    have := (C.res.1 (MvPolynomial.X i) (MvPolynomial.X_ne_zero i)).1
    rwa [MvPolynomial.aeval_X] at this
  choose ef hefA hefl using fun i => hlift _ (heT i)
  choose yf hyfA hyfl using fun i => hlift _ (hyT i)
  choose Wf hWfA hWfl using fun i => hlift _ (hWMemResidueImage i)
  let μ : Fin C.r → ℕ := fun i => (a i).toNat
  have hμ : ∀ i, ((μ i : ℕ) : ℤ) = a i := fun i => Int.toNat_of_nonneg (ha0 i)
  let co : LogCoordChoice P := ⟨C, ef, yf, Wf, μ⟩
  refine ⟨co, ⟨hT, hC, hS.P1, hS.resA, ?_, fun i => ⟨hefA i, hefl i⟩, fun i => ⟨hyfA i, hyfl i⟩, fun i => ⟨hWfA i, hWfl i⟩,
    fun i => by show 1 ≤ (a i).toNat; have := ha1 i; omega, ?_⟩⟩
  · intro f hf hn
    have hj0 : P.j ≠ 0 := hP.ju.2.1
    obtain ⟨hq, hqn⟩ := hS.small f hf hn
    have he : f / P.j ^ M = P.j * (f / P.j ^ (M + 1)) := by field_simp; ring
    rw [he]
    have hjA : P.j ∈ P.centerDilatedAlgebra := chartAlgebra_le_chartLocalRing (base_le_chartAlgebra hP.jmem.1)
    refine ⟨mul_mem hjA hq, ?_⟩
    obtain ⟨hq1, hq2⟩ := (lift_zero_iff_mem_nonunitsIn hρ).2 hqn
    have := lift_mul (lift_residue (hP.le (chartLocalRing_le_point hP hjA))) ((lift_zero_iff_mem_nonunitsIn hρ).2 hqn)
    rw [mul_zero] at this
    exact (lift_zero_iff_mem_nonunitsIn hρ).1 this
  · have hj0 : P.j ≠ 0 := hP.ju.2.1
    have hem : co.monomial (fun i => ((μ i : ℕ) : ℤ)) = ∏ i, ef i ^ μ i := by
      show ∏ i, ef i ^ ((μ i : ℕ) : ℤ) = _
      exact Finset.prod_congr rfl fun i _ => zpow_natCast _ _
    have hemA : ∏ i, ef i ^ μ i ∈ P.unitFractionAlgebra := prod_mem fun i _ => pow_mem (hefA i) _
    have hemL : X.IsLiftOf (∏ i, ef i ^ μ i) (∏ i, (C.e i : X.K') ^ a i) := by
      have := lift_prod Finset.univ (fun i _ => lift_pow (hefl i) (μ i))
      convert this using 2 with i
      rw [← hμ i, zpow_natCast]
    have hem0 : ∏ i, ef i ^ μ i ≠ 0 := by
      rw [← hem]
      exact Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (isUnitIn_of_lift_ne_zero hρ (hefl i) (Units.ne_zero _)).2.1
    obtain ⟨u, huA, hul⟩ := hlift _ hau.1
    have huB := isUnitIn_chartLocalRing_of_lift_isUnitIn hρ hP (chartAlgebra_le_chartLocalRing huA) hul hau
    have hdL : X.IsLiftOf (P.j - u * ∏ i, ef i ^ μ i) 0 := by
      have := lift_sub hjz (lift_mul hul hemL)
      rwa [div_mul_cancel₀ _ hEa, sub_self] at this
    have hdA : P.j - u * ∏ i, ef i ^ μ i ∈ P.unitFractionAlgebra := sub_mem (base_le_chartAlgebra hP.jmem.1) (mul_mem huA hemA)
    obtain ⟨hpB, hpN⟩ := hS.small _ hdA ((lift_zero_iff_mem_nonunitsIn hρ).1 hdL)
    set p := (P.j - u * ∏ i, ef i ^ μ i) / P.j ^ (M + 1) with hpdef
    have hp : p * P.j ^ (M + 1) = P.j - u * ∏ i, ef i ^ μ i := div_mul_cancel₀ _ (pow_ne_zero _ hj0)
    have hjA : P.j ∈ P.centerDilatedAlgebra := chartAlgebra_le_chartLocalRing (base_le_chartAlgebra hP.jmem.1)
    have hjpN : P.j ^ M * p ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn X.ξ := by
      have := lift_mul (lift_pow (lift_residue (hP.le (chartLocalRing_le_point hP hjA))) M) ((lift_zero_iff_mem_nonunitsIn hρ).2 hpN)
      rw [mul_zero] at this
      exact (lift_zero_iff_mem_nonunitsIn hρ).1 this
    have hv := isUnitIn_one_sub_of_mem_nonunitsIn hP (mul_mem (pow_mem hjA M) hpB) hjpN
    have e1 : P.j * (1 - P.j ^ M * p) = u * ∏ i, ef i ^ μ i := by linear_combination (-1 : X.L.FormField) * hp
    have e2 : P.j / co.monomial (fun i => ((μ i : ℕ) : ℤ)) = u * (1 - P.j ^ M * p)⁻¹ := by
      rw [hem, div_eq_iff hem0, mul_right_comm, ← e1, mul_assoc, mul_inv_cancel₀ hv.2.1, mul_one]
    rw [e2]
    exact Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.IsUnitIn.mul huB (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.IsUnitIn.inv hv)

end Desingularization.SemistableReduction.LevelIdeals.Dilatation
