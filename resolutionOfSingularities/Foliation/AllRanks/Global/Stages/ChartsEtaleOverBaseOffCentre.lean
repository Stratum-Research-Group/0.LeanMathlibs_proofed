import Foliation.AllRanks.Global.Stages.ChartLocalisationsOffCentre

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Resolution Curves.GlobalStep Stages

universe u

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem isUnitIn_subalgebraE_mul {T : Subalgebra k E} {x y : E} (hx : IsUnitIn T x) (hy : IsUnitIn T y) : IsUnitIn T (x * y) :=
  ⟨T.mul_mem hx.1 hy.1, mul_ne_zero hx.2.1 hy.2.1, by rw [mul_inv]; exact T.mul_mem hx.2.2 hy.2.2⟩

theorem isUnitIn_subalgebraE_pow {T : Subalgebra k E} {x : E} (hx : IsUnitIn T x) (p : ℕ) : IsUnitIn T (x ^ p) :=
  ⟨T.pow_mem hx.1 p, pow_ne_zero p hx.2.1, by rw [← inv_pow]; exact T.pow_mem hx.2.2 p⟩

theorem inv_mem_left_of_mul_inv_mem {T : Subalgebra k E} {x y : E} (hy : y ∈ T) (hy0 : y ≠ 0) (h : (x * y)⁻¹ ∈ T) : x⁻¹ ∈ T := by
  have e : x⁻¹ = y * (x * y)⁻¹ := by
    rw [mul_inv, mul_comm x⁻¹ y⁻¹, ← mul_assoc, mul_inv_cancel₀ hy0, one_mul]
  rw [e]; exact T.mul_mem hy h

theorem inv_mem_right_of_mul_inv_mem {T : Subalgebra k E} {x y : E} (hx : x ∈ T) (hx0 : x ≠ 0) (h : (x * y)⁻¹ ∈ T) : y⁻¹ ∈ T :=
  inv_mem_left_of_mul_inv_mem hx hx0 (by rw [mul_comm]; exact h)

theorem exists_mem_spec_liesOver_of_toE_le_locE [Desingularization.PerfectBaseField k] (K : IntermediateField k E) {B : Subalgebra k E} {Q : Ideal B} (hQ : Q.IsPrime)
    {A₀ : Subalgebra k K} (hle : Statement.mapToExtension K A₀ ≤ locE B Q) : ∃ R ∈ spec A₀, LiesOverPoint K B Q R := by
  have hBase : SubalgebraSpectrumProperties k := ChartProperties.subalgebraSpectrumProperties k
  have hAS : A₀ ≤ (locE B Q).comap (K.val : K →ₐ[k] E) := fun x hx =>
    (Subalgebra.mem_comap _ _ _).2 (hle (Subalgebra.mem_map.2 ⟨x, hx, rfl⟩))
  obtain ⟨R, ⟨hRA, hdom⟩, -⟩ := hBase.centre (isLocalSubalgebra_locE_comap_val K hQ) hAS
  exact ⟨R, hRA, liesOver_of_dominates_locE_comap K hdom⟩

theorem exists_isEtaleOver_baseChart_of_offZ [Desingularization.PerfectBaseField k] (K : IntermediateField k E) {X : Model k K} {π : IdealSheaf k K} {Yl Y WY : Model k K}
    (hXv : IsNormalVariety X) (hWYv : IsNormalVariety WY) (hYWY : Y ⊆ WY)
    {B Bc : Subalgebra k E} (hBcB : Bc ≤ B) {g : E} (hg : g ∈ B) (hg0 : g ≠ 0)
    (Q' : Ideal (awayE B g)) (hQ' : Q'.IsPrime)
    (hEtB : ∀ Q : Ideal B, Q.IsPrime → PrimeOffZ K X π B Q → EtaleOverCoarseAt K Yl B (idealSet Q))
    (hYl : ∀ R ∈ Yl, PointOffZ K X π R → R ∈ Y)
    (hYlX : ∀ R ∈ Yl, ∃ R₀ ∈ X, Dominates R R₀)
    (hBcX : ∀ q : Ideal Bc, q.IsPrime → ∃ R ∈ X, LiesOverPoint K Bc q R)
    (hEtBc : ∀ q : Ideal Bc, q.IsPrime → PrimeOffZ K X π Bc q → EtaleOverCoarseAt K Y Bc (idealSet q))
    (hoff' : PrimeOffZ K X π (awayE B g) Q') :
    ∃ h ∈ awayE B g, h ∉ idealSet Q' ∧ IsEtaleOver Bc (awayE (awayE B g) h) := by
  have hb : SubalgebraSpectrumProperties k := ChartProperties.subalgebraSpectrumProperties k
  have hBle : B ≤ awayE B g := subalgebra_le_awayE B g
  haveI := hQ'
  let Q : Ideal B := Q'.comap (Subalgebra.inclusion hBle)
  have hQ : Q.IsPrime := Ideal.IsPrime.comap _
  have hlocEq : locE (awayE B g) Q' = locE B Q := locE_awayE_eq_locE_comap B hg hg0 Q' hQ'

  obtain ⟨R, hRX, hloR', hπR⟩ := hoff'
  have hloR : LiesOverPoint K B Q R := by
    show Dominates (locE B Q) _
    rw [← hlocEq]; exact hloR'
  have hoffQ : PrimeOffZ K X π B Q := ⟨R, hRX, hloR, hπR⟩

  obtain ⟨A₀, hA₀ch, hA₀Y, g₁, hg₁B, hg₁Q, hA₀le, het1⟩ := hEtB Q hQ hoffQ
  have hg₁Q' : (⟨g₁, hg₁B⟩ : B) ∉ Q := fun h => hg₁Q ⟨_, h, rfl⟩
  have hg₁0 : g₁ ≠ 0 := by rintro rfl; exact hg₁Q (zero_mem_idealSet Q)
  have hg₁loc : awayE B g₁ ≤ locE B Q := InitialCharts.awayE_le_of_le_inv_mem (InitialCharts.le_localizationAt B Q) (InitialCharts.inv_mem_localizationAt hg₁Q')
  have hg₁U : IsUnitIn (locE B Q) g₁ := ⟨InitialCharts.le_localizationAt B Q hg₁B, hg₁0, InitialCharts.inv_mem_localizationAt hg₁Q'⟩
  obtain ⟨Rl, hRlA, hloRl⟩ := exists_mem_spec_liesOver_of_toE_le_locE K hQ (hA₀le.trans hg₁loc)
  have hRlYl : Rl ∈ Yl := hA₀Y hRlA

  obtain ⟨R₂, hR₂X, hdom₂⟩ := hYlX Rl hRlYl
  have hlo₂ : LiesOverPoint K B Q R₂ := liesOver_of_liesOver_of_dominates K hloRl hdom₂
  have e₂ : R₂ = R := liesOver_unique_of_isVariety K hXv subset_rfl hQ hR₂X hRX hlo₂ hloR
  have hoffRl : PointOffZ K X π Rl := ⟨R₂, hR₂X, hdom₂, by rw [e₂]; exact hπR⟩
  have hRlY : Rl ∈ Y := hYl Rl hRlYl hoffRl

  let q : Ideal Bc := Q.comap (Subalgebra.inclusion hBcB)
  have hq : q.IsPrime := Ideal.IsPrime.comap _
  have hdomq : Dominates (locE B Q) (locE Bc q) := dominates_locE_comap hBcB Q hQ
  obtain ⟨R₃, hR₃X, hlo₃⟩ := hBcX q hq
  have e₃ : R₃ = R := liesOver_unique_of_isVariety K hXv subset_rfl hQ hR₃X hRX (InitialCharts.dominates_of_dominates_of_dominates hdomq hlo₃) hloR
  have hoffq : PrimeOffZ K X π Bc q := ⟨R₃, hR₃X, hlo₃, by rw [e₃]; exact hπR⟩

  obtain ⟨A₀', hA₀'ch, hA₀'Y, g₂, hg₂B, hg₂q, hA₀'le, het2⟩ := hEtBc q hq hoffq
  have hg₂q' : (⟨g₂, hg₂B⟩ : Bc) ∉ q := fun h => hg₂q ⟨_, h, rfl⟩
  have hg₂0 : g₂ ≠ 0 := by rintro rfl; exact hg₂q (zero_mem_idealSet q)
  have hg₂Q' : (⟨g₂, hBcB hg₂B⟩ : B) ∉ Q := fun h => hg₂q' h
  have hg₂U : IsUnitIn (locE B Q) g₂ := ⟨InitialCharts.le_localizationAt B Q (hBcB hg₂B), hg₂0, InitialCharts.inv_mem_localizationAt hg₂Q'⟩
  obtain ⟨R0, hR0A, hloR0⟩ := exists_mem_spec_liesOver_of_toE_le_locE K hq
    (hA₀'le.trans (InitialCharts.awayE_le_of_le_inv_mem (InitialCharts.le_localizationAt Bc q) (InitialCharts.inv_mem_localizationAt hg₂q')))
  have e0 : R0 = Rl := liesOver_unique_of_isVariety K hWYv hYWY hQ (hA₀'Y hR0A) hRlY (InitialCharts.dominates_of_dominates_of_dominates hdomq hloR0) hloRl
  have hRlA' : Rl ∈ spec A₀' := by rw [← e0]; exact hR0A

  obtain ⟨f, hfA, g', hg'A, hfU, hg'U, heq⟩ := exists_common_basicOpen_of_mem_spec hA₀ch hA₀'ch hRlA hRlA'
  have hfUE := isUnitIn_toE_coe_of_isUnitIn K hfU
  have hg'UE := isUnitIn_toE_coe_of_isUnitIn K hg'U
  have hfE : ((f : K) : E) ∈ Statement.mapToExtension K A₀ := (InitialCharts.coe_mem_toE_iff K).2 hfA
  have hgE : ((g' : K) : E) ∈ Statement.mapToExtension K A₀' := (InitialCharts.coe_mem_toE_iff K).2 hg'A
  have hf0 : ((f : K) : E) ≠ 0 := hfUE.2.1
  have hgE0 : ((g' : K) : E) ≠ 0 := hg'UE.2.1
  have hfUQ : IsUnitIn (locE B Q) ((f : K) : E) := ⟨hloRl.1 hfUE.1, hfUE.2.1, hloRl.1 hfUE.2.2⟩
  have hAstar : awayE (Statement.mapToExtension K A₀) ((f : K) : E) = awayE (Statement.mapToExtension K A₀') ((g' : K) : E) := by
    rw [← toE_away_eq_awayE_toE K A₀ f, heq, toE_away_eq_awayE_toE K A₀' g']

  obtain ⟨p, hp⟩ := (hb.mem_away hg₁B hg₁0).1 (hA₀le hfE)
  obtain ⟨bE, hbE⟩ : ∃ b : E, b = g₁ ^ p * ((f : K) : E) := ⟨_, rfl⟩
  have hbB : bE ∈ B := by rw [hbE]; exact hp
  have hbU : IsUnitIn (locE B Q) bE := by rw [hbE]; exact isUnitIn_subalgebraE_mul (isUnitIn_subalgebraE_pow hg₁U p) hfUQ
  have hb0 : bE ≠ 0 := hbU.2.1
  obtain ⟨H1, hH1⟩ : ∃ H : E, H = g₁ * (bE * g₂) := ⟨_, rfl⟩
  have hH1B : H1 ∈ B := by rw [hH1]; exact B.mul_mem hg₁B (B.mul_mem hbB (hBcB hg₂B))
  have hHU : IsUnitIn (locE B Q) H1 := by rw [hH1]; exact isUnitIn_subalgebraE_mul hg₁U (isUnitIn_subalgebraE_mul hbU hg₂U)
  have hH10 : H1 ≠ 0 := hHU.2.1
  have hH1Q' : H1 ∉ idealSet Q' := by
    rintro ⟨y, hy, hyE⟩
    apply InitialCharts.not_mem_of_isUnitIn_localizationAt hQ (y := ⟨H1, hH1B⟩) hHU
    show Subalgebra.inclusion hBle ⟨H1, hH1B⟩ ∈ Q'
    have e : Subalgebra.inclusion hBle ⟨H1, hH1B⟩ = y := Subtype.ext hyE.symm
    rw [e]; exact hy

  have hmemB : g * (bE * g₂) ∈ B := B.mul_mem hg (B.mul_mem hbB (hBcB hg₂B))
  have hne : g * (bE * g₂) ≠ 0 := mul_ne_zero hg0 (mul_ne_zero hb0 hg₂0)
  have hTeq1 : awayE (awayE B g) H1 = awayE B (g * H1) := (InitialCharts.awayE_mul_eq_awayE_awayE B hg hH1B hg0 hH10).symm
  have hTeq2 : awayE B (g * H1) = awayE (awayE B g₁) (g * (bE * g₂)) := by
    rw [show g * H1 = g₁ * (g * (bE * g₂)) by rw [hH1]; ring]
    exact InitialCharts.awayE_mul_eq_awayE_awayE B hg₁B hmemB hg₁0 hne
  have hBT : B ≤ awayE B (g * H1) := subalgebra_le_awayE B _
  have hgH : (g * H1)⁻¹ ∈ awayE B (g * H1) := inv_mem_awayE_self B _
  have hH1inv : (g₁ * (bE * g₂))⁻¹ ∈ awayE B (g * H1) := by
    rw [← hH1]; exact inv_mem_right_of_mul_inv_mem (hBT hg) hg0 hgH
  have hbg₂inv : (bE * g₂)⁻¹ ∈ awayE B (g * H1) := inv_mem_right_of_mul_inv_mem (hBT hg₁B) hg₁0 hH1inv
  have hbinv : bE⁻¹ ∈ awayE B (g * H1) := inv_mem_left_of_mul_inv_mem (hBT (hBcB hg₂B)) hg₂0 hbg₂inv
  have hg₂inv : g₂⁻¹ ∈ awayE B (g * H1) := inv_mem_right_of_mul_inv_mem (hBT hbB) hb0 hbg₂inv
  have hfinv : ((f : K) : E)⁻¹ ∈ awayE B (g * H1) := by
    have e : ((f : K) : E)⁻¹ = g₁ ^ p * bE⁻¹ := by
      rw [hbE, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hg₁0), one_mul]
    rw [e]; exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (hBT hg₁B) _) hbinv

  have e2 : IsEtaleOver (awayE B g₁) (awayE B (g * H1)) := by
    rw [hTeq2]; exact isEtaleOver_awayE (awayE B g₁) _ (subalgebra_le_awayE B g₁ hmemB) hne
  have e3 : IsEtaleOver (Statement.mapToExtension K A₀) (awayE B (g * H1)) := isEtaleOver_trans het1 e2
  have e4 : IsEtaleOver (Statement.mapToExtension K A₀) (awayE (Statement.mapToExtension K A₀) ((f : K) : E)) :=
    isEtaleOver_awayE _ _ hfE hf0
  have hAT : awayE (Statement.mapToExtension K A₀) ((f : K) : E) ≤ awayE B (g * H1) := InitialCharts.awayE_le_of_le_inv_mem e3.1 hfinv
  have e5 : IsEtaleOver (awayE (Statement.mapToExtension K A₀) ((f : K) : E)) (awayE B (g * H1)) :=
    InitialCharts.isEtaleOver_cancel e4 e3 hAT

  have e6 : IsEtaleOver Bc (awayE Bc g₂) := isEtaleOver_awayE Bc g₂ hg₂B hg₂0
  have e8 : IsEtaleOver (awayE Bc g₂) (awayE (awayE Bc g₂) ((g' : K) : E)) :=
    isEtaleOver_awayE _ _ (hA₀'le hgE) hgE0
  have e9 : IsEtaleOver (Statement.mapToExtension K A₀') (awayE (awayE Bc g₂) ((g' : K) : E)) := isEtaleOver_trans het2 e8
  have e10 : IsEtaleOver (Statement.mapToExtension K A₀') (awayE (Statement.mapToExtension K A₀) ((f : K) : E)) := by
    rw [hAstar]; exact isEtaleOver_awayE _ _ hgE hgE0
  have hAD : awayE (Statement.mapToExtension K A₀) ((f : K) : E) ≤ awayE (awayE Bc g₂) ((g' : K) : E) := by
    rw [hAstar]; exact InitialCharts.awayE_le_awayE_of_le hA₀'le _
  have e11 : IsEtaleOver (awayE (Statement.mapToExtension K A₀) ((f : K) : E)) (awayE (awayE Bc g₂) ((g' : K) : E)) :=
    InitialCharts.isEtaleOver_cancel e10 e9 hAD
  have hgEinv : ((g' : K) : E)⁻¹ ∈ awayE B (g * H1) :=
    hAT (by rw [hAstar]; exact inv_mem_awayE_self _ _)
  have hDT : awayE (awayE Bc g₂) ((g' : K) : E) ≤ awayE B (g * H1) :=
    InitialCharts.awayE_le_of_le_inv_mem (InitialCharts.awayE_le_of_le_inv_mem (fun x hx => hBT (hBcB hx)) hg₂inv) hgEinv
  have e12 : IsEtaleOver (awayE (awayE Bc g₂) ((g' : K) : E)) (awayE B (g * H1)) := InitialCharts.isEtaleOver_cancel e11 e5 hDT
  refine ⟨H1, hBle hH1B, hH1Q', ?_⟩
  rw [hTeq1]
  exact isEtaleOver_trans (isEtaleOver_trans e6 e8) e12

theorem constructedChartsEtaleOverBaseOffCentre : ConstructedChartsEtaleOverBaseOffCentre (k := k) (E := E) := by
  intro hk hc hE K halg F X π V Y CS hcov ρ n P hP S sys hch a g hg hg0 Q' hQ' hoff'
  haveI := hk
  haveI := hc
  haveI : Desingularization.PerfectBaseField k := Desingularization.PerfectBaseField.instPerfectBaseFieldOfIsAlgClosed k
  have hcov' := hcov
  obtain ⟨-, hXv, -, hVm, ⟨WY, hWYm, hYWY⟩, -, -, -, hcc, -⟩ := hcov'
  have hWYv : IsNormalVariety WY := by
    obtain ⟨J, hJ, -, hWJ, -⟩ := hWYm
    rw [hWJ]; exact ((ChartProperties.normalizedBlowupChartDescription k).var hXv hJ).1
  have hsys := hch.2.2.2.1 S.length le_rfl
  have hYlX : ∀ R ∈ S.coarseSpace S.length, ∃ R₀ ∈ X, Dominates R R₀ := by
    intro R hR
    obtain ⟨W, ⟨J, -, -, hWJ, -⟩, hYW⟩ := exists_isNormalizedBlowupModel_isOpenIn_of_isStageChain hcov hch S.length le_rfl
    have hRW : R ∈ normalizedBlowup X J := hWJ ▸ hYW.1 hR
    obtain ⟨R₂, hR₂X, -, -, -, -, -, -, hdom₂⟩ := hRW
    exact ⟨R₂, hR₂X, hdom₂⟩
  have hYl : ∀ R ∈ S.coarseSpace S.length, PointOffZ K X π R → R ∈ Y := by
    intro R hR hoff
    rw [← hch.1]
    exact mem_initialSpace_of_pointOffZ_of_isStageChain hcov hch S.length le_rfl R hR hoff
  obtain ⟨-, hbV, hadm, -, -, hAB, -, -⟩ := hcc ((sys S.length).pair a)
  have hBcX := exists_liesOver_of_toE_chart_le K X π V (CS.base ((sys S.length).pair a)) hbV hVm (CS.chart ((sys S.length).pair a))
    (hadm.1.trans hAB)
  exact exists_isEtaleOver_baseChart_of_offZ K hXv hWYv hYWY.1 (pairBaseChart_le_chart hP hsys a) hg hg0 Q' hQ'
    (fun Q hQ hoff => hsys.2.2.1 a Q hQ hoff) hYl hYlX hBcX
    (fun q hq hoff => coveredPairChartEtaleOffZ_holds _ hk hc hE K halg F X π V Y CS hcov _ q hq hoff) hoff'

end Foliation.AllRanks.Global.Stages
