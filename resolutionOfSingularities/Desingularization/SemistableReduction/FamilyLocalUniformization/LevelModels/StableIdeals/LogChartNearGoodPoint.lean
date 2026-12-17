import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.LevelChartAtVerticalPoint
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.LogChartAtSemistablePoint
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.SimplexMonoid
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.LogChartFiberCover
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.MultiplicityOneLogChart
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.ValuationVarietyAxioms
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.ChartExponentUnitFace
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.UnitTermExponents
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.LogChartsNearGoodPoints
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.FiniteTypeDimensionFormula
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.MonoidTermAlgebraNormality
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.EtaleOfUnramified
import Desingularization.SemistableReduction.LevelModels.PolytopeMonoid.GordanLemma
open scoped NNReal
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
universe u

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem pow_mem_nonunitsIn {R : Subalgebra g.vE.integer K} {x : K} (hx : x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R) {k : ℕ} (hk : 0 < k) :
    x ^ k ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [pow_succ]; exact Desingularization.SemistableReduction.LevelSubrings.mul_mem_nonunitsIn R (R.pow_mem hx.1 m) hx

theorem prod_mem_nonunitsIn {R : Subalgebra g.vE.integer K} {n : ℕ} (f : Fin n → K) (hf : ∀ i, f i ∈ R)
    (h : ∃ i, f i ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R) : ∏ i, f i ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R := by
  classical
  obtain ⟨i, hi⟩ := h
  rw [← Finset.mul_prod_erase _ f (Finset.mem_univ i), mul_comm]
  exact Desingularization.SemistableReduction.LevelSubrings.mul_mem_nonunitsIn R (Subalgebra.prod_mem _ fun j _ => hf j) hi

theorem one_notMem_extendedMaximalIdeal {kk : Type u} [Field kk] [IsAlgClosed kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE} {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g A.K}
    {B : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelChainFrame L} {s : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE A.K} (hM : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelModel A L B s) {S : Subalgebra kk L.formField} (hS : S ∈ B.F.X)
    (hpi : L.formUniformizer ∈ Desingularization.LogRegularModels.nonUnits S) : (1 : L.baseChangeSubalgebra S) ∉ L.extendedMaximalIdeal S := by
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
  exact fun h => (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.coe_mem_nonUnits_of_mem_nonUnitIdeal L R' hV' hd' h).2 ⟨R'.one_mem, one_ne_zero, by simp⟩

theorem baseChangeLocalization_mem_spec_baseChangeSubalgebra (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) {S A' : Subalgebra kk L.formField} (h1 : (1 : L.baseChangeSubalgebra S) ∉ L.extendedMaximalIdeal S) (hSA : S ∈ Desingularization.LogRegularModels.spec A')
    (hle : L.baseChangeSubalgebra A' ≤ L.baseChangeLocalization S) : L.baseChangeLocalization S ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (L.baseChangeSubalgebra A') := by
  have hloc : IsLocalRing (L.baseChangeLocalization S) := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isLocalRing_localizationAt (L.extendedMaximalIdeal_isMaximal_of_one_notMem S h1).isPrime
  let P : Ideal (L.baseChangeSubalgebra A') :=
    { carrier := {z | (z : K) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (L.baseChangeLocalization S)}
      add_mem' := fun {a b} ha hb => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.add_mem_nonunitsIn_of_isLocalRing (L.baseChangeLocalization S) ha hb
      zero_mem' := ⟨(L.baseChangeLocalization S).zero_mem, fun h => h.2.1 rfl⟩
      smul_mem' := fun c {z} hz => Desingularization.SemistableReduction.LevelSubrings.mul_mem_nonunitsIn (L.baseChangeLocalization S) (hle c.2) hz }
  have hmemP : ∀ z : L.baseChangeSubalgebra A', z ∉ P → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn (L.baseChangeLocalization S) (z : K) := by
    intro z hz
    by_contra h
    exact hz ⟨hle z.2, h⟩
  have hnotP : ∀ z : L.baseChangeSubalgebra A', Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn (L.baseChangeLocalization S) (z : K) → z ∉ P := fun z hz hzP => hzP.2 hz
  have hP : P.IsPrime := by
    refine ⟨fun htop => ?_, fun {z w} hzw => ?_⟩
    · have h1P : (1 : L.baseChangeSubalgebra A') ∈ P := htop ▸ Submodule.mem_top
      exact hnotP 1 ⟨(L.baseChangeLocalization S).one_mem, one_ne_zero, by simp⟩ h1P
    · by_contra hc
      push_neg at hc
      exact hnotP (z * w) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnitIn_mul_of_isUnitIn_subalgebra (hmemP z hc.1) (hmemP w hc.2)) hzw
  refine ⟨P, hP, le_antisymm ?_ ?_⟩
  · obtain ⟨p', hp', hSp⟩ := hSA
    have hupA : L.baseChangeSubalgebra S ≤ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt (L.baseChangeSubalgebra A') P := by
      refine Algebra.adjoin_le ?_
      rintro _ ⟨z, hz, rfl⟩
      rw [hSp] at hz
      obtain ⟨a, b, hb, hab⟩ := Desingularization.SemistableReduction.LevelSubrings.exists_mul_eq_of_mem_localizationAt hp' hz
      have hb0 : (b : L.formField) ≠ 0 := fun h0 => hb (by rw [show b = 0 from Subtype.ext h0]; exact p'.zero_mem)
      have hbS : (b : L.formField)⁻¹ ∈ S := by rw [hSp]; exact Desingularization.SemistableReduction.LevelSubrings.inv_mem_localizationAt_of_not_mem hb
      have hbU : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn (L.baseChangeLocalization S) (L.incl b) := ⟨Desingularization.SemistableReduction.LevelSubrings.mem_localizationAt_of_mem_subalgebra _ (L.embedding_mem_baseChangeSubalgebra S (hSp ▸ Desingularization.SemistableReduction.LevelSubrings.mem_localizationAt_of_mem _ b.2)),
        (map_ne_zero L.incl).2 hb0, by rw [← map_inv₀]; exact Desingularization.SemistableReduction.LevelSubrings.mem_localizationAt_of_mem_subalgebra _ (L.embedding_mem_baseChangeSubalgebra S hbS)⟩
      have hbP := hnotP ⟨L.incl b, L.embedding_mem_baseChangeSubalgebra A' b.2⟩ hbU
      have heq : L.incl z = L.incl a * (L.incl b)⁻¹ := by
        rw [← hab, map_mul, mul_assoc, mul_inv_cancel₀ ((map_ne_zero L.incl).2 hb0), mul_one]
      rw [heq]
      exact Subalgebra.mul_mem _ (Desingularization.SemistableReduction.LevelSubrings.mem_localizationAt_of_mem_subalgebra _ (L.embedding_mem_baseChangeSubalgebra A' a.2)) (Desingularization.SemistableReduction.LevelSubrings.inv_mem_localizationAt_of_not_mem_ideal hbP)
    refine Algebra.adjoin_le ?_
    rintro z (hz | ⟨c, hc, rfl⟩)
    · exact hupA hz
    · have hcL := hupA c.2
      obtain ⟨a', b', hb', hab'⟩ := Desingularization.SemistableReduction.LevelSubrings.exists_mul_eq_of_mem_localizationAt_of_isPrime hP hcL
      have hcU : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn (L.baseChangeLocalization S) (c : K) := ⟨Desingularization.SemistableReduction.LevelSubrings.mem_localizationAt_of_mem_subalgebra _ c.2,
        fun h0 => hc (by rw [show c = 0 from Subtype.ext h0]; exact (L.extendedMaximalIdeal S).zero_mem), Desingularization.SemistableReduction.LevelSubrings.inv_mem_localizationAt_of_not_mem_ideal hc⟩
      have hb'U := hmemP b' hb'
      have ha'U : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn (L.baseChangeLocalization S) (a' : K) := by
        rw [← hab']; exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnitIn_mul_of_isUnitIn_subalgebra hcU hb'U
      have ha'P := hnotP a' ha'U
      have heq : (c : K)⁻¹ = (b' : K) * (a' : K)⁻¹ := by
        rw [← hab', mul_inv, mul_left_comm, mul_inv_cancel₀ hb'U.2.1, mul_one]
      rw [heq]
      exact Subalgebra.mul_mem _ (Desingularization.SemistableReduction.LevelSubrings.mem_localizationAt_of_mem_subalgebra _ b'.2) (Desingularization.SemistableReduction.LevelSubrings.inv_mem_localizationAt_of_not_mem_ideal ha'P)
  · refine Algebra.adjoin_le ?_
    rintro z (hz | ⟨b, hb, rfl⟩)
    · exact hle hz
    · exact (hmemP b hb).2.2
end

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem exponent_eq_zero_of_isUnitIn_monomialTerm (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) {S : Subalgebra kk L.formField} (h1 : (1 : L.baseChangeSubalgebra S) ∉ L.extendedMaximalIdeal S) {ρ : ℕ}
    (x : Fin ρ → L.formFieldˣ) (i₁ : Fin ρ) (hxN : ∀ i, (x i : L.formField) ∈ Desingularization.LogRegularModels.nonUnits S) (hpi : L.formUniformizer = ∏ i, (x i : L.formField))
    (q : g.Eb × (Fin (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.complementCard i₁) → ℤ)) (hq1 : g.vE q.1 ≤ 1) (hqi : ∀ j, g.vE (q.1 * L.ϖ ^ q.2 j) ≤ 1)
    (hU : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn (L.baseChangeLocalization S) (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.complementCoordinates L x i₁) q)) : q.2 = 0 := by
  classical
  set X : Fin ρ → K := fun i => L.incl (x i) with hXdef
  have hXN : ∀ i, X i ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (L.baseChangeLocalization S) := fun i => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.embedding_mem_nonunitsIn_baseChangeLocalization L S h1 (hxN i)
  have hX0 : ∀ i, X i ≠ 0 := fun i => (map_ne_zero L.incl).2 (Units.ne_zero _)
  have hϖ : algebraMap g.Eb K L.ϖ = X i₁ * ∏ j, X (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.complementIndex i₁ j) := by
    rw [← L.embedding_formUniformizer_eq_uniformizer, hpi, map_prod, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.prod_eq_mul_prod_ne i₁]
  set n : ℕ := Finset.univ.sup (fun j => (-(q.2 j)).toNat) with hn
  have hle : ∀ j, -(q.2 j) ≤ n := fun j => by
    have := Finset.le_sup (f := fun j => (-(q.2 j)).toNat) (Finset.mem_univ j)
    omega
  have hc' : g.vE (q.1 * L.ϖ ^ (-(n : ℤ))) ≤ 1 := by
    by_cases hn0 : n = 0
    · rw [hn0]; simpa using hq1
    · have hne : (Finset.univ : Finset (Fin (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.complementCard i₁))).Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty] at h
        exact hn0 (by rw [hn, h, Finset.sup_empty]; rfl)
      obtain ⟨j0, -, hj0⟩ := Finset.exists_mem_eq_sup _ hne (fun j => (-(q.2 j)).toNat)
      have : q.2 j0 = -(n : ℤ) := by rw [← hn] at hj0; omega
      rw [← this]; exact hqi j0
  have hc'R : algebraMap g.Eb K (q.1 * L.ϖ ^ (-(n : ℤ))) ∈ L.baseChangeLocalization S :=
    (L.baseChangeLocalization S).algebraMap_mem (⟨_, hc'⟩ : g.vE.integer)
  let M : K := X i₁ ^ n * ∏ j, X (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.complementIndex i₁ j) ^ (q.2 j + n).toNat
  have hMR : (∏ j, X (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.complementIndex i₁ j) ^ (q.2 j + n).toNat) ∈ L.baseChangeLocalization S :=
    Subalgebra.prod_mem _ fun j _ => Subalgebra.pow_mem _ (hXN _).1 _
  have hT : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.complementCoordinates L x i₁) q = algebraMap g.Eb K (q.1 * L.ϖ ^ (-(n : ℤ))) * M := by
    have hprod : (∏ j, X (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.complementIndex i₁ j) ^ (q.2 j + n).toNat) =
        (∏ j, X (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.complementIndex i₁ j) ^ q.2 j) * (∏ j, X (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.complementIndex i₁ j)) ^ n := by
      rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [← zpow_natCast, Int.toNat_of_nonneg (by linarith [hle j]), zpow_add₀ (hX0 _), zpow_natCast]
    have hterm : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.complementCoordinates L x i₁) q = algebraMap g.Eb K q.1 * ∏ j, X (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.complementIndex i₁ j) ^ q.2 j := by
      simp only [Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm, Units.coe_prod, Units.val_zpow_eq_zpow_val, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.coe_simplexUnits_apply]
      rfl
    rw [hterm, map_mul, map_zpow₀, hϖ]
    show _ = _ * _ * (X i₁ ^ n * ∏ j, X (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.complementIndex i₁ j) ^ (q.2 j + n).toNat)
    rw [hprod, zpow_neg, zpow_natCast, mul_pow]
    have hP0 : (∏ j, X (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.complementIndex i₁ j)) ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => hX0 _
    have hXi : X i₁ ≠ 0 := hX0 i₁
    field_simp
  have hnot : ∀ M' : K, M' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (L.baseChangeLocalization S) →
      algebraMap g.Eb K (q.1 * L.ϖ ^ (-(n : ℤ))) * M' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (L.baseChangeLocalization S) :=
    fun M' hM' => Desingularization.SemistableReduction.LevelSubrings.mul_mem_nonunitsIn _ hc'R hM'
  have hn0 : n = 0 := by
    by_contra hn0
    have hMN : M ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (L.baseChangeLocalization S) := by
      show X i₁ ^ n * _ ∈ _
      rw [mul_comm]; exact Desingularization.SemistableReduction.LevelSubrings.mul_mem_nonunitsIn _ hMR (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.pow_mem_nonunitsIn (hXN i₁) (Nat.pos_of_ne_zero hn0))
    exact (hnot M hMN).2 (hT ▸ hU)
  funext j
  have hj : (q.2 j + n).toNat = 0 := by
    by_contra hj
    have hMN : M ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (L.baseChangeLocalization S) := by
      show X i₁ ^ n * _ ∈ _
      refine Desingularization.SemistableReduction.LevelSubrings.mul_mem_nonunitsIn _ (Subalgebra.pow_mem _ (hXN i₁).1 _) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.prod_mem_nonunitsIn _ (fun j => Subalgebra.pow_mem _ (hXN _).1 _) ⟨j, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.pow_mem_nonunitsIn (hXN _) (Nat.pos_of_ne_zero hj)⟩)
    exact (hnot M hMN).2 (hT ▸ hU)
  have := hle j
  rw [hn0] at hj this
  simp only [Pi.zero_apply]
  omega
end

theorem existsLogChartAtSemistablePoint_of_simplexChartIsLogChart {kk : Type u} [Field kk] [IsAlgClosed kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) (hUp : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.SimplexChartAlgebraIsLogChart g) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsLogChartAtSemistablePoint g := by
  intro A L B s hM S hS hpi hss
  obtain ⟨C, hQ, hu⟩ := hss
  have hr : C.r ≠ 0 := by
    intro h0
    apply hpi.2
    have hp : (∏ i, (C.e i : L.formField)) = 1 := by
      rw [Finset.prod_eq_one]; intro i; exact (Fin.cast h0 i).elim0
    rw [hp, inv_one, mul_one] at hu
    exact hu
  let i₁ : Fin C.r := ⟨0, Nat.pos_of_ne_zero hr⟩
  let a : Fin C.r → ℕ := fun _ => 1
  have hu' : Desingularization.LogRegularModels.IsUnitIn S (L.formUniformizer * (∏ i, (C.e i : L.formField) ^ a i)⁻¹) := by simpa [a] using hu
  obtain ⟨A', x, -, hLv⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelChartExistsAtVerticalPoint g A L B s hM S hS hpi C a i₁ hQ rfl hu'
  have hlc := hUp A L S A' C.r C.c C.d x C.Q C.y C.W a i₁ hLv rfl
  obtain ⟨hEq, hle⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.simplexChartAlgebraEqLiftOfExponentsEqOne g A.K A.variety L S A' C.r C.c C.d x C.Q C.y C.W a i₁ hLv (fun _ => rfl)
  have h1 := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.one_notMem_extendedMaximalIdeal hM hS hpi
  have hxN : ∀ i, (x i : L.formField) ∈ Desingularization.LogRegularModels.nonUnits S := fun i => by
    rw [hLv.maxl]; exact Submodule.subset_span (Or.inl ⟨i, rfl⟩)
  have hpiX : L.formUniformizer = ∏ i, (x i : L.formField) := by simpa [a] using hLv.pi
  refine ⟨Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.simplexChartAlgebra L A' x a i₁, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.complementCard i₁, C.c, C.d, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.complementCoordinates L x i₁, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.simplexMonoid L.toDiscretelyValuedSubfield a i₁, L.incl ∘ C.y, L.incl ∘ C.W, (A.F.ϖ, 0),
    hlc, ?_, ?_, L.ϖ, L.ne, L.lt, fun q => ?_⟩
  · rw [hEq]; exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.baseChangeLocalization_mem_spec_baseChangeSubalgebra L h1 hLv.pt (hEq ▸ hle)
  · intro q hq hq0 hqU
    obtain ⟨hq1, hqi⟩ := (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_simplexMonoid_iff L.toDiscretelyValuedSubfield a i₁ q).1 hq
    simp only [a, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.rootUniformizer_one] at hqi
    exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exponent_eq_zero_of_isUnitIn_monomialTerm L h1 x i₁ hxN hpiX q hq1 hqi hqU
  · rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_simplexMonoid_iff]
    simp only [a, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.rootUniformizer_one]

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
