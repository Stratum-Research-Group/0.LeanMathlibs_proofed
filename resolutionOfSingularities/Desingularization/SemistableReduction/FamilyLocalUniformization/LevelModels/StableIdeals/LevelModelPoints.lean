import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.LevelModel
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.NormalizedBlowupSpreading
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.ExtendedMaximalIdeal
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.BaseChangeLocalization
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.FractionWithNumerator
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.BareResidueField
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.NonunitsInLocalization
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.DominatedPointUniqueness
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.PrincipalDescent
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.NormalizedBlowupOverModel
open scoped NNReal
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
universe u

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem add_mem_nonunitsIn_of_isLocalRing (R : Subalgebra g.vE.integer K) [IsLocalRing R] {a b : K}
    (ha : a ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R) (hb : b ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R) : a + b ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R := by
  have hna : ¬ IsUnit (⟨a, ha.1⟩ : R) := fun h =>
    ha.2 ⟨ha.1, ((Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnit_iff_ne_zero_and_inv_mem R _).1 h).1, ((Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnit_iff_ne_zero_and_inv_mem R _).1 h).2⟩
  have hnb : ¬ IsUnit (⟨b, hb.1⟩ : R) := fun h =>
    hb.2 ⟨hb.1, ((Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnit_iff_ne_zero_and_inv_mem R _).1 h).1, ((Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnit_iff_ne_zero_and_inv_mem R _).1 h).2⟩
  have hab : ¬ IsUnit ((⟨a, ha.1⟩ : R) + ⟨b, hb.1⟩) := IsLocalRing.nonunits_add hna hnb
  exact ⟨R.add_mem ha.1 hb.1, fun hu => hab ((Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnit_iff_ne_zero_and_inv_mem R _).2 ⟨hu.2.1, hu.2.2⟩)⟩

theorem algebraMap_mem_nonUnits_of_valuation_lt_one (R : Subalgebra g.vE.integer K) {x : g.Eb} (hx0 : x ≠ 0)
    (hx : algebraMap g.Eb K x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R) {c : g.Eb} (hc : g.vE c < 1) :
    algebraMap g.Eb K c ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R := by
  have hcR : algebraMap g.Eb K c ∈ R := R.algebraMap_mem (⟨c, hc.le⟩ : g.vE.integer)
  have hx0' : 0 < g.vE x := by rw [pos_iff_ne_zero, ne_eq, Valuation.zero_iff]; exact hx0
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hx0' hc
  have hq : g.vE (c ^ N / x) ≤ 1 := by
    rw [map_div₀, map_pow]; exact (div_le_one₀ hx0').2 hN.le
  have hqR : algebraMap g.Eb K (c ^ N / x) ∈ R := R.algebraMap_mem (⟨c ^ N / x, hq⟩ : g.vE.integer)
  have hmul := Desingularization.SemistableReduction.LevelSubrings.mul_mem_nonunitsIn R hqR hx
  have heq : algebraMap g.Eb K (c ^ N / x) * algebraMap g.Eb K x = algebraMap g.Eb K c ^ N := by
    rw [← map_mul, div_mul_cancel₀ _ hx0, map_pow]
  rw [heq] at hmul
  refine ⟨hcR, fun ⟨_, h0, hi⟩ => hmul.2 ⟨R.pow_mem hcR N, pow_ne_zero _ h0, ?_⟩⟩
  rw [← inv_pow]; exact R.pow_mem hi N

theorem embedding_mem_nonUnits_of_mem_nonUnits (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) {S : Subalgebra kk L.formField}
    (hd : Desingularization.LogRegularModels.Dominates (L.comapSubalgebra R) S) {f : L.formField} (hf : f ∈ Desingularization.LogRegularModels.nonUnits S) :
    L.incl f ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R := by
  have h := hd.2 hf
  refine ⟨h.1, fun ⟨_, h0, hi⟩ => h.2 ⟨h.1, fun hf0 => h0 (by rw [hf0, map_zero]), ?_⟩⟩
  show L.incl f⁻¹ ∈ R
  rw [map_inv₀]; exact hi

theorem isUnitIn_iff_isUnitIn_embedding (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) {S : Subalgebra kk L.formField}
    (hd : Desingularization.LogRegularModels.Dominates (L.comapSubalgebra R) S) {f : L.formField} (hfS : f ∈ S) :
    Desingularization.LogRegularModels.IsUnitIn S f ↔ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R (L.incl f) := by
  constructor
  · rintro ⟨-, h0, hi⟩
    refine ⟨hd.1 hfS, (map_ne_zero L.incl).2 h0, ?_⟩
    rw [← map_inv₀]; exact hd.1 hi
  · intro hu
    by_contra hn
    exact (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.embedding_mem_nonUnits_of_mem_nonUnits L R hd ⟨hfS, hn⟩).2 hu

theorem le_of_dominates_comapSubalgebra (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) {S : Subalgebra kk L.formField}
    (hd : Desingularization.LogRegularModels.Dominates (L.comapSubalgebra R) S) : L.baseChangeSubalgebra S ≤ R := by
  refine Algebra.adjoin_le ?_
  rintro _ ⟨s, hs, rfl⟩
  exact hd.1 hs

theorem coe_mem_nonUnits_of_mem_nonUnitIdeal (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) [IsLocalRing R] (hV : Desingularization.SemistableReduction.LevelSubrings.IsVertical g R)
    {S : Subalgebra kk L.formField} (hd : Desingularization.LogRegularModels.Dominates (L.comapSubalgebra R) S) {b : L.baseChangeSubalgebra S} (hb : b ∈ L.extendedMaximalIdeal S) :
    (b : K) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R := by
  have hle := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.le_of_dominates_comapSubalgebra L R hd
  induction hb using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨f, hf, hfx⟩ | ⟨c, hc, hcx⟩
    · rw [← hfx]; exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.embedding_mem_nonUnits_of_mem_nonUnits L R hd hf
    · rw [hcx]; exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraMap_mem_nonUnits_of_valuation_lt_one R g.π_ne hV hc
  | zero => exact ⟨R.zero_mem, fun h => h.2.1 rfl⟩
  | add x y _ _ hx hy => exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.add_mem_nonunitsIn_of_isLocalRing R hx hy
  | smul a x _ hx =>
    show (a : K) * (x : K) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R
    exact Desingularization.SemistableReduction.LevelSubrings.mul_mem_nonunitsIn R (hle a.2) hx

theorem isUnitIn_of_not_mem_nonUnitIdeal (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) [IsLocalRing R] (hV : Desingularization.SemistableReduction.LevelSubrings.IsVertical g R)
    {S : Subalgebra kk L.formField} (hd : Desingularization.LogRegularModels.Dominates (L.comapSubalgebra R) S) (b : L.baseChangeSubalgebra S) (hb : b ∉ L.extendedMaximalIdeal S) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R b := by
  obtain ⟨s, hs, hds⟩ := L.exists_sub_mem_extendedMaximalIdeal S b
  have hbR : (b : K) ∈ R := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.le_of_dominates_comapSubalgebra L R hd b.2
  by_contra hn
  have hbN : (b : K) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R := ⟨hbR, hn⟩
  have h1 := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.coe_mem_nonUnits_of_mem_nonUnitIdeal L R hV hd hds
  have hsN : L.incl s ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R := by
    have heq : L.incl s = (b : K) + (-1) * (((b - ⟨L.incl s, L.embedding_mem_baseChangeSubalgebra S hs⟩ : L.baseChangeSubalgebra S)) : K) := by
      push_cast; ring
    rw [heq]; exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.add_mem_nonunitsIn_of_isLocalRing R hbN (Desingularization.SemistableReduction.LevelSubrings.mul_mem_nonunitsIn R (R.neg_mem R.one_mem) h1)
  have hsS : s ∈ Desingularization.LogRegularModels.nonUnits S := ⟨hs, fun hu => hsN.2 ((Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnitIn_iff_isUnitIn_embedding L R hd hs).1 hu)⟩
  apply hb
  have heq : b = (b - ⟨L.incl s, L.embedding_mem_baseChangeSubalgebra S hs⟩) + ⟨L.incl s, L.embedding_mem_baseChangeSubalgebra S hs⟩ := by
    rw [sub_add_cancel]
  rw [heq]; exact Ideal.add_mem _ hds (L.embedding_mem_extendedMaximalIdeal_of_mem_nonUnits S hsS)

theorem dominates_of_dominates_comapSubalgebra (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) [IsLocalRing R] (hV : Desingularization.SemistableReduction.LevelSubrings.IsVertical g R)
    {S : Subalgebra kk L.formField} (hd : Desingularization.LogRegularModels.Dominates (L.comapSubalgebra R) S) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates R (L.baseChangeLocalization S) := by
  have h1 : (1 : L.baseChangeSubalgebra S) ∉ L.extendedMaximalIdeal S := fun h =>
    (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.coe_mem_nonUnits_of_mem_nonUnitIdeal L R hV hd h).2 ⟨R.one_mem, one_ne_zero, by simp⟩
  have hmax := L.extendedMaximalIdeal_isMaximal_of_one_notMem S h1
  have hle : L.baseChangeLocalization S ≤ R := by
    refine Algebra.adjoin_le ?_
    rintro x (hx | ⟨b, hb, rfl⟩)
    · exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.le_of_dominates_comapSubalgebra L R hd hx
    · exact (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnitIn_of_not_mem_nonUnitIdeal L R hV hd b hb).2.2
  refine ⟨hle, fun y hy => ⟨hle hy.1, fun hu => hy.2 ?_⟩⟩
  obtain ⟨a, b, hb, hyb⟩ := Desingularization.SemistableReduction.LevelSubrings.exists_mul_eq_of_mem_localizationAt_of_isPrime hmax.isPrime hy.1
  have hbU := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnitIn_of_not_mem_nonUnitIdeal L R hV hd b hb
  have haU : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R (a : K) := by
    refine ⟨Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.le_of_dominates_comapSubalgebra L R hd a.2, ?_, ?_⟩
    · rw [← hyb]; exact mul_ne_zero hu.2.1 hbU.2.1
    · rw [← hyb, mul_inv]; exact R.mul_mem hu.2.2 hbU.2.2
  have ha : a ∉ L.extendedMaximalIdeal S := fun h => (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.coe_mem_nonUnits_of_mem_nonUnitIdeal L R hV hd h).2 haU
  refine ⟨hy.1, hu.2.1, ?_⟩
  have heq : y⁻¹ = (b : K) * (a : K)⁻¹ := by
    rw [← hyb, mul_inv, mul_left_comm, mul_inv_cancel₀ hbU.2.1, mul_one]
  rw [heq]
  exact (L.baseChangeLocalization S).mul_mem (Desingularization.SemistableReduction.LevelSubrings.mem_localizationAt_of_mem_subalgebra _ b.2) (Desingularization.SemistableReduction.LevelSubrings.inv_mem_localizationAt_of_not_mem_ideal ha)

theorem isLocalRing_of_mem_normalizedBlowup {X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} {J : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K} {R : Subalgebra g.vE.integer K}
    (hR : R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup X J) : IsLocalRing R := by
  obtain ⟨R0, -, j, -, -, A', -, ⟨p, hp, rfl⟩, -⟩ := hR
  exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isLocalRing_localizationAt hp

theorem exists_mem_model_dominated_of_mem_normalizedBlowup {F : Type u} [Field F] [Algebra kk F] {W : Desingularization.LogRegularModels.Model kk F} {J : Desingularization.LogRegularModels.IdealSheaf kk F}
    {S : Subalgebra kk F} (hS : S ∈ Desingularization.LogRegularModels.normalizedBlowup W J) : ∃ S0 ∈ W, Desingularization.LogRegularModels.Dominates S S0 := by
  obtain ⟨S0, hS0, -, -, -, -, -, -, hd⟩ := hS
  exact ⟨S0, hS0, hd⟩

theorem isVertical_of_hasCenter {j : ℕ} (F : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.EquivariantVarietyWithBoundary g.vE K j) (hF : ∀ R ∈ F.X, F.π R = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R {algebraMap g.Eb K F.ϖ})
    {z : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.SeminormPoint g.vE K} (hz : z ∈ F.normalizedTube) {R : Subalgebra g.vE.integer K} (hc : z.HasCenter R) : Desingularization.SemistableReduction.LevelSubrings.IsVertical g R := by
  have hπR : algebraMap g.Eb K g.π ∈ R := R.algebraMap_mem (⟨g.π, g.π_lt.le⟩ : g.vE.integer)
  rcases z.triv with ht | ht
  · have hlt : z.v (algebraMap g.Eb K g.π) < 1 := by
      rw [ht]; exact_mod_cast g.π_lt
    exact ⟨hπR, (hc.2 _ hπR).2.1 hlt⟩
  · exfalso
    obtain ⟨⟨-, -, R0, hR0, hc0⟩, hn⟩ := hz
    have hϖ0 : F.ϖ ≠ 0 := by
      intro h0
      have := F.nrm
      rw [h0, map_zero] at this
      exact (Real.exp_pos (-1)).ne' (by simpa using this.symm)
    have hv1 : z.v (algebraMap g.Eb K F.ϖ) = 1 := ht _ hϖ0
    have hG : IsGreatest {t | ∃ R ∈ F.X, z.HasCenter R ∧ ∃ f ∈ F.π R, t = z.v f} 1 := by
      refine ⟨⟨R0, hR0, hc0, algebraMap g.Eb K F.ϖ, ?_, hv1.symm⟩, ?_⟩
      · rw [hF R0 hR0]; exact Submodule.subset_span rfl
      · rintro t ⟨R', hR', hc', f, hf, rfl⟩
        rw [hF R' hR'] at hf
        obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hf
        have hϖR : algebraMap g.Eb K F.ϖ ∈ R' := by
          have hle : g.vE F.ϖ ≤ 1 := by
            have := F.nrm
            have h2 : ((g.vE F.ϖ : ℝ≥0) : ℝ) ≤ 1 := by
              rw [this]; exact (Real.exp_le_one_iff).2 (by norm_num)
            exact_mod_cast h2
          exact R'.algebraMap_mem (⟨F.ϖ, hle⟩ : g.vE.integer)
        show z.v ((a : K) * algebraMap g.Eb K F.ϖ) ≤ 1
        rw [z.mul _ (hc'.1 a.2) _ (hc'.1 hϖR), hv1, mul_one]
        exact (hc'.2 _ a.2).1
    have h1 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.idealNorm F.X F.π z = 1 := hG.csSup_eq
    rw [h1] at hn
    have := Real.exp_lt_exp.2 (show (-1 : ℝ) < 0 by norm_num)
    rw [Real.exp_zero] at this
    linarith
end

theorem levelModelPointsCorrespond_of_normalizedBlowupLiesOver {kk : Type u} [Field kk] [IsAlgClosed kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) (hNO : Desingularization.SemistableReduction.LevelSubrings.NormalizedBlowupLiesOverLevelModel.{u}) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelModelPointsCorrespond g := by
  intro A L B s hM
  obtain ⟨sp, 𝔰, -, hIdl, -, hDn, hX⟩ := hM.sp
  have hNO' := hNO kk g A.K L A.variety sp s 𝔰 A.F.var hM.st.1.1 hIdl hDn
  have key : ∀ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup A.variety s, Desingularization.SemistableReduction.LevelSubrings.IsVertical g R → ∃ S ∈ B.F.X, L.formUniformizer ∈ Desingularization.LogRegularModels.nonUnits S ∧
      Desingularization.LogRegularModels.Dominates (L.comapSubalgebra R) S ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates R (L.baseChangeLocalization S) := by
    intro R hR hV
    have := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isLocalRing_of_mem_normalizedBlowup hR
    obtain ⟨S, hS, hd⟩ := hNO'.1 R hR
    obtain ⟨S0, hS0, hd0⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_mem_model_dominated_of_mem_normalizedBlowup hS
    have hpiS : L.formUniformizer ∈ S := hd0.1 (sp.pin S0 hS0)
    refine ⟨S, hX ▸ hS, ⟨hpiS, fun hu => (L.formUniformizer_mem_nonUnits_of_isVertical R hV).2 ⟨hd.1 hpiS, hu.2.1, hd.1 hu.2.2⟩⟩, hd,
      Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.dominates_of_dominates_comapSubalgebra L R hV hd⟩
  have base : ∀ S ∈ B.F.X, L.formUniformizer ∈ Desingularization.LogRegularModels.nonUnits S → ∃ R0 ∈ A.variety, Desingularization.SemistableReduction.LevelSubrings.IsVertical g R0 ∧ Desingularization.LogRegularModels.Dominates S (L.comapSubalgebra R0) := by
    intro S hS hpi
    rw [hX] at hS
    obtain ⟨S0, hS0, hd0⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_mem_model_dominated_of_mem_normalizedBlowup hS
    have hpi0 : L.formUniformizer ∈ Desingularization.LogRegularModels.nonUnits S0 := ⟨sp.pin S0 hS0, fun hu => hpi.2 ⟨hpi.1, hu.2.1, hd0.1 hu.2.2⟩⟩
    obtain ⟨R0, hR0, hV0, rfl⟩ := sp.vert S0 hS0 hpi0
    exact ⟨R0, hR0, hV0, hd0⟩
  refine ⟨fun R hR hV => ?_, fun S hS hpi => ?_, base, fun z hz R hR hc => ?_⟩
  · obtain ⟨S, hS, hpi, -, hd⟩ := key R hR hV
    exact ⟨S, hS, hpi, hd⟩
  · obtain ⟨R0, -, -, hd0⟩ := base S hS hpi
    have hO : L.subfieldIntegers ⊆ (S : Set L.formField) := fun y ⟨x, _, hx1, hy⟩ =>
      hd0.1 (show L.incl y ∈ R0 by rw [hy]; exact R0.algebraMap_mem (⟨x, hx1⟩ : g.vE.integer))
    rw [hX] at hS
    obtain ⟨R, hR, hd⟩ := hNO'.2 S hS hO
    have := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isLocalRing_of_mem_normalizedBlowup hR
    have hpR : algebraMap g.Eb A.K L.ϖ ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R := by rw [← L.embedding_formUniformizer_eq_uniformizer]; exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.embedding_mem_nonUnits_of_mem_nonUnits L R hd hpi
    exact ⟨R, hR, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.dominates_of_dominates_comapSubalgebra L R (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraMap_mem_nonUnits_of_valuation_lt_one R L.ne hpR g.π_lt) hd⟩
  · have hV : Desingularization.SemistableReduction.LevelSubrings.IsVertical g R := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isVertical_of_hasCenter A.F A.F.const hz hc
    obtain ⟨S, hS, -, hd, hdu⟩ := key R hR hV
    refine ⟨S, hS, ⟨fun f hf => hc.1 (hd.1 hf), fun f hf => ?_⟩, hdu⟩
    have h := hc.2 (L.incl f) (hd.1 hf)
    refine ⟨h.1, ?_⟩
    rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnitIn_iff_isUnitIn_embedding L R hd hf]
    exact h.2

theorem levelModelPointsCorrespond {kk : Type u} [Field kk] [IsAlgClosed kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelModelPointsCorrespond g :=
  Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelModelPointsCorrespond_of_normalizedBlowupLiesOver g Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.normalizedBlowupLiesOverLevelModel

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
