import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.LevelModelPoints
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.LogChartDefs
import Desingularization.SemistableReduction.LevelModels.StableIdeals.StrataInductionConditions
open scoped NNReal
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
universe u

def GoodOfMultOne {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g A.K) (B : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelChainFrame L) (s : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE A.K), Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelModel A L B s →
    ∀ S ∈ B.F.X, L.formUniformizer ∈ Desingularization.LogRegularModels.nonUnits S → _root_.Desingularization.SemistableReduction.LevelSubrings.HasMultiplicityOneCoord L.formUniformizer S →
    ∀ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup A.variety s, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates R (L.baseChangeLocalization S) → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates A.boundaryIdeal R

def SncOfSemistable {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g A.K) (B : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelChainFrame L) (s : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE A.K), Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelModel A L B s →
    ∀ S ∈ B.F.X, L.formUniformizer ∈ Desingularization.LogRegularModels.nonUnits S → Desingularization.SemistableReduction.LevelSubrings.IsSemistableAt L.formUniformizer S → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSemistableAt A.boundaryIdeal (L.baseChangeLocalization S)

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem exists_valuationSubalgebra_dominates (O : Subalgebra g.vE.integer K) [IsLocalRing O] :
    ∃ V : Subalgebra g.vE.integer K, (∀ z : K, z ∈ V ∨ z⁻¹ ∈ V) ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates V O := by
  let L : LocalSubring K := @LocalSubring.mk K _ O.toSubring (inferInstanceAs (IsLocalRing O))
  obtain ⟨B, hB⟩ := L.exists_le_valuationSubring
  obtain ⟨hle, hloc⟩ := LocalSubring.le_def.mp hB
  have hle' : ∀ z : K, z ∈ O → z ∈ B := fun z hz => hle hz
  let V : Subalgebra g.vE.integer K := { B.toSubring with algebraMap_mem' := fun c => hle' _ (O.algebraMap_mem c) }
  refine ⟨V, fun z => B.mem_or_inv_mem z, fun z hz => hle' z hz, ?_⟩
  rintro f ⟨hfO, hfn⟩
  refine ⟨hle' f hfO, ?_⟩
  rintro ⟨-, hf0, hfi⟩
  apply hfn
  refine ⟨hfO, hf0, ?_⟩
  have hu : IsUnit (Subring.inclusion hle ⟨f, hfO⟩) := by
    exact IsUnit.of_mul_eq_one (⟨f⁻¹, hfi⟩ : B.toSubring) (Subtype.ext (mul_inv_cancel₀ hf0))
  obtain ⟨w, hw⟩ := hloc.map_nonunit _ hu
  have h1 : f * ((↑w⁻¹ : L.toSubring) : K) = 1 := by
    have := congrArg Subtype.val w.mul_inv
    rw [hw] at this
    simpa using this
  rw [inv_eq_of_mul_eq_one_right h1]
  exact (↑w⁻¹ : L.toSubring).2

theorem isIntegral_of_le {A B : Subalgebra g.vE.integer K} (h : A ≤ B) {x : K} (hx : IsIntegral A x) :
    IsIntegral B x := by
  obtain ⟨p, hm, hp⟩ := hx
  refine ⟨p.map (Subalgebra.inclusion h).toRingHom, hm.map _, ?_⟩
  rw [Polynomial.eval₂_map]
  exact hp

theorem dominates_trans {R₁ R₂ R₃ : Subalgebra g.vE.integer K} (h₁ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates R₁ R₂)
    (h₂ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates R₂ R₃) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates R₁ R₃ :=
  ⟨le_trans h₂.1 h₁.1, fun _ hf => h₁.2 (h₂.2 hf)⟩

theorem embedding_mem_nonunitsIn_baseChangeLocalization (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (S : Subalgebra kk L.formField) (h1 : (1 : L.baseChangeSubalgebra S) ∉ L.extendedMaximalIdeal S) {f : L.formField}
    (hf : f ∈ Desingularization.LogRegularModels.nonUnits S) : L.incl f ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (L.baseChangeLocalization S) :=
  Desingularization.SemistableReduction.LevelSubrings.mem_nonunitsIn_localizationAt_of_mul_eq (L.extendedMaximalIdeal_isMaximal_of_one_notMem S h1).isPrime (Desingularization.SemistableReduction.LevelSubrings.mem_localizationAt_of_mem_subalgebra _ (L.embedding_mem_baseChangeSubalgebra S hf.1)) h1
    (L.embedding_mem_extendedMaximalIdeal_of_mem_nonUnits S hf) (by simp)

theorem isUnitIn_of_dominates_of_mem {R T : Subalgebra g.vE.integer K} (hd : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates R T) {x : K} (hx : x ∈ T)
    (hu : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R x) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn T x := by
  by_contra hn
  exact (hd.2 ⟨hx, hn⟩).2 hu
end

def ExistsLogChartOfMultOne {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g A.K) (B : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelChainFrame L) (s : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE A.K), Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelModel A L B s →
    ∀ S ∈ B.F.X, L.formUniformizer ∈ Desingularization.LogRegularModels.nonUnits S → _root_.Desingularization.SemistableReduction.LevelSubrings.HasMultiplicityOneCoord L.formUniformizer S →
    ∃ (A'' : Subalgebra g.vE.integer A.K) (r c d : ℕ) (e : Fin r → A.Kˣ) (Q : Set (g.Eb × (Fin r → ℤ)))
      (y : Fin c → A.K) (W : Fin d → A.K) (a₀ : g.Eb × (Fin r → ℤ)),
      Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.IsLogChart A.boundaryIdeal A'' e Q y W a₀ ∧
      (∀ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup A.variety s, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates R (L.baseChangeLocalization S) → R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A'') ∧
      (Desingularization.SemistableReduction.LevelSubrings.IsSemistableAt L.formUniformizer S → A'' ≤ L.baseChangeLocalization S)

theorem hasMultiplicityOneCoord_of_isSemistableAt {kk Ks : Type u} [Field kk] [Field Ks] [Algebra kk Ks] {ϖ : Ks} {S : Subalgebra kk Ks}
    (hpi : ϖ ∈ Desingularization.LogRegularModels.nonUnits S) (h : Desingularization.SemistableReduction.LevelSubrings.IsSemistableAt ϖ S) : _root_.Desingularization.SemistableReduction.LevelSubrings.HasMultiplicityOneCoord ϖ S := by
  obtain ⟨C, hQ, hu⟩ := h
  have hr : C.r ≠ 0 := by
    intro h0
    apply hpi.2
    have hp : (∏ i, (C.e i : Ks)) = 1 := by
      rw [Finset.prod_eq_one]; intro i; exact (Fin.cast h0 i).elim0
    rw [hp, inv_one, mul_one] at hu
    exact hu
  exact ⟨C, fun _ => 1, ⟨0, Nat.pos_of_ne_zero hr⟩, hQ, rfl, by simpa using hu⟩

theorem verticalSncPointsGoodOrSemistable_of_blowupLiesOver {kk : Type u} [Field kk] [IsAlgClosed kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) (hNO : Desingularization.SemistableReduction.LevelSubrings.NormalizedBlowupLiesOverLevelModel.{u}) (hCh : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsLogChartOfMultOne g)
    (hCG : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.PointsOfLogChartGood (vk := g.vE)) (hC : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.SncOfSemistable g) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.VerticalSncPointsGoodOrSemistable g := by
  intro A L B s hM S hS hpi
  have good : _root_.Desingularization.SemistableReduction.LevelSubrings.HasMultiplicityOneCoord L.formUniformizer S → ∀ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup A.variety s, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates R (L.baseChangeLocalization S) →
      Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates A.boundaryIdeal R := by
    intro hm R hR hd
    obtain ⟨A'', r, c, d, e, Q, y, W, a₀, hlc, hpts, -⟩ := hCh A L B s hM S hS hpi hm
    obtain ⟨C, -⟩ := hCG A.K A.boundaryIdeal A'' r c d e Q y W a₀ hlc R (hpts R hR hd)
    exact ⟨C⟩
  refine ⟨good, fun hss => ?_⟩
  obtain ⟨A'', r, c, d, e, Q, y, W, a₀, -, hpts, hle⟩ := hCh A L B s hM S hS hpi (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.hasMultiplicityOneCoord_of_isSemistableAt hpi hss)
  have hle := hle hss
  obtain ⟨sp, 𝔰, -, hIdl, -, hDn, hX⟩ := hM.sp
  have hNO' := hNO kk g A.K L A.variety sp s 𝔰 A.F.var hM.st.1.1 hIdl hDn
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
  have uniq : ∀ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup A.variety s, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates R (L.baseChangeLocalization S) → R = L.baseChangeLocalization S := by
    intro R hR hdR
    obtain ⟨P, -, rfl⟩ := hpts R hR hdR
    refine le_antisymm (Algebra.adjoin_le ?_) hdR.1
    rintro z (hz | ⟨b, hb, rfl⟩)
    · exact hle hz
    · have hbU : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A'' P) (b : A.K) := by
        refine ⟨Desingularization.SemistableReduction.LevelSubrings.mem_localizationAt_of_mem_subalgebra _ b.2, fun h0 => hb ?_, Desingularization.SemistableReduction.LevelSubrings.inv_mem_localizationAt_of_not_mem_ideal hb⟩
        rw [show b = 0 from Subtype.ext h0]; exact P.zero_mem
      exact (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnitIn_of_dominates_of_mem hdR (hle b.2) hbU).2.2
  have hmem : L.baseChangeLocalization S ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup A.variety s := by
    rw [← uniq R' hR' (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.dominates_of_dominates_comapSubalgebra L R' hV' hd')]
    exact hR'
  exact ⟨hmem, hC A L B s hM S hS hpi hss, uniq⟩

theorem verticalSncPointsGoodOrSemistable_of_existsLogChart {kk : Type u} [Field kk] [IsAlgClosed kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) (hCh : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsLogChartOfMultOne g)
    (hCG : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.PointsOfLogChartGood (vk := g.vE)) (hC : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.SncOfSemistable g) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.VerticalSncPointsGoodOrSemistable g :=
  Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.verticalSncPointsGoodOrSemistable_of_blowupLiesOver g Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.normalizedBlowupLiesOverLevelModel hCh hCG hC

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
