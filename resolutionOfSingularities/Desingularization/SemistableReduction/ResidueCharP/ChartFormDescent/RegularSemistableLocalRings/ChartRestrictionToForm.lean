import Desingularization.SemistableReduction.ResidueCharP.ChartFormDescent.ChartCover
import Desingularization.SemistableReduction.ResidueCharP.ChartFormDescent.RegularSemistableLocalRings.MaximalIdealGenerators
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.ExtendedMaximalIdeal
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.TranscendenceDegreeFormField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.RegularityOfSemistablePoints
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.Basic
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.FiniteUnitCovers

open scoped NNReal
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra IsLocalRing
universe u
namespace Desingularization.SemistableReduction.LevelIdeals
noncomputable section

variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem exists_sum_expansion_of_mem_baseChangeSubalgebra (hS : IntegersSplitOverLevelIntegers.{u}) (L : FunctionFieldForm g K) (A' : Subalgebra L.valuation.integer L.FormField) {N : ℕ} (a : Fin N → K)
    (ha : ∀ i, a i ∈ L.baseChangeSubalgebra A') :
    ∃ (m : ℕ) (e : Fin (m + 1) → g.Eb) (α : Fin N → Fin (m + 1) → L.FormField), LinearIndepOverLevelField L.toDiscreteSubfieldOver e ∧ (∀ j, g.vE (e j) ≤ 1) ∧
      (∀ i j, α i j ∈ A') ∧ ∀ i, a i = ∑ j, algebraMap g.Eb K (e j) * L.incl (α i j) := by
  choose n c s hc hs hx using fun i => exists_sum_of_mem_baseChangeSubalgebra_of_residueField_eq L A' (ha i)
  obtain ⟨m, e, β, -, he, hind, hβ, hC⟩ := hS kk g L.toDiscreteSubfieldOver _
    (fun t => c ((finSigmaFinEquiv (n := n)).symm t).1 ((finSigmaFinEquiv (n := n)).symm t).2) (fun t => hc _ _)
  have key : ∀ p : (i : Fin N) × Fin (n i), c p.1 p.2 = ∑ j, β (finSigmaFinEquiv p) j * e j := fun p => by
    have := hC (finSigmaFinEquiv p)
    rw [Equiv.symm_apply_apply] at this
    exact this
  refine ⟨m, e, fun i j => ∑ l, algebraMap L.E L.FormField ⟨β (finSigmaFinEquiv ⟨i, l⟩) j, (hβ _ _).1⟩ * s i l, hind, he, ?_, ?_⟩
  · intro i j
    exact Subalgebra.sum_mem _ fun l _ => A'.mul_mem (algebraMap_subfield_mem_of_valuation_le_one L A' _ (hβ _ _).2) (hs i l)
  · intro i
    have h1 : ∀ l, algebraMap g.Eb K (c i l) * L.incl (s i l) =
        ∑ j, algebraMap g.Eb K (e j) * (algebraMap g.Eb K (β (finSigmaFinEquiv ⟨i, l⟩) j) * L.incl (s i l)) := fun l => by
      rw [key ⟨i, l⟩, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul]; ring
    rw [hx i, Finset.sum_congr rfl fun l _ => h1 l, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, L.compat]

theorem isLocalSubalgebra_restrictSubalgebra (L : FunctionFieldForm g K) {R : Subalgebra g.vE.integer K} (hR : IsLocalSubalgebra R) : IsLocalSubalgebra (L.restrictSubalgebra R) := by
  intro x hx
  rcases hR (L.incl x) hx with h | h
  · exact Or.inl ((isUnitIn_restrictSubalgebra_iff_isUnitIn_inclusion_formField L R).2 h)
  · exact Or.inr ((isUnitIn_restrictSubalgebra_iff_isUnitIn_inclusion_formField L R).2 (by rw [map_sub, map_one]; exact h))

theorem algebraMap_mem_restrictSubalgebra (L : FunctionFieldForm g K) {R : Subalgebra g.vE.integer K} (hk : ∀ c : g.Eb, algebraMap g.Eb K c ∈ R) (c : L.E) :
    algebraMap L.E L.FormField c ∈ L.restrictSubalgebra R := by
  show L.incl _ ∈ R
  rw [L.compat]; exact hk _

theorem isLocalHom_restrictSubalgebraHom (L : FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) : IsLocalHom (L.restrictSubalgebraHom R) :=
  ⟨fun x hx => (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.isUnitIn_coe_iff x).1 ((isUnitIn_restrictSubalgebra_iff_isUnitIn_inclusion_formField L R).2 ((Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.isUnitIn_coe_iff (L.restrictSubalgebraHom R x)).2 hx))⟩

theorem essFiniteType_of_mem_spec {k : Type u} [Field k] {vk : Valuation k ℝ≥0} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {K : Type u} [Field K] [Algebra k K]
    {A R : Subalgebra vk.integer K} (hA : A.FG) (hR : R ∈ spec A) : Algebra.EssFiniteType vk.integer R := by
  obtain ⟨p, hp, rfl⟩ := hR
  have hT : Algebra.FiniteType vk.integer A := (Subalgebra.fg_iff_finiteType A).1 hA
  have hle : A ≤ localizationAt A p := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.le_of_mem_spec ⟨p, hp, rfl⟩
  let _ : Algebra A (localizationAt A p) := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  have hL : IsLocalization p.primeCompl (localizationAt A p) := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.isLocalizationAtPrime_localizationAt hp hle
  have : IsScalarTower vk.integer A (localizationAt A p) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.EssFiniteType A (localizationAt A p) := Algebra.EssFiniteType.of_isLocalization _ p.primeCompl
  exact Algebra.EssFiniteType.comp vk.integer A _

theorem mem_span_restrictSubalgebra_of_inclusion_mem_span (hS : IntegersSplitOverLevelIntegers.{u}) (hD : LinearIndepOverFieldFormOfLevelField.{u}) (L : FunctionFieldForm g K) (A R : Subalgebra g.vE.integer K) (hlev : IsChartDefinedOverForm L A)
    (hR : R ∈ spec A) (hk : ∀ c : g.Eb, algebraMap g.Eb K c ∈ R) {c : ℕ} (x : Fin c → L.FormField) (f : L.FormField)
    (h : L.incl f ∈ span R (Set.range fun i => L.incl (x i))) : f ∈ span (L.restrictSubalgebra R) (Set.range x) := by
  obtain ⟨hloc, hlo⟩ := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mem_spec_iff.1 hR
  have hlev' : A = L.baseChangeSubalgebra (L.restrictSubalgebra A) := hlev
  obtain ⟨b, hbA, hbU, hb⟩ := (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mem_span_iff_of_isLocalizationOf hlo).1 h
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun A).1 hb
  obtain ⟨m, e, α, hind, -, hα, hexp⟩ := exists_sum_expansion_of_mem_baseChangeSubalgebra hS L (L.restrictSubalgebra A) (Fin.cons b (fun i => (a i : K)) : Fin (c + 1) → K) (by
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [Fin.cons_zero]; exact hlev'.le hbA
    · rw [Fin.cons_succ]; exact hlev'.le (a i).2)
  have hb' : b = ∑ j, algebraMap g.Eb K (e j) * L.incl (α 0 j) := by
    have := hexp 0; rwa [Fin.cons_zero] at this
  have ha' : ∀ i : Fin c, (a i : K) = ∑ j, algebraMap g.Eb K (e j) * L.incl (α i.succ j) := fun i => by
    have := hexp i.succ; rwa [Fin.cons_succ] at this
  have hrel : ∑ j, algebraMap g.Eb K (e j) * L.incl (α 0 j * f - ∑ i, α i.succ j * x i) = 0 := by
    have e1 : ∀ j, algebraMap g.Eb K (e j) * L.incl (α 0 j * f - ∑ i, α i.succ j * x i) =
        algebraMap g.Eb K (e j) * L.incl (α 0 j) * L.incl f - ∑ i, algebraMap g.Eb K (e j) * L.incl (α i.succ j) * L.incl (x i) := fun j => by
      rw [map_sub, map_mul, map_sum, mul_sub, Finset.mul_sum, mul_assoc]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, mul_assoc]
    rw [Finset.sum_congr rfl fun j _ => e1 j, Finset.sum_sub_distrib, ← Finset.sum_mul, ← hb', Finset.sum_comm, ← ha, sub_eq_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_mul, ← ha' i]
    rfl
  have hz := hD kk g K L (m + 1) e _ hind hrel
  have hex : ∃ j, IsUnitIn (L.restrictSubalgebra R) (α 0 j) := by
    by_contra hno
    push Not at hno
    have hn : ∀ j, L.incl (α 0 j) ∈ nonunitsIn R := fun j => (mem_nonunitsIn_restrictSubalgebra_iff_inclusion_mem_nonunitsIn L R).1 ⟨hlo.1 (hα 0 j), hno j⟩
    have : b ∈ nonunitsIn R := by
      rw [← Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.span_nonunitsIn hloc, hb']
      refine Submodule.sum_mem _ fun j _ => ?_
      exact Submodule.smul_mem _ (⟨algebraMap g.Eb K (e j), hk _⟩ : R) (Submodule.subset_span (hn j))
    exact this.2 hbU
  obtain ⟨j, hj⟩ := hex
  have hf : f = ∑ i, ((α 0 j)⁻¹ * α i.succ j) * x i := by
    have := sub_eq_zero.1 (hz j)
    rw [Finset.sum_congr rfl fun i _ => mul_assoc (α 0 j)⁻¹ (α i.succ j) (x i), ← Finset.mul_sum, ← this, inv_mul_cancel_left₀ hj.2.1]
  rw [hf]
  refine Submodule.sum_mem _ fun i _ => ?_
  exact Submodule.smul_mem _ (⟨(α 0 j)⁻¹ * α i.succ j, (L.restrictSubalgebra R).mul_mem hj.2.2 (hlo.1 (hα i.succ j))⟩ : L.restrictSubalgebra R)
    (Submodule.subset_span ⟨i, rfl⟩)

theorem isAlgebraic_rankOneBase_over_discreteSubfield (L : DiscreteSubfield g) : Algebra.IsAlgebraic L.E g.Eb := ⟨fun x => by
  obtain ⟨q, hq, hx⟩ := g.isAlgebraic_discreteSubfield x
  refine ⟨q.map (Subfield.inclusion L.le), (Polynomial.map_ne_zero_iff (Subfield.inclusion L.le).injective).2 hq, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  exact hx⟩

theorem charZero_discreteSubfield [CharZero g.Eb] (L : DiscreteSubfield g) : CharZero L.E :=
  ⟨fun a b h => Nat.cast_injective (R := g.Eb) (by simpa using congrArg L.E.subtype h)⟩

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 800000 in
theorem mem_span_image_maximalIdeal_restrictSubalgebra (hS : IntegersSplitOverLevelIntegers.{u}) [CharZero g.Eb] (L : FunctionFieldForm g K) (A R : Subalgebra g.vE.integer K) (hlev : IsChartDefinedOverForm L A)
    (hR : R ∈ spec A) (hk : ∀ c : g.Eb, algebraMap g.Eb K c ∈ R) [IsLocalRing R] [IsLocalRing (L.restrictSubalgebra R)] (z : R)
    (hz : z ∈ maximalIdeal R) : z ∈ Ideal.span (L.restrictSubalgebraHom R '' (maximalIdeal (L.restrictSubalgebra R) : Set (L.restrictSubalgebra R))) := by
  obtain ⟨-, hAR, hfr⟩ := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mem_spec_iff.1 hR
  have hlev' : A = L.baseChangeSubalgebra (L.restrictSubalgebra A) := hlev
  obtain ⟨a₁, ha₁, b, hb, hbU, hzab⟩ := hfr z z.2
  obtain ⟨m, e, α, -, -, hα, hexp⟩ := exists_sum_expansion_of_mem_baseChangeSubalgebra hS L (L.restrictSubalgebra A) (fun _ : Fin 1 => a₁) (fun _ => hlev'.le ha₁)
  have hαS : ∀ j, α 0 j ∈ L.restrictSubalgebra R := fun j => hAR (hα 0 j)
  have hkS := algebraMap_mem_restrictSubalgebra L hk
  letI aSR : Algebra (L.restrictSubalgebra R) R := (L.restrictSubalgebraHom R).toAlgebra
  letI aES : Algebra L.E (L.restrictSubalgebra R) := (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.RegularityOfSemistableCharts.constantsHom (L.restrictSubalgebra R) hkS).toAlgebra
  letI aER : Algebra L.E R := ((L.restrictSubalgebraHom R).comp (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.RegularityOfSemistableCharts.constantsHom (L.restrictSubalgebra R) hkS)).toAlgebra
  letI : @IsScalarTower L.E (L.restrictSubalgebra R) R aES.toSMul aSR.toSMul aER.toSMul :=
    @IsScalarTower.of_algebraMap_eq L.E (L.restrictSubalgebra R) R
      inferInstance (L.restrictSubalgebra R).toCommSemiring R.toSemiring aES aSR aER (fun _ => rfl)
  have : IsLocalHom (algebraMap (L.restrictSubalgebra R) R) := isLocalHom_restrictSubalgebraHom L R
  have : CharZero L.E := charZero_discreteSubfield L.toDiscreteSubfieldOver
  have halg : Algebra.IsAlgebraic L.E g.Eb := isAlgebraic_rankOneBase_over_discreteSubfield L.toDiscreteSubfieldOver
  have hfd : FiniteDimensional L.E (IntermediateField.adjoin L.E (Set.range e)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  let φ : IntermediateField.adjoin L.E (Set.range e) →ₐ[L.E] R :=
    { toRingHom := (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.RegularityOfSemistableCharts.constantsHom R hk).comp (algebraMap (IntermediateField.adjoin L.E (Set.range e)) g.Eb)
      commutes' := fun c => Subtype.ext (L.compat c).symm }
  have hw : ((∑ j, algebraMap (L.restrictSubalgebra R) R ⟨α 0 j, hαS j⟩ *
      φ ⟨e j, IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩⟩ : R) : K) = a₁ := by
    rw [hexp 0, AddSubmonoidClass.coe_finsetSum]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hwz : (∑ j, algebraMap (L.restrictSubalgebra R) R ⟨α 0 j, hαS j⟩ *
      φ ⟨e j, IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩⟩ : R) = z * ⟨b, hAR hb⟩ := by
    apply Subtype.ext
    rw [hw]
    show a₁ = (z : K) * b
    rw [hzab, div_mul_cancel₀ _ hbU.2.1]
  have key := sum_mul_mem_map_maximalIdeal_of_mem_maximalIdeal φ (fun j => (⟨α 0 j, hαS j⟩ : L.restrictSubalgebra R))
    (fun j => ⟨e j, IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩⟩) (by rw [hwz]; exact Ideal.mul_mem_right _ _ hz)
  rw [hwz] at key
  have hzz : z = z * ⟨b, hAR hb⟩ * ⟨b⁻¹, hbU.2.2⟩ := by
    apply Subtype.ext
    show (z : K) = (z : K) * b * b⁻¹
    rw [mul_assoc, mul_inv_cancel₀ hbU.2.1, mul_one]
  rw [hzz]
  exact Ideal.mul_mem_right _ _ key

def integersInclusion (L : DiscreteSubfield g) : L.valuation.integer →+* g.vE.integer where
  toFun a := ⟨((a : L.E) : g.Eb), a.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem exists_eval₂_integersInclusion_eq_zero (L : DiscreteSubfield g) (c : g.Eb) : ∃ P : Polynomial L.valuation.integer, P ≠ 0 ∧ P.eval₂ (g.vE.integer.subtype.comp (integersInclusion L)) c = 0 := by
  have h1 : Algebra.IsAlgebraic L.valuation.integer L.E := ⟨fun x => by
    obtain ⟨N, hN⟩ := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.UniformizerPowers.exists_valuation_uniformizer_pow_mul_le_one (vk := L.valuation) x
    have hπ : L.valuation (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ L.valuation ^ N) ≤ 1 := by
      rw [map_pow]; exact pow_le_one' (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.lt (vk := L.valuation)).le N
    refine IsAlgebraic.of_smul_isIntegral (y := (⟨_, hπ⟩ : L.valuation.integer)) ?_ ?_
    · rw [isNilpotent_iff_eq_zero]
      intro h
      exact pow_ne_zero N (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ne (vk := L.valuation)) (congrArg Subtype.val h)
    · have : (⟨_, hπ⟩ : L.valuation.integer) • x = algebraMap L.valuation.integer L.E ⟨_, hN⟩ := rfl
      rw [this]; exact isIntegral_algebraMap⟩
  have : IsScalarTower L.valuation.integer L.E g.Eb := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨P, hP, h0⟩ := IsAlgebraic.restrictScalars L.valuation.integer ((isAlgebraic_rankOneBase_over_discreteSubfield L).isAlgebraic c)
  exact ⟨P, hP, h0⟩

attribute [local instance] isLocalHom_restrictSubalgebraHom

section
open Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.RegularityOfSemistableCharts
variable (L : FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) [IsLocalRing R] [IsLocalRing (L.restrictSubalgebra R)]

theorem residueFieldMap_algebraMap_integers (a : L.valuation.integer) :
    ResidueField.map (L.restrictSubalgebraHom R) (algebraMap L.valuation.integer (ResidueField (L.restrictSubalgebra R)) a) =
      algebraMap g.vE.integer (ResidueField R) (integersInclusion L.toDiscreteSubfieldOver a) := by
  show ResidueField.map (L.restrictSubalgebraHom R) (residue _ (algebraMap L.valuation.integer (L.restrictSubalgebra R) a)) =
    residue _ (algebraMap g.vE.integer R (integersInclusion L.toDiscreteSubfieldOver a))
  rw [ResidueField.map_residue]
  congr 1
  exact Subtype.ext (L.compat (a : L.E))

theorem exists_residueConstants_hom : ∃ f : residueConstants (L.restrictSubalgebra R) →+* residueConstants R,
    (∀ z, ((f z : residueConstants R) : ResidueField R) = ResidueField.map (L.restrictSubalgebraHom R) (z : ResidueField (L.restrictSubalgebra R))) ∧
    ∀ a, f (toResidueConstants (L.restrictSubalgebra R) a) = toResidueConstants R (integersInclusion L.toDiscreteSubfieldOver a) := by
  refine ⟨((ResidueField.map (L.restrictSubalgebraHom R)).comp (residueConstants (L.restrictSubalgebra R)).subtype).codRestrict (residueConstants R) (fun z => ?_), fun _ => rfl,
    fun a => Subtype.ext (residueFieldMap_algebraMap_integers L R a)⟩
  obtain ⟨a, ha⟩ := z.2
  exact ⟨integersInclusion L.toDiscreteSubfieldOver a, by rw [← residueFieldMap_algebraMap_integers, ha]; rfl⟩

theorem toResidueConstants_injective (hk : ∀ c : g.Eb, algebraMap g.Eb K c ∈ R) : Function.Injective (toResidueConstants (L.restrictSubalgebra R)) := by
  have hkS := algebraMap_mem_restrictSubalgebra L hk
  rw [injective_iff_map_eq_zero]
  intro a ha
  by_contra hne
  have hne' : (a : L.E) ≠ 0 := fun h => hne (Subtype.ext h)
  refine (toResidueConstants_ne_zero_iff (L.restrictSubalgebra R) a).2 ⟨hkS _, (map_ne_zero _).2 hne', ?_⟩ ha
  rw [← map_inv₀]; exact hkS _

theorem exists_eval₂_residueConstants_eq_zero (hk : ∀ c : g.Eb, algebraMap g.Eb K c ∈ R) (f : residueConstants (L.restrictSubalgebra R) →+* residueConstants R)
    (hf : ∀ a, f (toResidueConstants (L.restrictSubalgebra R) a) = toResidueConstants R (integersInclusion L.toDiscreteSubfieldOver a)) (z : residueConstants R) :
    ∃ P : Polynomial (residueConstants (L.restrictSubalgebra R)), P ≠ 0 ∧ P.eval₂ f z = 0 := by
  obtain ⟨c, hc⟩ := toResidueConstants_surjective R z
  obtain ⟨P, hP, h0⟩ := exists_eval₂_integersInclusion_eq_zero L.toDiscreteSubfieldOver c.1
  have h1 : P.eval₂ (integersInclusion L.toDiscreteSubfieldOver) c = 0 := by
    apply Subtype.val_injective
    have e := Polynomial.hom_eval₂ P (integersInclusion L.toDiscreteSubfieldOver) g.vE.integer.subtype c
    exact e.trans h0
  have hf' : f.comp (toResidueConstants (L.restrictSubalgebra R)) = (toResidueConstants R).comp (integersInclusion L.toDiscreteSubfieldOver) := RingHom.ext hf
  refine ⟨P.map (toResidueConstants (L.restrictSubalgebra R)), (Polynomial.map_ne_zero_iff (toResidueConstants_injective L R hk)).2 hP, ?_⟩
  rw [← hc, Polynomial.eval₂_map, hf', ← Polynomial.hom_eval₂, h1, map_zero]

theorem card_residueTranscendenceBasis_restrict_le (hk : ∀ c : g.Eb, algebraMap g.Eb K c ∈ R) {d d' : ℕ} (W : Fin d → K) (hW : IsResidueTranscendenceBasis R W)
    (W' : Fin d' → L.FormField) (hW' : IsResidueTranscendenceBasis (L.restrictSubalgebra R) W') : d' ≤ d := by
  obtain ⟨f, hf1, hf2⟩ := exists_residueConstants_hom L R
  have hx := (isTranscendenceBasis_residue_of_isResidueTranscendenceBasis (L.restrictSubalgebra R) W' hW' (mem_of_isResidueTranscendenceBasis (L.restrictSubalgebra R) W' hW')).1
  have hcomm : (algebraMap (residueConstants R) (ResidueField R)).comp f =
      (ResidueField.map (L.restrictSubalgebraHom R)).comp (algebraMap (residueConstants (L.restrictSubalgebra R)) (ResidueField (L.restrictSubalgebra R))) := RingHom.ext hf1
  have hind := algebraicIndependent_comp_of_algebraic (O₁ := residueConstants (L.restrictSubalgebra R)) (O₂ := residueConstants R) (ResidueField.map (L.restrictSubalgebraHom R)) f hcomm Subtype.val_injective
    (exists_eval₂_residueConstants_eq_zero L R hk f hf2) hx
  have hc := hind.lift_cardinalMk_le_trdeg
  rw [trdeg_residueField_eq R W hW] at hc
  simpa using hc

end

end
end Desingularization.SemistableReduction.LevelIdeals
