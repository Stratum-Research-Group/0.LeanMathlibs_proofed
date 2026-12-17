import Desingularization.SemistableReduction.ResidueCharP.ChartFormDescent.RegularSemistableLocalRings.EtaleFaithfullyFlatDescent
import Desingularization.SemistableReduction.ResidueCharP.ChartFormDescent.RegularSemistable
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FormsOverSubfield
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals.FunctionFieldMaps

variable {kk : Type u} [Field kk] {g : RankOneBase kk} {B B' : Subfield g.Eb} {K : Type u} [Field K] [Algebra g.Eb K]
  {F : FunctionFieldFormOver g B' K} {L : FunctionFieldFormOver g B K}

def constantFieldMap (hU : FormLE F L) : F.E →+* L.E := Subfield.inclusion hU.1

theorem valuation_constantFieldMap (hU : FormLE F L) (c : F.E) : L.valuation (constantFieldMap hU c) = F.valuation c := rfl

theorem exists_inclusion_eq_inclusion (hU : FormLE F L) (x : F.FormField) : ∃ y : L.FormField, L.incl y = F.incl x := hU.2 ⟨x, rfl⟩

noncomputable def functionFieldMap (hU : FormLE F L) : F.FormField →+* L.FormField where
  toFun x := Classical.choose (exists_inclusion_eq_inclusion hU x)
  map_one' := L.incl.injective (by rw [Classical.choose_spec (exists_inclusion_eq_inclusion hU 1), map_one, map_one])
  map_mul' a b := L.incl.injective (by
    rw [Classical.choose_spec (exists_inclusion_eq_inclusion hU (a * b)), map_mul, map_mul, Classical.choose_spec (exists_inclusion_eq_inclusion hU a),
      Classical.choose_spec (exists_inclusion_eq_inclusion hU b)])
  map_zero' := L.incl.injective (by rw [Classical.choose_spec (exists_inclusion_eq_inclusion hU 0), map_zero, map_zero])
  map_add' a b := L.incl.injective (by
    rw [Classical.choose_spec (exists_inclusion_eq_inclusion hU (a + b)), map_add, map_add, Classical.choose_spec (exists_inclusion_eq_inclusion hU a),
      Classical.choose_spec (exists_inclusion_eq_inclusion hU b)])

theorem inclusion_functionFieldMap (hU : FormLE F L) (x : F.FormField) : L.incl (functionFieldMap hU x) = F.incl x := Classical.choose_spec (exists_inclusion_eq_inclusion hU x)

theorem functionFieldMap_algebraMap (hU : FormLE F L) (c : F.E) : functionFieldMap hU (algebraMap F.E F.FormField c) = algebraMap L.E L.FormField (constantFieldMap hU c) :=
  L.incl.injective (by rw [inclusion_functionFieldMap, F.compat, L.compat]; rfl)

def integerRingMap (hU : FormLE F L) : F.valuation.integer →+* L.valuation.integer where
  toFun x := ⟨constantFieldMap hU x.1, x.2⟩
  map_one' := Subtype.ext (map_one (constantFieldMap hU))
  map_mul' a b := Subtype.ext (map_mul (constantFieldMap hU) a.1 b.1)
  map_zero' := Subtype.ext (map_zero (constantFieldMap hU))
  map_add' a b := Subtype.ext (map_add (constantFieldMap hU) a.1 b.1)

theorem functionFieldMap_algebraMap_integer (hU : FormLE F L) (c : F.valuation.integer) :
    functionFieldMap hU (algebraMap F.valuation.integer F.FormField c) = algebraMap L.valuation.integer L.FormField (integerRingMap hU c) := functionFieldMap_algebraMap hU c.1

theorem integerRingMap_injective (hU : FormLE F L) : Function.Injective (integerRingMap hU) := fun _ _ h =>
  Subtype.ext (Subtype.ext (congrArg (fun z : L.valuation.integer => ((z : L.E) : g.Eb)) h))

noncomputable def subalgebraMap (hU : FormLE F L) (BF : Subalgebra F.valuation.integer F.FormField) (BL : Subalgebra L.valuation.integer L.FormField)
    (h : ∀ x ∈ BF, functionFieldMap hU x ∈ BL) : BF →+* BL where
  toFun x := ⟨functionFieldMap hU x, h x x.2⟩
  map_one' := Subtype.ext (map_one (functionFieldMap hU))
  map_mul' a b := Subtype.ext (map_mul (functionFieldMap hU) a.1 b.1)
  map_zero' := Subtype.ext (map_zero (functionFieldMap hU))
  map_add' a b := Subtype.ext (map_add (functionFieldMap hU) a.1 b.1)

theorem exists_pow_mul_valuation_le_one {k : Type u} [Field k] (vk : Valuation k ℝ≥0) (ϖ : k) (hlt : vk ϖ < 1) {m : ℕ} (a : Fin m → k) :
    ∃ N : ℕ, ∀ j, vk (ϖ ^ N * a j) ≤ 1 := by
  have h1 : ∀ j, ∃ n : ℕ, vk (ϖ ^ n * a j) ≤ 1 := fun j => by
    by_cases h0 : a j = 0
    · exact ⟨0, by simp [h0]⟩
    · have hne : vk (a j) ≠ 0 := (Valuation.ne_zero_iff vk).2 h0
      obtain ⟨n, hn⟩ := NNReal.exists_pow_lt_of_lt_one (inv_pos.2 (zero_lt_iff.2 hne)) hlt
      refine ⟨n, ?_⟩
      rw [map_mul, map_pow]
      calc vk ϖ ^ n * vk (a j) ≤ (vk (a j))⁻¹ * vk (a j) := mul_le_mul' hn.le le_rfl
        _ = 1 := inv_mul_cancel₀ hne
  choose n hn using h1
  refine ⟨Finset.univ.sup n, fun j => ?_⟩
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (Finset.le_sup (f := n) (Finset.mem_univ j))
  rw [ht, pow_add, mul_comm (ϖ ^ n j), mul_assoc, map_mul]
  exact mul_le_one' (by rw [map_pow]; exact pow_le_one' hlt.le t) (hn j)

theorem faithfullyFlat_integerRingMap (hI : IsDiscreteValuationRingIntegerOfDiscrete.{u}) (hU : FormLE F L) : (integerRingMap hU).FaithfullyFlat := by
  let _ : Algebra F.valuation.integer L.valuation.integer := (integerRingMap hU).toAlgebra
  have dF : IsDiscreteValuationRing F.valuation.integer := (hI F.E F.valuation rfl).1
  have dL : IsDiscreteValuationRing L.valuation.integer := (hI L.E L.valuation rfl).1
  have tf : Module.IsTorsionFree F.valuation.integer L.valuation.integer :=
    Module.isTorsionFree_iff_algebraMap_injective.2 (integerRingMap_injective hU)
  have lh : IsLocalHom (algebraMap F.valuation.integer L.valuation.integer) := ⟨fun x hx => by
    rw [(Valuation.integer.integers F.valuation).isUnit_iff_valuation_eq_one]
    exact ((Valuation.integer.integers L.valuation).isUnit_iff_valuation_eq_one).1 hx⟩
  exact Module.FaithfullyFlat.of_flat_of_isLocalHom

def IsLinearIndependentOverConstants (F : FunctionFieldFormOver g B' K) (L : FunctionFieldFormOver g B K) (m : ℕ) (d : Fin m → L.valuation.integer) : Prop :=
  LinearIndepOverLevelFieldOverSubfield F.toDiscreteSubfieldOver fun j => ((d j : L.E) : g.Eb)

theorem exists_linearIndependent_decomposition_integer (hI : IsDiscreteValuationRingIntegerOfDiscrete.{u}) (hU : FormLE F L) (n : ℕ) (c : Fin n → L.valuation.integer) :
    ∃ (m : ℕ) (d : Fin m → L.valuation.integer) (α : Fin n → Fin m → F.valuation.integer),
      IsLinearIndependentOverConstants F L m d ∧ ∀ i, c i = ∑ j, integerRingMap hU (α i j) * d j := by
  let _ : Algebra F.valuation.integer L.valuation.integer := (integerRingMap hU).toAlgebra
  have dF : IsDiscreteValuationRing F.valuation.integer := (hI F.E F.valuation rfl).1
  have tf : Module.IsTorsionFree F.valuation.integer L.valuation.integer :=
    Module.isTorsionFree_iff_algebraMap_injective.2 (integerRingMap_injective hU)
  obtain ⟨m, d, α, hli, hc⟩ := FaithfullyFlatEtaleDescent.exists_linearIndependent_combination_of_isPrincipalIdealRing (O := F.valuation.integer) n c
  refine ⟨m, d, α, ?_, hc⟩
  intro a ha hsum j
  obtain ⟨N, hN⟩ := exists_pow_mul_valuation_le_one g.vE F.ϖ F.lt a
  let β : Fin m → F.valuation.integer := fun j => ⟨⟨F.ϖ ^ N * a j, F.E.mul_mem (F.E.pow_mem F.mem N) (ha j)⟩, hN j⟩
  let ρ : L.valuation.integer →+* g.Eb := L.E.subtype.comp L.valuation.integer.subtype
  have hρ : Function.Injective ρ := fun _ _ h => Subtype.ext (Subtype.ext h)
  have hz : ∑ j, β j • d j = 0 := by
    apply hρ
    rw [map_sum, map_zero]
    calc ∑ j, ρ (β j • d j) = ∑ j, F.ϖ ^ N * (a j * ((d j : L.E) : g.Eb)) :=
          Finset.sum_congr rfl fun j _ => by
            rw [Algebra.smul_def, map_mul]
            show (F.ϖ ^ N * a j) * ((d j : L.E) : g.Eb) = _
            ring
      _ = F.ϖ ^ N * ∑ j, a j * ((d j : L.E) : g.Eb) := (Finset.mul_sum _ _ _).symm
      _ = 0 := by rw [hsum, mul_zero]
  have h0 : F.ϖ ^ N * a j = 0 :=
    congrArg (fun z : F.valuation.integer => ((z : F.E) : g.Eb)) (Fintype.linearIndependent_iff.1 hli β hz j)
  exact (mul_eq_zero.1 h0).resolve_left (pow_ne_zero N F.ne)

theorem eq_zero_of_sum_functionFieldMap_eq_zero (hld : LinearIndepOverFieldFormOverSubfield.{u}) (hU : FormLE F L) (m : ℕ) (d : Fin m → L.valuation.integer) (b : Fin m → F.FormField)
    (hd : IsLinearIndependentOverConstants F L m d) (h : ∑ j, algebraMap L.valuation.integer L.FormField (d j) * functionFieldMap hU (b j) = 0) : ∀ j, b j = 0 := by
  apply hld kk g B' K F m (fun j => ((d j : L.E) : g.Eb)) b hd
  have h1 := congrArg L.incl h
  rw [map_sum, map_zero] at h1
  rw [← h1]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, inclusion_functionFieldMap]
  congr 1
  exact (L.compat (d j : L.E)).symm

theorem exists_sum_of_mem_adjoin_image (hU : FormLE F L) (BF : Subalgebra F.valuation.integer F.FormField) {x : L.FormField}
    (hx : x ∈ Algebra.adjoin L.valuation.integer (functionFieldMap hU '' (BF : Set F.FormField))) :
    ∃ (n : ℕ) (c : Fin n → L.valuation.integer) (b : Fin n → BF),
      x = ∑ i, algebraMap L.valuation.integer L.FormField (c i) * functionFieldMap hU (b i) := by
  let Mn : Submonoid L.FormField := BF.toSubsemiring.toSubmonoid.map (functionFieldMap hU : F.FormField →* L.FormField)
  have hM : (Mn : Set L.FormField) = functionFieldMap hU '' (BF : Set F.FormField) := rfl
  have h1 : x ∈ Submodule.span L.valuation.integer (Mn : Set L.FormField) := by
    have h0 := Algebra.adjoin_eq_span L.valuation.integer (functionFieldMap hU '' (BF : Set F.FormField))
    rw [← hM, Submonoid.closure_eq] at h0
    rw [← h0]
    exact hx
  obtain ⟨n, c, t, rfl⟩ := Submodule.mem_span_set'.1 h1
  have h2 : ∀ i, ∃ b : BF, functionFieldMap hU b = (t i : L.FormField) := fun i => by
    obtain ⟨b, hb, hbe⟩ := (t i).2
    exact ⟨⟨b, hb⟩, hbe⟩
  choose b hb using h2
  exact ⟨n, c, b, Finset.sum_congr rfl fun i _ => by rw [hb, Algebra.smul_def]⟩

theorem isEtaleInclusion_of_adjoin_functionFieldMap (hI : IsDiscreteValuationRingIntegerOfDiscrete.{u}) (hld : LinearIndepOverFieldFormOverSubfield.{u}) (hU : FormLE F L)
    (PF AF : Subalgebra F.valuation.integer F.FormField) (PL AL : Subalgebra L.valuation.integer L.FormField) (hF : PF ≤ AF) (hL : PL ≤ AL)
    (hP : ∀ x ∈ PF, functionFieldMap hU x ∈ PL) (hA : ∀ x ∈ AF, functionFieldMap hU x ∈ AL)
    (gP : PL = Algebra.adjoin L.valuation.integer (functionFieldMap hU '' (PF : Set F.FormField)))
    (gA : AL = Algebra.adjoin L.valuation.integer (functionFieldMap hU '' (AF : Set F.FormField)))
    (het : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.IsEtaleInclusion PL AL hL) : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.IsEtaleInclusion PF AF hF := by
  show RingHom.Etale (Subalgebra.inclusion hF).toRingHom
  refine FaithfullyFlatEtaleDescent.ringHom_etale_of_faithfullyFlat_baseChange (integerRingMap hU) (algebraMap F.valuation.integer PF) (algebraMap L.valuation.integer PL)
    (Subalgebra.inclusion hF).toRingHom (Subalgebra.inclusion hL).toRingHom (subalgebraMap hU PF PL hP) (subalgebraMap hU AF AL hA)
    (RingHom.ext fun x => Subtype.ext (functionFieldMap_algebraMap_integer hU x)) (RingHom.ext fun x => Subtype.ext rfl) (faithfullyFlat_integerRingMap hI hU) (IsLinearIndependentOverConstants F L)
    (exists_linearIndependent_decomposition_integer hI hU) ?_ ?_ ?_ ?_ het
  · intro x
    have hx : (x : L.FormField) ∈ Algebra.adjoin L.valuation.integer (functionFieldMap hU '' (PF : Set F.FormField)) := by rw [← gP]; exact x.2
    obtain ⟨n, c, b, hx⟩ := exists_sum_of_mem_adjoin_image hU PF hx
    refine ⟨n, c, b, Subtype.ext ?_⟩
    show (x : L.FormField) = PL.val (∑ i, _)
    rw [map_sum]
    exact hx
  · intro m d b hd h j
    have h1 := congrArg PL.val h
    rw [map_sum, map_zero] at h1
    exact Subtype.ext (eq_zero_of_sum_functionFieldMap_eq_zero hld hU m d (fun j => (b j : F.FormField)) hd h1 j)
  · intro x
    have hx : (x : L.FormField) ∈ Algebra.adjoin L.valuation.integer (functionFieldMap hU '' (AF : Set F.FormField)) := by rw [← gA]; exact x.2
    obtain ⟨n, c, b, hx⟩ := exists_sum_of_mem_adjoin_image hU AF hx
    refine ⟨n, c, b, Subtype.ext ?_⟩
    show (x : L.FormField) = AL.val (∑ i, _)
    rw [map_sum]
    exact hx
  · intro m d b hd h j
    have h1 := congrArg AL.val h
    rw [map_sum, map_zero] at h1
    exact Subtype.ext (eq_zero_of_sum_functionFieldMap_eq_zero hld hU m d (fun j => (b j : F.FormField)) hd h1 j)

end Desingularization.SemistableReduction.LevelIdeals.FunctionFieldMaps
