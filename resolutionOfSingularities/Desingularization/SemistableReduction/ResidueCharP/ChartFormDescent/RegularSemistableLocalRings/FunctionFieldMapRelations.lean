import Desingularization.SemistableReduction.ResidueCharP.ChartFormDescent.RegularSemistableLocalRings.FunctionFieldMapLogChart
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals.EtaleChartDescent
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts Desingularization.SemistableReduction.LevelIdeals.FunctionFieldMaps

variable {kk : Type u} [Field kk] {g : RankOneBase kk} {B B' : Subfield g.Eb} {K : Type u} [Field K] [Algebra g.Eb K]
  {F : FunctionFieldFormOver g B' K} {L : FunctionFieldFormOver g B K}

theorem sum_mul_functionFieldMap_eq_of_coeff_eq_sum (hU : FormLE F L) {n m : ℕ} (c : Fin n → L.valuation.integer) (d : Fin m → L.valuation.integer)
    (α : Fin n → Fin m → F.valuation.integer) (hc : ∀ i, c i = ∑ j, integerRingMap hU (α i j) * d j) (b : Fin n → F.FormField) :
    ∑ i, algebraMap L.valuation.integer L.FormField (c i) * functionFieldMap hU (b i) =
      ∑ j, algebraMap L.valuation.integer L.FormField (d j) * functionFieldMap hU (∑ i, algebraMap F.valuation.integer F.FormField (α i j) * b i) := by
  calc ∑ i, algebraMap L.valuation.integer L.FormField (c i) * functionFieldMap hU (b i)
      = ∑ i, ∑ j, algebraMap L.valuation.integer L.FormField (d j) *
          (functionFieldMap hU (algebraMap F.valuation.integer F.FormField (α i j)) * functionFieldMap hU (b i)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hc i, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_mul, functionFieldMap_algebraMap_integer]
        ring
    _ = ∑ j, ∑ i, algebraMap L.valuation.integer L.FormField (d j) *
          (functionFieldMap hU (algebraMap F.valuation.integer F.FormField (α i j)) * functionFieldMap hU (b i)) :=
        Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul]

theorem exists_relations_of_sum_mul_functionFieldMap_eq_zero (hI : IsDiscreteValuationRingIntegerOfDiscrete.{u}) (hld : LinearIndepOverFieldFormOverSubfield.{u}) (hU : FormLE F L) (n : ℕ) (c : Fin n → L.valuation.integer) (β : Fin n → F.FormField)
    (h : ∑ i, algebraMap L.valuation.integer L.FormField (c i) * functionFieldMap hU (β i) = 0) :
    ∃ (m : ℕ) (d : Fin m → L.valuation.integer) (α : Fin n → Fin m → F.valuation.integer),
      (∀ i, c i = ∑ j, integerRingMap hU (α i j) * d j) ∧ ∀ j, ∑ i, algebraMap F.valuation.integer F.FormField (α i j) * β i = 0 := by
  obtain ⟨m, d, α, hd, hc⟩ := exists_linearIndependent_decomposition_integer hI hU n c
  refine ⟨m, d, α, hc, eq_zero_of_sum_functionFieldMap_eq_zero hld hU m d _ hd ?_⟩
  rw [← sum_mul_functionFieldMap_eq_of_coeff_eq_sum hU c d α hc β]
  exact h

theorem mem_of_functionFieldMap_mem_adjoin (hI : IsDiscreteValuationRingIntegerOfDiscrete.{u}) (hld : LinearIndepOverFieldFormOverSubfield.{u}) (hU : FormLE F L) (BF : Subalgebra F.valuation.integer F.FormField) (x : F.FormField)
    (hx : functionFieldMap hU x ∈ Algebra.adjoin L.valuation.integer (functionFieldMap hU '' (BF : Set F.FormField))) : x ∈ BF := by
  obtain ⟨n, c, b, hxe⟩ := exists_sum_of_mem_adjoin_image hU BF hx
  have hrel : ∑ i : Fin (n + 1), algebraMap L.valuation.integer L.FormField ((Fin.cons 1 c : Fin (n + 1) → L.valuation.integer) i) *
      functionFieldMap hU ((Fin.cons (-x) (fun i => (b i : F.FormField)) : Fin (n + 1) → F.FormField) i) = 0 := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [map_one, one_mul, map_neg, hxe]
    exact neg_add_cancel _
  obtain ⟨m, d, α, hc, hz⟩ := exists_relations_of_sum_mul_functionFieldMap_eq_zero hI hld hU _ _ _ hrel
  have h1 : (1 : L.valuation.integer) = ∑ j, integerRingMap hU (α 0 j) * d j := hc 0
  have hex : ∃ j, F.valuation (α 0 j : F.E) = 1 := by
    by_contra hcon
    push Not at hcon
    have hlt : ∀ j, L.valuation ((integerRingMap hU (α 0 j) * d j : L.valuation.integer) : L.E) < 1 := fun j => by
      show L.valuation (constantFieldMap hU (α 0 j).1 * (d j).1) < 1
      rw [map_mul, valuation_constantFieldMap]
      exact mul_lt_one_of_lt_of_le (lt_of_le_of_ne (α 0 j).2 (hcon j)) (d j).2
    have h2 : L.valuation ((∑ j, integerRingMap hU (α 0 j) * d j : L.valuation.integer) : L.E) < 1 := by
      have h3 : ((∑ j, integerRingMap hU (α 0 j) * d j : L.valuation.integer) : L.E) =
          ∑ j, ((integerRingMap hU (α 0 j) * d j : L.valuation.integer) : L.E) :=
        map_sum L.valuation.integer.subtype _ _
      rw [h3]
      exact L.valuation.map_sum_lt one_ne_zero fun j _ => hlt j
    rw [← h1] at h2
    have h4 : L.valuation ((1 : L.valuation.integer) : L.E) = 1 := map_one L.valuation
    rw [h4] at h2
    exact lt_irrefl _ h2
  obtain ⟨j, hj⟩ := hex
  have hzj := hz j
  rw [Fin.sum_univ_succ] at hzj
  simp only [Fin.cons_zero, Fin.cons_succ] at hzj
  have hu0 : (α 0 j : F.E) ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hj
    exact zero_ne_one hj
  let ui : F.valuation.integer := ⟨(α 0 j : F.E)⁻¹, by show F.valuation _ ≤ 1; rw [map_inv₀, hj, inv_one]⟩
  have hui : ui * α 0 j = 1 := Subtype.ext (inv_mul_cancel₀ hu0)
  have h3 : ∑ i : Fin n, algebraMap F.valuation.integer F.FormField (α i.succ j) * (b i : F.FormField) =
      algebraMap F.valuation.integer F.FormField (α 0 j) * x := by
    linear_combination hzj
  have hx' : x = algebraMap F.valuation.integer F.FormField ui *
      ∑ i : Fin n, algebraMap F.valuation.integer F.FormField (α i.succ j) * (b i : F.FormField) := by
    rw [h3, ← mul_assoc, ← map_mul, hui, map_one, one_mul]
  rw [hx']
  exact BF.mul_mem (BF.algebraMap_mem _) (sum_mem fun i _ => BF.mul_mem (BF.algebraMap_mem _) (b i).2)

theorem fg_restrictSubalgebra_of_adjoin_finset (hI : IsDiscreteValuationRingIntegerOfDiscrete.{u}) (hld : LinearIndepOverFieldFormOverSubfield.{u}) (hU : FormLE F L) (A : Subalgebra g.vE.integer K) (S : Finset L.FormField)
    (hS : Algebra.adjoin L.valuation.integer (S : Set L.FormField) = L.restrictSubalgebra A) (hSubsetRange : ∀ x ∈ S, ∃ z : F.FormField, functionFieldMap hU z = x) : (F.restrictSubalgebra A).FG := by
  let T : Set F.FormField := functionFieldMap hU ⁻¹' (S : Set L.FormField)
  have hT : T.Finite := S.finite_toSet.preimage (functionFieldMap hU).injective.injOn
  have hle : Algebra.adjoin F.valuation.integer T ≤ F.restrictSubalgebra A := Algebra.adjoin_le fun z hz =>
    (functionFieldMap_mem_restrictSubalgebra_iff hU A z).1 (by rw [← hS]; exact Algebra.subset_adjoin hz)
  refine Subalgebra.fg_def.2 ⟨T, hT, le_antisymm hle fun x hx => mem_of_functionFieldMap_mem_adjoin hI hld hU _ x ?_⟩
  have h1 : functionFieldMap hU x ∈ L.restrictSubalgebra A := (functionFieldMap_mem_restrictSubalgebra_iff hU A x).2 hx
  rw [← hS] at h1
  refine Algebra.adjoin_mono (fun s hs => ?_) h1
  obtain ⟨z, rfl⟩ := hSubsetRange s hs
  exact ⟨z, Algebra.subset_adjoin hs, rfl⟩

theorem exists_eq_div_restrictSubalgebra_of_formLE (hI : IsDiscreteValuationRingIntegerOfDiscrete.{u}) (hld : LinearIndepOverFieldFormOverSubfield.{u}) (hU : FormLE F L) (A : Subalgebra g.vE.integer K)
    (hgen : L.restrictSubalgebra A = Algebra.adjoin L.valuation.integer (functionFieldMap hU '' (F.restrictSubalgebra A : Set F.FormField)))
    (hfr : ∀ x : L.FormField, ∃ a ∈ L.restrictSubalgebra A, ∃ b ∈ L.restrictSubalgebra A, b ≠ 0 ∧ x = a / b) (x : F.FormField) :
    ∃ a ∈ F.restrictSubalgebra A, ∃ b ∈ F.restrictSubalgebra A, b ≠ 0 ∧ x = a / b := by
  obtain ⟨a, ha, b, hb, hb0, hx⟩ := hfr (functionFieldMap hU x)
  rw [hgen] at ha hb
  obtain ⟨n₁, c₁, a₁, ha'⟩ := exists_sum_of_mem_adjoin_image hU _ ha
  obtain ⟨n₂, c₂, b₂, hb'⟩ := exists_sum_of_mem_adjoin_image hU _ hb
  have hba : b * functionFieldMap hU x = a := by rw [hx, ← mul_div_assoc, mul_div_cancel_left₀ _ hb0]
  have hrel : ∑ i : Fin (n₂ + n₁), algebraMap L.valuation.integer L.FormField (Fin.append c₂ c₁ i) *
      functionFieldMap hU (Fin.append (fun i => (b₂ i : F.FormField) * x) (fun i => -(a₁ i : F.FormField)) i) = 0 := by
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, map_mul, map_neg, mul_neg, Finset.sum_neg_distrib]
    rw [← ha', ← hba, hb', Finset.sum_mul]
    simp only [mul_assoc]
    exact add_neg_cancel _
  obtain ⟨m, d, α, hc, hz⟩ := exists_relations_of_sum_mul_functionFieldMap_eq_zero hI hld hU _ _ _ hrel
  have hBA : ∀ j, (∑ i : Fin n₂, algebraMap F.valuation.integer F.FormField (α (Fin.castAdd n₁ i) j) * (b₂ i : F.FormField)) * x =
      ∑ i : Fin n₁, algebraMap F.valuation.integer F.FormField (α (Fin.natAdd n₂ i) j) * (a₁ i : F.FormField) := fun j => by
    have h1 := hz j
    rw [Fin.sum_univ_add] at h1
    simp only [Fin.append_left, Fin.append_right, mul_neg, Finset.sum_neg_distrib] at h1
    rw [Finset.sum_mul]
    simp only [mul_assoc]
    linear_combination h1
  have hb'' := sum_mul_functionFieldMap_eq_of_coeff_eq_sum hU c₂ d (fun i => α (Fin.castAdd n₁ i))
    (fun i => by have h2 := hc (Fin.castAdd n₁ i); rwa [Fin.append_left] at h2) fun i => (b₂ i : F.FormField)
  have hex : ∃ j, (∑ i : Fin n₂, algebraMap F.valuation.integer F.FormField (α (Fin.castAdd n₁ i) j) * (b₂ i : F.FormField)) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hb0
    rw [hb', hb'']
    exact Finset.sum_eq_zero fun j _ => by rw [hcon j, map_zero, mul_zero]
  obtain ⟨j, hj⟩ := hex
  refine ⟨∑ i : Fin n₁, algebraMap F.valuation.integer F.FormField (α (Fin.natAdd n₂ i) j) * (a₁ i : F.FormField),
    sum_mem fun i _ => (F.restrictSubalgebra A).mul_mem ((F.restrictSubalgebra A).algebraMap_mem (α (Fin.natAdd n₂ i) j)) (a₁ i).2,
    ∑ i : Fin n₂, algebraMap F.valuation.integer F.FormField (α (Fin.castAdd n₁ i) j) * (b₂ i : F.FormField),
    sum_mem fun i _ => (F.restrictSubalgebra A).mul_mem ((F.restrictSubalgebra A).algebraMap_mem (α (Fin.castAdd n₁ i) j)) (b₂ i).2, hj, ?_⟩
  rw [← hBA j]
  exact (mul_div_cancel_left₀ x hj).symm

theorem mem_restrictSubalgebra_of_isIntegral (F : FunctionFieldFormOver g B' K) (A : Subalgebra g.vE.integer K) (hn : ∀ x : K, IsIntegral A x → x ∈ A) (x : F.FormField)
    (hx : IsIntegral (F.restrictSubalgebra A) x) : x ∈ F.restrictSubalgebra A :=
  hn _ (IsIntegral.map_of_comp_eq (F.restrictSubalgebraHom A) F.incl (RingHom.ext fun _ => rfl) hx)

end Desingularization.SemistableReduction.LevelIdeals.EtaleChartDescent
