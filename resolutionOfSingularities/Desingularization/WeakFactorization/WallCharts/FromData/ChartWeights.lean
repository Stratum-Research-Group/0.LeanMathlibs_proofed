import Desingularization.WeakFactorization.WallCharts.OrbitChartData.OrbitChartDefinitions
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.WeakFactorization.WallCharts.FromData
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates Desingularization.WeakFactorization Desingularization.WeakFactorization.WallCharts
universe u
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

section
variable {M : Type u} [Field M] [Algebra k M] {R : Subalgebra k M}
theorem isUnit_zpow {x : M} (hx : _root_.Desingularization.LogRegularModels.IsUnitIn R x) (n : ℤ) : _root_.Desingularization.LogRegularModels.IsUnitIn R (x ^ n) := by
  unfold _root_.Desingularization.LogRegularModels.IsUnitIn at hx ⊢
  obtain ⟨h1, h2, h3⟩ := hx
  refine ⟨?_, zpow_ne_zero n h2, ?_⟩
  · rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
    · rw [zpow_natCast]; exact pow_mem h1 m
    · rw [zpow_neg, zpow_natCast, ← inv_pow]; exact pow_mem h3 m
  · rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
    · rw [zpow_natCast, ← inv_pow]; exact pow_mem h3 m
    · rw [zpow_neg, inv_inv, zpow_natCast]; exact pow_mem h1 m
end

theorem unit_monomial_coe {n : ℕ} (g : Fin n → Lˣ) (m : Fin n → ℤ) : (generatorMonomial g m : L) = ∏ j, (g j : L) ^ m j := by
  simp only [generatorMonomial, Units.coe_prod, Units.val_zpow_eq_zpow_val]

theorem unit_monomial_natCast {n : ℕ} (g : Fin n → Lˣ) (α : Fin n → ℕ) :
    (generatorMonomial g (fun j => (α j : ℤ)) : L) = ∏ j, (g j : L) ^ α j := by
  rw [unit_monomial_coe]
  simp only [zpow_natCast]

theorem unit_monomial_single {n : ℕ} (g : Fin n → Lˣ) (j : Fin n) : generatorMonomial g (Pi.single j 1) = g j := by
  unfold generatorMonomial
  rw [Finset.prod_eq_single j]
  · simp
  · intro b _ hb
    simp [Pi.single_eq_of_ne hb]
  · intro h
    exact absurd (Finset.mem_univ j) h

variable {Y : _root_.Desingularization.LogRegularModels.Model k K} {I : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {F : GradedExtension k K L} {Wd : Wall F Y I} {R0 : Subalgebra k K}

section
variable [Desingularization.PerfectBaseField k] (o : OrbitPoint F Wd R0)

theorem isLocal : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra o.localAlgebra := by
  exact ((base_field_axioms k).spec_iff.mp o.localAlgebra_mem_spec).1
theorem chart_le : o.chartAlgebra ≤ o.localAlgebra := by
  obtain ⟨-, h⟩ := (base_field_axioms k).spec_iff.mp o.localAlgebra_mem_spec
  obtain ⟨h, -⟩ := h
  exact h

omit [Desingularization.PerfectBaseField k] in
theorem embedding_mem {r : K} (hr : r ∈ R0) : F.embedding r ∈ o.localAlgebra := by
  have h : r ∈ o.localAlgebra.comap F.embedding := by rw [o.comap_localAlgebra]; exact hr
  exact h

omit [Desingularization.PerfectBaseField k] in
theorem mem_of_embedding_mem {r : K} (hr : F.embedding r ∈ o.localAlgebra) : r ∈ R0 := by
  have h : r ∈ o.localAlgebra.comap F.embedding := hr
  rwa [o.comap_localAlgebra] at h

omit [Desingularization.PerfectBaseField k] in
theorem embedding_mem_invariants {r : K} (hr : r ∈ R0) : F.embedding r ∈ Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates.weightZeroSubalgebra F.embedding o.localAlgebra := by
  show F.embedding r ∈ (o.localAlgebra.comap F.embedding).map F.embedding
  exact Subalgebra.mem_map.mpr ⟨r, embedding_mem o hr, rfl⟩

omit [Desingularization.PerfectBaseField k] in
theorem exists_eq_embedding_of_mem_invariants {c : L} (hc : c ∈ Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates.weightZeroSubalgebra F.embedding o.localAlgebra) : ∃ r ∈ R0, c = F.embedding r := by
  have hc' : c ∈ (o.localAlgebra.comap F.embedding).map F.embedding := hc
  obtain ⟨r, hr, rfl⟩ := Subalgebra.mem_map.mp hc'
  exact ⟨r, mem_of_embedding_mem o hr, rfl⟩

omit [Desingularization.PerfectBaseField k] in
theorem mem_invariants_of_weight_zero {x : L} (hx : x ∈ o.localAlgebra) (hw : Desingularization.SemistableReduction.BallFamilies.HasMuWeight F.embedding F.gradingElement 0 x) : x ∈ Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates.weightZeroSubalgebra F.embedding o.localAlgebra := by
  obtain ⟨g, rfl⟩ := hw
  rw [zpow_zero, mul_one] at hx ⊢
  exact embedding_mem_invariants o (mem_of_embedding_mem o hx)

omit [Desingularization.PerfectBaseField k] in
theorem isUnit_embedding {r : K} (hr : _root_.Desingularization.LogRegularModels.IsUnitIn R0 r) : _root_.Desingularization.LogRegularModels.IsUnitIn o.localAlgebra (F.embedding r) := by
  obtain ⟨h1, h2, h3⟩ := hr
  refine ⟨embedding_mem o h1, (map_ne_zero F.embedding).mpr h2, ?_⟩
  rw [← map_inv₀]
  exact embedding_mem o h3

omit [Desingularization.PerfectBaseField k] in
theorem embedding_mem_nonunits {r : K} (hr : r ∈ _root_.Desingularization.LogRegularModels.nonUnits R0) : F.embedding r ∈ _root_.Desingularization.LogRegularModels.nonUnits o.localAlgebra := by
  obtain ⟨h1, h2⟩ := hr
  refine ⟨embedding_mem o h1, fun hu => h2 ?_⟩
  obtain ⟨-, hu2, hu3⟩ := hu
  refine ⟨h1, fun h => hu2 (by rw [h, map_zero]), ?_⟩
  rw [← map_inv₀] at hu3
  exact mem_of_embedding_mem o hu3

private theorem exists_finite_weight_generators (l : ℤ) :
    ∃ G : Set L, G.Finite ∧ (∀ g ∈ G, g ∈ o.chartAlgebra ∧ Desingularization.SemistableReduction.BallFamilies.HasMuWeight F.embedding F.gradingElement l g) ∧
      ∀ a ∈ o.chartAlgebra, Desingularization.SemistableReduction.BallFamilies.HasMuWeight F.embedding F.gradingElement l a →
        a ∈ Submodule.span (Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates.weightZeroSubalgebra F.embedding o.localAlgebra) G := by
  classical
  have hμ : F.gradingElement ≠ 0 := fun h => F.transcendental (h ▸ isAlgebraic_zero)
  obtain ⟨-, hcharts, -⟩ := Wd.cover
  obtain ⟨⟨hfg, -, -⟩, hinv, -⟩ := hcharts _ o.chartAlgebra_mem_charts
  obtain ⟨T, hTfin, hThom, hAT⟩ := (base_field_grading k).gens hinv hfg
  have hwt : ∀ t : T, ∃ n : ℤ, Desingularization.SemistableReduction.BallFamilies.HasMuWeight F.embedding F.gradingElement n (t : L) := by
    intro t
    obtain ⟨v, hv⟩ := hThom t t.2
    refine ⟨v 0, (F.mem_grading_iff _ _).mp ?_⟩
    have hv0 : (fun _ : Fin 1 => v 0) = v := funext fun i => by rw [Subsingleton.elim i 0]
    rwa [hv0]
  choose wt hwt using hwt
  haveI : Fintype T := hTfin.fintype
  let mon : (T →₀ ℕ) → L := fun d => d.prod fun t n => (t : L) ^ n
  let wd : (T →₀ ℕ) → ℤ := fun d => d.sum fun t n => (n : ℤ) * wt t
  have hTA : ∀ t : T, (t : L) ∈ o.chartAlgebra := fun t => by
    rw [hAT]; exact Algebra.subset_adjoin t.2
  have mon_mem : ∀ d, mon d ∈ o.chartAlgebra := fun d =>
    Subalgebra.prod_mem _ fun t _ => pow_mem (hTA t) _
  have mon_wt : ∀ d, Desingularization.SemistableReduction.BallFamilies.HasMuWeight F.embedding F.gradingElement (wd d) (mon d) := by
    intro d
    show Desingularization.SemistableReduction.BallFamilies.HasMuWeight F.embedding F.gradingElement (∑ t ∈ d.support, (d t : ℤ) * wt t) (∏ t ∈ d.support, (t : L) ^ d t)
    generalize d.support = s
    induction s using Finset.induction_on with
    | empty => simpa using hasMuWeight_one F.embedding (μ := F.gradingElement)
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha]
      exact hasMuWeight_mul F.embedding hμ (hasMuWeight_pow F.embedding hμ (hwt a) (d a)) ih
  have mon_add : ∀ d e, mon (d + e) = mon d * mon e := fun d e =>
    Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)
  have wd_add : ∀ d e, wd (d + e) = wd d + wd e := fun d e =>
    Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by push_cast; ring)
  have span_mon : ∀ a ∈ o.chartAlgebra, a ∈ Submodule.span k (Set.range mon) := by
    intro a ha
    have hmem : a ∈ Subalgebra.toSubmodule (Algebra.adjoin k (T : Set L)) := by rw [← hAT]; exact ha
    rw [Algebra.adjoin_eq_span] at hmem
    have key : ∀ x ∈ Submonoid.closure (T : Set L), ∃ d, mon d = x := by
      intro x hx
      induction hx using Submonoid.closure_induction with
      | mem t ht => exact ⟨Finsupp.single ⟨t, ht⟩ 1, by
          show (Finsupp.single (⟨t, ht⟩ : T) 1).prod (fun t n => (t : L) ^ n) = t
          rw [Finsupp.prod_single_index] <;> simp⟩
      | one => exact ⟨0, by simp [mon]⟩
      | mul x y _ _ hx hy =>
        obtain ⟨d, rfl⟩ := hx
        obtain ⟨e, rfl⟩ := hy
        exact ⟨d + e, mon_add d e⟩
    refine Submodule.span_le.mpr (fun x hx => ?_) hmem
    obtain ⟨d, rfl⟩ := key x hx
    exact Submodule.subset_span ⟨d, rfl⟩
  let S : (T →₀ ℕ) → Prop := fun d => wd d = l
  let Mn : Set (T →₀ ℕ) := {d | Minimal S d}
  have hMn : Mn.Finite := (setOfPred_minimal_antichain S).finite_of_wellQuasiOrdered wellQuasiOrdered_le
  refine ⟨mon '' Mn, hMn.image mon, ?_, ?_⟩
  · rintro _ ⟨d, hd, rfl⟩
    have h := mon_wt d
    rw [show wd d = l from hd.prop] at h
    exact ⟨mon_mem d, h⟩
  intro a ha hal
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp (span_mon a ha)
  have term : ∀ d, wd d = l → ∀ r : k, r • mon d ∈ Submodule.span (Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates.weightZeroSubalgebra F.embedding o.localAlgebra) (mon '' Mn) := by
    intro d hd r
    obtain ⟨γ, hγd, hγ⟩ := exists_minimal_le_of_wellFoundedLT S d hd
    obtain ⟨e, rfl⟩ : ∃ e, d = γ + e := ⟨d - γ, (add_tsub_cancel_of_le hγd).symm⟩
    have he : wd e = 0 := by
      have h1 := wd_add γ e
      have h2 : wd γ = l := hγ.prop
      rw [hd, h2] at h1
      omega
    have he' := mon_wt e
    rw [he] at he'
    have hW : r • mon e ∈ Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates.weightZeroSubalgebra F.embedding o.localAlgebra :=
      Subalgebra.smul_mem _ (mem_invariants_of_weight_zero o (chart_le o (mon_mem e)) he') r
    have heq : r • mon (γ + e) = (⟨r • mon e, hW⟩ : Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates.weightZeroSubalgebra F.embedding o.localAlgebra) • mon γ := by
      rw [mon_add, Subalgebra.smul_def, smul_eq_mul]
      show r • (mon γ * mon e) = (r • mon e) * mon γ
      rw [← mul_smul_comm, mul_comm]
    rw [heq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨γ, hγ, rfl⟩)
  let P := ∑ d ∈ c.support.filter (fun d => wd d = l), c d • mon d
  let Q := ∑ d ∈ c.support.filter (fun d => ¬ wd d = l), c d • mon d
  have hPQ : a = P + Q := by
    rw [← hc, Finsupp.sum]
    exact (Finset.sum_filter_add_sum_filter_not c.support (fun d => wd d = l) _).symm
  have hmemd : ∀ d, c d • mon d ∈ F.grading.pc (fun _ => wd d) := fun d =>
    Submodule.smul_mem _ _ ((F.mem_grading_iff _ _).mpr (mon_wt d))
  have hQ1 : Q ∈ F.grading.pc (fun _ => l) := by
    have ha' : a ∈ F.grading.pc (fun _ => l) := (F.mem_grading_iff _ _).mpr hal
    have hP : P ∈ F.grading.pc (fun _ => l) := Submodule.sum_mem _ fun d hd => by
      have h := hmemd d
      rwa [(Finset.mem_filter.mp hd).2] at h
    have hQ : Q = a - P := by rw [hPQ]; ring
    rw [hQ]
    exact Submodule.sub_mem _ ha' hP
  have hQ2 : Q ∈ ⨆ (v : Fin 1 → ℤ) (_ : v ≠ fun _ => l), F.grading.pc v :=
    Submodule.sum_mem _ fun d hd => by
      have hne : (fun _ : Fin 1 => wd d) ≠ fun _ => l := fun h => (Finset.mem_filter.mp hd).2 (congrFun h 0)
      exact Submodule.mem_iSup_of_mem (fun _ => wd d) (Submodule.mem_iSup_of_mem hne (hmemd d))
  have hQ0 : Q = 0 := Submodule.disjoint_def.mp (F.grading.indep (fun _ => l)) Q hQ1 hQ2
  rw [hPQ, hQ0, add_zero]
  exact Submodule.sum_mem _ fun d hd => term d (Finset.mem_filter.mp hd).2 (c d)

theorem weight_space_fg (l : ℤ) : (Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates.weightSubmodule F.embedding F.gradingElement o.localAlgebra l).FG := by
  classical
  obtain ⟨G, hGfin, hGmem, hspan⟩ := exists_finite_weight_generators o l
  refine ⟨hGfin.toFinset, ?_⟩
  rw [Set.Finite.coe_toFinset]
  apply le_antisymm
  · rw [Submodule.span_le]
    intro g hg
    exact ⟨chart_le o (hGmem g hg).1, (hGmem g hg).2⟩
  · intro x hx
    obtain ⟨hxA, hxw⟩ := hx
    obtain ⟨g, hg, a, ha, haw, rfl⟩ := o.exists_eq_unit_mul_of_hasWeight hxA hxw
    obtain ⟨hgR, -⟩ := hg
    have hgW : F.embedding g ∈ Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates.weightZeroSubalgebra F.embedding o.localAlgebra := embedding_mem_invariants o hgR
    exact Submodule.smul_mem _ (⟨F.embedding g, hgW⟩ : Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates.weightZeroSubalgebra F.embedding o.localAlgebra) (hspan a ha haw)

end

section
variable {o : OrbitPoint F Wd R0} (cd : OrbitChartData F Wd R0 o)

def positiveExponents : Set (Fin cd.numCoords → ℤ) := {m | ∀ j : Fin cd.numCoords, (j : ℕ) < cd.numNonunitCoords → 0 ≤ m j}

def chartWeight (m : Fin cd.numCoords → ℤ) : ℤ := ∑ j, cd.weights j * m j

theorem chartWeight_add (m m' : Fin cd.numCoords → ℤ) : chartWeight cd (m + m') = chartWeight cd m + chartWeight cd m' := by
  simp only [chartWeight, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem chartWeight_neg (m : Fin cd.numCoords → ℤ) : chartWeight cd (-m) = - chartWeight cd m := by
  simp only [chartWeight, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]

theorem chartWeight_single (j : Fin cd.numCoords) : chartWeight cd (Pi.single j 1) = cd.weights j := by
  simp only [chartWeight]
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb
    simp [Pi.single_eq_of_ne hb]
  · intro h
    exact absurd (Finset.mem_univ j) h

theorem unit_monomial_weight (m : Fin cd.numCoords → ℤ) : Desingularization.SemistableReduction.BallFamilies.HasMuWeight F.embedding F.gradingElement (chartWeight cd m) (generatorMonomial cd.coordGenerators m : L) := by
  have hμ : F.gradingElement ≠ 0 := fun h => F.transcendental (h ▸ isAlgebraic_zero)
  rw [unit_monomial_coe]
  unfold chartWeight
  have key : ∀ s : Finset (Fin cd.numCoords),
      Desingularization.SemistableReduction.BallFamilies.HasMuWeight F.embedding F.gradingElement
        (∑ j ∈ s, cd.weights j * m j) (∏ j ∈ s, (cd.coordGenerators j : L) ^ m j) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using hasMuWeight_one F.embedding (μ := F.gradingElement)
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha]
      refine hasMuWeight_mul F.embedding hμ ?_ ih
      have h := hasMuWeight_zpow F.embedding hμ (cd.hasWeight_coordGenerators a) (m a)
      rwa [mul_comm (m a)] at h
  exact key Finset.univ

theorem unit_monomial_mem (m : Fin cd.numCoords → ℤ) (hm : m ∈ positiveExponents cd) : (generatorMonomial cd.coordGenerators m : L) ∈ o.localAlgebra := by
  have hm' : ∀ j : Fin cd.numCoords, (j : ℕ) < cd.numNonunitCoords → 0 ≤ m j := hm
  rw [unit_monomial_coe]
  refine Subalgebra.prod_mem _ (fun j _ => ?_)
  by_cases hj : (j : ℕ) < cd.numNonunitCoords
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (hm' j hj)
    rw [hn, zpow_natCast]
    exact pow_mem (cd.coordGenerators_mem j) n
  · exact (isUnit_zpow (cd.isUnitIn_coordGenerators j (not_lt.mp hj)) (m j)).1

def chartSpanAtWeight (l : ℤ) : Submodule (Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates.weightZeroSubalgebra F.embedding o.localAlgebra) L :=
  Submodule.span (Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates.weightZeroSubalgebra F.embedding o.localAlgebra) {x | ∃ m ∈ positiveExponents cd, chartWeight cd m = l ∧ x = (generatorMonomial cd.coordGenerators m : L)}

theorem chart_exponents_eq : cd.chart.exponentCone = positiveExponents cd := rfl
theorem chartWeight_eq (m : Fin cd.numCoords → ℤ) : cd.chart.weight m = chartWeight cd m := rfl

end
end Desingularization.WeakFactorization.WallCharts.FromData
