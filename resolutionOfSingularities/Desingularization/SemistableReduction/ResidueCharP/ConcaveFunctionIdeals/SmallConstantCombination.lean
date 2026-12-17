import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.LogCoordDescent
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.LevelFieldLinearIndependence
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.SeminormPointLocalization
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals

theorem exists_adaptedBasis_of_integersSplitOverLevelIntegers (hS : IntegersSplitOverLevelIntegers.{u}) {kk : Type u} [Field kk] (g : RankOneBase kk) (L : DiscreteSubfield g) (n : ℕ) (c : Fin n → g.Eb) (hc : ∀ i, g.vE (c i) ≤ 1) :
    ∃ (m : ℕ) (e : Fin (m + 1) → g.Eb) (a : Fin n → Fin (m + 1) → g.Eb), e 0 = 1 ∧ (∀ j, g.vE (e j) ≤ 1) ∧
      LinearIndepOverLevelField L e ∧ (∀ i j, a i j ∈ L.E ∧ g.vE (a i j) ≤ 1) ∧ (∀ i, c i = ∑ j, a i j * e j) ∧
      (∀ j : Fin m, g.vE (e j.succ) < 1) ∧ ∀ i, g.vE (c i) < 1 → g.vE (a i 0) < 1 := by
  obtain ⟨m, e, a, he0, he, hE, ha, hca⟩ := hS kk g L n c hc
  choose l hl0 hl using fun j : Fin m => g.full (e j.succ) (he j.succ)
  have hlE : ∀ j, l j ∈ L.E := fun j => L.le (hl0 j)
  have hl1 : ∀ j, g.vE (l j) ≤ 1 := fun j => by
    have : l j = e j.succ - (e j.succ - l j) := by ring
    rw [this]; exact g.vE.map_sub_le (he j.succ) (hl j).le
  let e' : Fin (m + 1) → g.Eb := Fin.cons 1 (fun j => e j.succ - l j)
  let a' : Fin n → Fin (m + 1) → g.Eb := fun i =>
    Fin.cons (a i 0 + ∑ j : Fin m, a i j.succ * l j) (fun j => a i j.succ)
  have hsum : ∀ i, c i = ∑ j, a' i j * e' j := by
    intro i
    rw [hca i, Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [e', a', Fin.cons_zero, Fin.cons_succ, he0, mul_one, mul_sub, Finset.sum_sub_distrib]
    ring
  have ha0 : ∀ i, a' i 0 ∈ L.E ∧ g.vE (a' i 0) ≤ 1 := by
    intro i
    simp only [a', Fin.cons_zero]
    refine ⟨add_mem (ha i 0).1 (sum_mem fun j _ => mul_mem (ha i j.succ).1 (hlE j)), ?_⟩
    refine g.vE.map_add_le (ha i 0).2 (g.vE.map_sum_le fun j _ => ?_)
    rw [map_mul]; exact mul_le_one' (ha i j.succ).2 (hl1 j)
  refine ⟨m, e', a', rfl, ?_, ?_, ?_, hsum, fun j => by simpa [e'] using hl j, ?_⟩
  · exact Fin.cases (by simp [e']) (fun j => by simpa [e'] using (hl j).le)
  · intro b hb hb0
    rw [Fin.sum_univ_succ] at hb0
    simp only [e', Fin.cons_zero, Fin.cons_succ, mul_one] at hb0
    have h1 : ∀ j, (Fin.cons (b 0 - ∑ j : Fin m, b j.succ * l j) (fun j => b j.succ) : Fin (m + 1) → g.Eb) j ∈ L.E :=
      Fin.cases (by simpa using sub_mem (hb 0) (sum_mem fun j _ => mul_mem (hb j.succ) (hlE j))) (fun j => by simpa using hb j.succ)
    have h2 : ∑ j, (Fin.cons (b 0 - ∑ j : Fin m, b j.succ * l j) (fun j => b j.succ) : Fin (m + 1) → g.Eb) j * e j = 0 := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, he0, mul_one]
      rw [← hb0]; simp only [mul_sub, Finset.sum_sub_distrib]; ring
    have key := hE _ h1 h2
    have hs : ∀ j : Fin m, b j.succ = 0 := fun j => by simpa using key j.succ
    have h0 := key 0
    simp only [Fin.cons_zero, hs, zero_mul, Finset.sum_const_zero, sub_zero] at h0
    exact Fin.cases h0 hs
  · exact fun i => Fin.cases (ha0 i) (fun j => by simpa [a'] using ha i j.succ)
  · intro i hi
    have h : a' i 0 = c i + -∑ j : Fin m, a' i j.succ * e' j.succ := by
      rw [hsum i, Fin.sum_univ_succ]; simp [e']
    rw [h]
    refine g.vE.map_add_lt hi ?_
    rw [Valuation.map_neg]
    refine g.vE.map_sum_lt one_ne_zero fun j _ => ?_
    rw [map_mul]
    simp only [a', e', Fin.cons_succ]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (ha i j.succ).2) (hl j)

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem exists_subfield_coeffs_of_inclusion_eq_sum (hS : IntegersSplitOverLevelIntegers.{u}) (hD : LinearIndepOverFieldFormOfLevelField.{u}) (L : FunctionFieldForm g K) {n : ℕ} (c : Fin n → g.Eb)
    (hc : ∀ p, g.vE (c p) ≤ 1) (u : Fin n → L.FormField) (y : L.FormField)
    (h : L.incl y = ∑ p, algebraMap g.Eb K (c p) * L.incl (u p)) :
    ∃ b : Fin n → L.E, (∀ p, L.valuation (b p) ≤ 1) ∧ (∀ p, g.vE (c p) < 1 → L.valuation (b p) < 1) ∧
      y = ∑ p, algebraMap L.E L.FormField (b p) * u p := by
  obtain ⟨m', e, a, he0, heb, hind, haE, hca, _, hlt⟩ := exists_adaptedBasis_of_integersSplitOverLevelIntegers hS g L.toDiscreteSubfieldOver n c hc
  let a' : Fin n → Fin (m' + 1) → L.FormField := fun i j => algebraMap L.E L.FormField ⟨a i j, (haE i j).1⟩
  have ha' : ∀ i j, L.incl (a' i j) = algebraMap g.Eb K (a i j) := fun i j => L.compat _
  set z : Fin (m' + 1) → L.FormField := fun j => ∑ i, a' i j * u i with hz'
  have hz : ∀ j, L.incl (z j) = ∑ i, algebraMap g.Eb K (a i j) * L.incl (u i) := by
    intro j; simp only [hz', map_sum, map_mul, ha']
  have hy' : L.incl y = ∑ j, algebraMap g.Eb K (e j) * L.incl (z j) := by
    rw [h]
    simp only [hz, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hca i, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul]; ring
  have hrel : ∑ j, algebraMap g.Eb K (e j) * L.incl (z j - if j = 0 then y else 0) = 0 := by
    have h2 : ∀ j, algebraMap g.Eb K (e j) * L.incl (if j = 0 then y else 0) = if j = 0 then L.incl y else 0 := by
      intro j
      split_ifs with h
      · subst h; rw [he0, map_one, one_mul]
      · rw [map_zero, mul_zero]
    simp only [map_sub, mul_sub, Finset.sum_sub_distrib, ← hy']
    rw [Finset.sum_congr rfl (fun j _ => h2 j), Finset.sum_ite_eq']
    simp
  have h3 := hD kk g K L (m' + 1) e _ hind hrel 0
  simp only [if_true, sub_eq_zero] at h3
  exact ⟨fun i => ⟨a i 0, (haE i 0).1⟩, fun i => (haE i 0).2, fun p hp => hlt p hp, by rw [← h3]⟩

variable (L : FunctionFieldForm g K) (S : Subalgebra L.valuation.integer L.FormField)

theorem inclusion_mem_extendSubalgebra {s : L.FormField} (hs : s ∈ S) : L.incl s ∈ L.baseChangeSubalgebra S := Algebra.subset_adjoin ⟨s, hs, rfl⟩

theorem algebraMap_mem_extendSubalgebra {c : g.Eb} (hc : g.vE c ≤ 1) : algebraMap g.Eb K c ∈ L.baseChangeSubalgebra S :=
  (L.baseChangeSubalgebra S).algebraMap_mem (⟨c, hc⟩ : g.vE.integer)

theorem algebraMap_subfield_mem_of_valuation_le_one (c : L.E) (hc : L.valuation c ≤ 1) : algebraMap L.E L.FormField c ∈ S :=
  S.algebraMap_mem (⟨c, hc⟩ : L.valuation.integer)

theorem exists_sum_of_mem_baseChangeSubalgebra_of_residueField_eq {x : K} (hx : x ∈ L.baseChangeSubalgebra S) :
    ∃ (n : ℕ) (c : Fin n → g.Eb) (s : Fin n → L.FormField), (∀ i, g.vE (c i) ≤ 1) ∧ (∀ i, s i ∈ S) ∧
      x = ∑ i, algebraMap g.Eb K (c i) * L.incl (s i) := by
  have hspan : x ∈ Submodule.span g.vE.integer (L.incl '' (S : Set L.FormField)) := by
    induction hx using Algebra.adjoin_induction with
    | mem x hx => exact Submodule.subset_span hx
    | algebraMap r =>
      have : algebraMap g.vE.integer K r = r • L.incl 1 := by rw [map_one, Algebra.smul_def, mul_one]
      rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, S.one_mem, rfl⟩)
    | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
    | mul x y _ _ hx hy =>
      have := Submodule.mul_mem_mul hx hy
      rw [Submodule.span_mul_span] at this
      refine Submodule.span_mono ?_ this
      rintro _ ⟨a, ⟨s, hs, rfl⟩, b, ⟨t, ht, rfl⟩, rfl⟩
      exact ⟨s * t, S.mul_mem hs ht, map_mul _ _ _⟩
  obtain ⟨n, f, h, rfl⟩ := Submodule.mem_span_set'.1 hspan
  refine ⟨n, fun i => (f i : g.Eb), fun i => (h i).2.choose, fun i => (f i).2,
    fun i => (h i).2.choose_spec.1, ?_⟩
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.smul_def, (h i).2.choose_spec.2]; rfl

theorem exists_add_sum_small_of_mem_baseChangeSubalgebra_of_residueField_eq {x : K} (hx : x ∈ L.baseChangeSubalgebra S) :
    ∃ s ∈ S, ∃ (n : ℕ) (c : Fin n → g.Eb) (t : Fin n → L.FormField), (∀ i, g.vE (c i) < 1) ∧ (∀ i, t i ∈ S) ∧
      x = L.incl s + ∑ i, algebraMap g.Eb K (c i) * L.incl (t i) := by
  obtain ⟨n, c, t, hc, ht, rfl⟩ := exists_sum_of_mem_baseChangeSubalgebra_of_residueField_eq L S hx
  choose r hr0 hr using fun i => g.full (c i) (hc i)
  have hr1 : ∀ i, g.vE (r i) ≤ 1 := fun i => by
    have : r i = c i - (c i - r i) := by ring
    rw [this]; exact g.vE.map_sub_le (hc i) (hr i).le
  refine ⟨∑ i, algebraMap L.E L.FormField ⟨r i, L.le (hr0 i)⟩ * t i,
    Subalgebra.sum_mem _ fun i _ => S.mul_mem (algebraMap_subfield_mem_of_valuation_le_one L S _ (hr1 i)) (ht i),
    n, fun i => c i - r i, t, hr, ht, ?_⟩
  simp only [map_sum, map_mul, L.compat, map_sub, sub_mul, Finset.sum_sub_distrib]
  abel

def IsSmallConstantCombination (w : K) : Prop :=
  ∃ (n : ℕ) (d : Fin n → g.Eb) (u : Fin n → L.FormField), (∀ l, g.vE (d l) < 1) ∧ (∀ l, u l ∈ S) ∧
    w = ∑ l, algebraMap g.Eb K (d l) * L.incl (u l)

theorem isSmallCoeffSum_zero : IsSmallConstantCombination L S 0 :=
  ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, by simp⟩

theorem isSmallCoeffSum_add {x y : K} (hx : IsSmallConstantCombination L S x) (hy : IsSmallConstantCombination L S y) : IsSmallConstantCombination L S (x + y) := by
  obtain ⟨n, c, t, h1, h2, rfl⟩ := hx
  obtain ⟨n', c', t', h1', h2', rfl⟩ := hy
  refine ⟨n + n', Fin.append c c', Fin.append t t', fun i => ?_, fun i => ?_, ?_⟩
  · induction i using Fin.addCases with
    | left i => simpa using h1 i
    | right i => simpa using h1' i
  · induction i using Fin.addCases with
    | left i => simpa using h2 i
    | right i => simpa using h2' i
  · rw [Fin.sum_univ_add]; simp

theorem isSmallCoeffSum_sum {N : ℕ} (f : Fin N → K) (hf : ∀ i, IsSmallConstantCombination L S (f i)) : IsSmallConstantCombination L S (∑ i, f i) :=
  Finset.sum_induction f (IsSmallConstantCombination L S) (fun _ _ ha hb => isSmallCoeffSum_add L S ha hb) (isSmallCoeffSum_zero L S) fun i _ => hf i

theorem isSmallCoeffSum_mul {w a : K} (hw : IsSmallConstantCombination L S w) (ha : a ∈ L.baseChangeSubalgebra S) : IsSmallConstantCombination L S (a * w) := by
  obtain ⟨n, c, s, hc, hs, rfl⟩ := exists_sum_of_mem_baseChangeSubalgebra_of_residueField_eq L S ha
  rw [Finset.sum_mul]
  refine isSmallCoeffSum_sum L S _ fun j => ?_
  obtain ⟨m, d, t, h1, h2, rfl⟩ := hw
  refine ⟨m, fun i => c j * d i, fun i => s j * t i, fun i => ?_, fun i => S.mul_mem (hs j) (h2 i), ?_⟩
  · rw [map_mul]; exact (mul_le_of_le_one_left' (hc j)).trans_lt (h1 i)
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [map_mul]; ring

theorem isSmallCoeffSum_neg {w : K} (hw : IsSmallConstantCombination L S w) : IsSmallConstantCombination L S (-w) := by
  have := isSmallCoeffSum_mul L S hw (Subalgebra.neg_mem _ (Subalgebra.one_mem (L.baseChangeSubalgebra S)))
  simpa using this

def IsIdealAddSmallCombination (I' : Set L.FormField) (z : K) : Prop := ∃ i ∈ I', ∃ w, IsSmallConstantCombination L S w ∧ z = L.incl i + w

variable {S} {I' : Set L.FormField}

theorem isIdealCombination_mul (hIS : I' ⊆ S) (hImul : ∀ s ∈ S, ∀ i ∈ I', s * i ∈ I') {z a : K} (hz : IsIdealAddSmallCombination L S I' z)
    (ha : a ∈ L.baseChangeSubalgebra S) : IsIdealAddSmallCombination L S I' (a * z) := by
  obtain ⟨i, hi, w, hw, rfl⟩ := hz
  have hw' := isSmallCoeffSum_mul L S hw ha
  obtain ⟨s, hs, n, c, t, hc, ht, rfl⟩ := exists_add_sum_small_of_mem_baseChangeSubalgebra_of_residueField_eq L S ha
  refine ⟨s * i, hImul s hs i hi, _, isSmallCoeffSum_add L S ⟨n, c, fun l => t l * i, hc, fun l => S.mul_mem (ht l) (hIS hi), rfl⟩ hw', ?_⟩
  have hA : ∑ l, algebraMap g.Eb K (c l) * L.incl (t l * i) =
      (∑ l, algebraMap g.Eb K (c l) * L.incl (t l)) * L.incl i := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun l _ => by rw [map_mul]; ring
  rw [hA, map_mul]; ring

theorem isIdealCombination_of_mem_span (hIS : I' ⊆ S) (hI0 : (0 : L.FormField) ∈ I') (hIadd : ∀ i ∈ I', ∀ j ∈ I', i + j ∈ I')
    (hImul : ∀ s ∈ S, ∀ i ∈ I', s * i ∈ I') {z : K}
    (hz : z ∈ Submodule.span (L.baseChangeSubalgebra S) (L.incl '' I' ∪ {x | ∃ c : g.Eb, g.vE c < 1 ∧ x = algebraMap g.Eb K c})) :
    IsIdealAddSmallCombination L S I' z := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨i, hi, rfl⟩ | ⟨c, hc, rfl⟩
    · exact ⟨i, hi, 0, isSmallCoeffSum_zero L S, by simp⟩
    · exact ⟨0, hI0, _, ⟨1, fun _ => c, fun _ => 1, fun _ => hc, fun _ => S.one_mem, rfl⟩, by simp⟩
  | zero => exact ⟨0, hI0, 0, isSmallCoeffSum_zero L S, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨i, hi, w, hw, rfl⟩ := hx
    obtain ⟨j, hj, w', hw', rfl⟩ := hy
    exact ⟨i + j, hIadd i hi j hj, w + w', isSmallCoeffSum_add L S hw hw', by rw [map_add]; ring⟩
  | smul a x _ hx => rw [Subalgebra.smul_def]; exact isIdealCombination_mul L hIS hImul hx a.2

theorem mem_of_isIdealCombination_inclusion (hS : IntegersSplitOverLevelIntegers.{u}) (hD : LinearIndepOverFieldFormOfLevelField.{u}) (hI0 : (0 : L.FormField) ∈ I') (hIadd : ∀ i ∈ I', ∀ j ∈ I', i + j ∈ I')
    (hImul : ∀ s ∈ S, ∀ i ∈ I', s * i ∈ I') (hpi : L.uniformizerForm ∈ I') {x : L.FormField}
    (hx : IsIdealAddSmallCombination L S I' (L.incl x)) : x ∈ I' := by
  obtain ⟨i, hi, w, ⟨n, d, u, hd, hu, rfl⟩, h⟩ := hx
  have h' : L.incl (x - i) = ∑ l, algebraMap g.Eb K (d l) * L.incl (u l) := by rw [map_sub, h]; ring
  obtain ⟨b, _, hbpi, hxb⟩ := exists_subfield_coeffs_of_inclusion_eq_sum hS hD L d (fun l => (hd l).le) u (x - i) h'
  have hx' : x = i + ∑ p, algebraMap L.E L.FormField (b p) * u p := by rw [← hxb]; ring
  rw [hx']
  refine hIadd _ hi _ ?_
  have hIsum : ∀ {N : ℕ} (f : Fin N → L.FormField), (∀ i, f i ∈ I') → ∑ i, f i ∈ I' := fun f hf =>
    Finset.sum_induction f (· ∈ I') (fun a b ha hb => hIadd a ha b hb) hI0 fun i _ => hf i
  refine hIsum _ fun p => ?_
  obtain ⟨t, htE, ht1, hat⟩ := L.unif (b p : g.Eb) (b p).2 (hbpi p (hd p))
  have hbe : b p = L.subfieldUniformizer * ⟨t, htE⟩ := Subtype.ext hat
  rw [hbe, map_mul, show algebraMap L.E L.FormField L.subfieldUniformizer * algebraMap L.E L.FormField ⟨t, htE⟩ * u p = (algebraMap L.E L.FormField ⟨t, htE⟩ * u p) * L.uniformizerForm from by
    unfold FunctionFieldFormOver.uniformizerForm; ring]
  exact hImul _ (S.mul_mem (algebraMap_subfield_mem_of_valuation_le_one L S _ ht1) (hu p)) _ hpi

end
end Desingularization.SemistableReduction.LevelIdeals
