import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.RationalCones.LevelSpanDescent
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.QuotientByUniformizerPower
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.LinearIndepDecomposition
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]
variable (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (S : Subalgebra kk L.formField)

def _root_.Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm.IsSmallCombination (w : K) : Prop :=
  ∃ (n : ℕ) (d : Fin n → g.Eb) (u : Fin n → L.formField), (∀ l, g.vE (d l) < 1) ∧ (∀ l, u l ∈ S) ∧
    w = ∑ l, algebraMap g.Eb K (d l) * L.incl (u l)

theorem _root_.Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm.isSmallCombination_zero : L.IsSmallCombination S 0 :=
  ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, by simp⟩

theorem _root_.Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm.isSmallCombination_add {x y : K} (hx : L.IsSmallCombination S x) (hy : L.IsSmallCombination S y) : L.IsSmallCombination S (x + y) := by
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

theorem _root_.Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm.isSmallCombination_sum {N : ℕ} (f : Fin N → K) (hf : ∀ i, L.IsSmallCombination S (f i)) : L.IsSmallCombination S (∑ i, f i) :=
  Finset.sum_induction f (L.IsSmallCombination S) (fun _ _ ha hb => L.isSmallCombination_add S ha hb) (L.isSmallCombination_zero S) fun i _ => hf i

theorem _root_.Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm.isSmallCombination_mul {w a : K} (hw : L.IsSmallCombination S w) (ha : a ∈ L.baseChangeSubalgebra S) : L.IsSmallCombination S (a * w) := by
  obtain ⟨n, c, s, hc, hs, rfl⟩ := L.exists_eq_sum_of_mem_baseChangeSubalgebra S ha
  rw [Finset.sum_mul]
  refine L.isSmallCombination_sum S _ fun j => ?_
  obtain ⟨m, d, t, h1, h2, rfl⟩ := hw
  refine ⟨m, fun i => c j * d i, fun i => s j * t i, fun i => ?_, fun i => S.mul_mem (hs j) (h2 i), ?_⟩
  · rw [map_mul]; exact (mul_le_of_le_one_left' (hc j)).trans_lt (h1 i)
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [map_mul]; ring

def _root_.Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm.IsMemAddSmallCombination (I' : Set L.formField) (z : K) : Prop := ∃ i ∈ I', ∃ w, L.IsSmallCombination S w ∧ z = L.incl i + w

variable {S} {I' : Set L.formField}

theorem _root_.Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm.isMemAddSmallCombination_mul (hIS : I' ⊆ S) (hImul : ∀ s ∈ S, ∀ i ∈ I', s * i ∈ I') {z a : K} (hz : L.IsMemAddSmallCombination S I' z)
    (ha : a ∈ L.baseChangeSubalgebra S) : L.IsMemAddSmallCombination S I' (a * z) := by
  obtain ⟨i, hi, w, hw, rfl⟩ := hz
  have hw' := L.isSmallCombination_mul S hw ha
  obtain ⟨s, hs, n, c, t, hc, ht, rfl⟩ := L.exists_eq_add_sum_of_mem_baseChangeSubalgebra S ha
  refine ⟨s * i, hImul s hs i hi, _, L.isSmallCombination_add S ⟨n, c, fun l => t l * i, hc, fun l => S.mul_mem (ht l) (hIS hi), rfl⟩ hw', ?_⟩
  have hA : ∑ l, algebraMap g.Eb K (c l) * L.incl (t l * i) =
      (∑ l, algebraMap g.Eb K (c l) * L.incl (t l)) * L.incl i := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun l _ => by rw [map_mul]; ring
  rw [hA, map_mul]; ring

theorem _root_.Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm.isMemAddSmallCombination_of_mem_span (hIS : I' ⊆ S) (hI0 : (0 : L.formField) ∈ I') (hIadd : ∀ i ∈ I', ∀ j ∈ I', i + j ∈ I')
    (hImul : ∀ s ∈ S, ∀ i ∈ I', s * i ∈ I') {z : K}
    (hz : z ∈ Submodule.span (L.baseChangeSubalgebra S) (L.incl '' I' ∪ {x | ∃ c : g.Eb, g.vE c < 1 ∧ x = algebraMap g.Eb K c})) :
    L.IsMemAddSmallCombination S I' z := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨i, hi, rfl⟩ | ⟨c, hc, rfl⟩
    · exact ⟨i, hi, 0, L.isSmallCombination_zero S, by simp⟩
    · exact ⟨0, hI0, _, ⟨1, fun _ => c, fun _ => 1, fun _ => hc, fun _ => S.one_mem, rfl⟩, by simp⟩
  | zero => exact ⟨0, hI0, 0, L.isSmallCombination_zero S, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨i, hi, w, hw, rfl⟩ := hx
    obtain ⟨j, hj, w', hw', rfl⟩ := hy
    exact ⟨i + j, hIadd i hi j hj, w + w', L.isSmallCombination_add S hw hw', by rw [map_add]; ring⟩
  | smul a x _ hx => rw [Subalgebra.smul_def]; exact L.isMemAddSmallCombination_mul hIS hImul hx a.2

theorem _root_.Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm.mem_of_isMemAddSmallCombination_embedding (hI0 : (0 : L.formField) ∈ I') (hIadd : ∀ i ∈ I', ∀ j ∈ I', i + j ∈ I')
    (hImul : ∀ s ∈ S, ∀ i ∈ I', s * i ∈ I') (hpi : L.formUniformizer ∈ I') (hO : L.subfieldIntegers ⊆ S) {x : L.formField}
    (hx : L.IsMemAddSmallCombination S I' (L.incl x)) : x ∈ I' := by
  obtain ⟨i, hi, w, ⟨n, d, u, hd, hu, rfl⟩, h⟩ := hx
  have h' : L.incl (x - i) = ∑ l, algebraMap g.Eb K (d l) * L.incl (u l) := by rw [map_sub, h]; ring
  obtain ⟨b, _, hbpi, hxb⟩ := Desingularization.SemistableReduction.LevelSubrings.exists_subfieldIntegers_coeffs_of_eq_sum L d (fun l => (hd l).le) u (x - i) h'
  have hx' : x = i + ∑ p, b p * u p := by rw [← hxb]; ring
  rw [hx']
  refine hIadd _ hi _ ?_
  have hIsum : ∀ {N : ℕ} (f : Fin N → L.formField), (∀ i, f i ∈ I') → ∑ i, f i ∈ I' := fun f hf =>
    Finset.sum_induction f (· ∈ I') (fun a b ha hb => hIadd a ha b hb) hI0 fun i _ => hf i
  refine hIsum _ fun p => ?_
  obtain ⟨b', hb', hbe⟩ := hbpi p (hd p)
  rw [hbe, show L.formUniformizer * b' * u p = (b' * u p) * L.formUniformizer by ring]
  exact hImul _ (S.mul_mem (hO hb') (hu p)) _ hpi

end

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem _root_.Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm.mem_span_baseChangeSubalgebra_of_mem_span (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) (hV : Desingularization.SemistableReduction.LevelSubrings.IsVertical g R) (hP : Desingularization.SemistableReduction.LevelSubrings.IsPointDefinedOver L R) (G : Set K)
    (hG : G ⊆ L.baseChangeSubalgebra (L.comapSubalgebra R)) (hpiG : algebraMap g.Eb K L.ϖ ∈ G) {z : K} (hz : z ∈ L.baseChangeSubalgebra (L.comapSubalgebra R))
    (hzR : z ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R G) : z ∈ Submodule.span (L.baseChangeSubalgebra (L.comapSubalgebra R)) G := by
  have hK := Desingularization.SemistableReduction.LevelSubrings.quotientPowUniformizerBaseChange kk g K L R hV hP 1
  have hle : ∀ x ∈ L.baseChangeSubalgebra (L.comapSubalgebra R), x ∈ R := fun x hx => by rw [hP]; exact L.mem_baseChangeLocalization_of_mem _ hx
  have hsub : ∀ z ∈ Submodule.span R G, z ∈ R := fun z hz => by
    induction hz using Submodule.span_induction with
    | mem x hx => exact hle x (hG hx)
    | zero => exact R.zero_mem
    | add x y _ _ hx hy => exact R.add_mem hx hy
    | smul a x _ hx => rw [Subalgebra.smul_def]; exact R.mul_mem a.2 hx
  have hmulS : ∀ t ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R {algebraMap g.Eb K (L.ϖ ^ 1)}, ∀ s ∈ R,
      s * t ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R {algebraMap g.Eb K (L.ϖ ^ 1)} := fun t ht s hs => by
    have := Submodule.smul_mem (Submodule.span R {algebraMap g.Eb K (L.ϖ ^ 1)}) (⟨s, hs⟩ : R) ht
    rwa [Subalgebra.smul_def] at this
  have main : ∀ z ∈ Submodule.span R G, ∃ y ∈ Submodule.span (L.baseChangeSubalgebra (L.comapSubalgebra R)) G,
      z - y ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R {algebraMap g.Eb K (L.ϖ ^ 1)} := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem x hx => exact ⟨x, Submodule.subset_span hx, by rw [sub_self]; exact Submodule.zero_mem _⟩
    | zero => exact ⟨0, Submodule.zero_mem _, by rw [sub_self]; exact Submodule.zero_mem _⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha, ha'⟩ := hx
      obtain ⟨b, hb, hb'⟩ := hy
      refine ⟨a + b, Submodule.add_mem _ ha hb, ?_⟩
      rw [show x + y - (a + b) = (x - a) + (y - b) by ring]
      exact Submodule.add_mem _ ha' hb'
    | smul r x hxs hx =>
      obtain ⟨a, ha, ha'⟩ := hx
      obtain ⟨yr, hyr, hr'⟩ := hK.1 r r.2
      refine ⟨yr * a, ?_, ?_⟩
      · have := Submodule.smul_mem _ (⟨yr, hyr⟩ : L.baseChangeSubalgebra (L.comapSubalgebra R)) ha
        rwa [Subalgebra.smul_def] at this
      · change (r : K) * x - yr * a ∈ _
        rw [show (r : K) * x - yr * a = x * (r - yr) + yr * (x - a) by ring]
        exact Submodule.add_mem _ (hmulS _ hr' _ (hsub x hxs)) (hmulS _ ha' _ (hle _ hyr))
  have hspA : ∀ y ∈ Submodule.span (L.baseChangeSubalgebra (L.comapSubalgebra R)) G, y ∈ L.baseChangeSubalgebra (L.comapSubalgebra R) := fun y hy => by
    induction hy using Submodule.span_induction with
    | mem x hx => exact hG hx
    | zero => exact Subalgebra.zero_mem _
    | add x y _ _ hx hy => exact Subalgebra.add_mem _ hx hy
    | smul a x _ hx => rw [Subalgebra.smul_def]; exact Subalgebra.mul_mem _ a.2 hx
  obtain ⟨y, hy, hzy⟩ := main z hzR
  have hyA := hspA y hy
  have h2 := hK.2 (z - y) (Subalgebra.sub_mem _ hz hyA) hzy
  have h3 : z - y ∈ Submodule.span (L.baseChangeSubalgebra (L.comapSubalgebra R)) G :=
    Submodule.span_mono (Set.singleton_subset_iff.2 (by rw [pow_one]; exact hpiG)) h2
  rw [show z = (z - y) + y by ring]
  exact Submodule.add_mem _ h3 hy

theorem mem_of_embedding_mem_span_image_union_small (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) (hV : Desingularization.SemistableReduction.LevelSubrings.IsVertical g R) (hP : Desingularization.SemistableReduction.LevelSubrings.IsPointDefinedOver L R) (I' : Set L.formField)
    (hIS : I' ⊆ L.comapSubalgebra R) (hI0 : (0 : L.formField) ∈ I') (hIadd : ∀ i ∈ I', ∀ j ∈ I', i + j ∈ I')
    (hImul : ∀ s ∈ L.comapSubalgebra R, ∀ i ∈ I', s * i ∈ I') (hpi : L.formUniformizer ∈ I') {x : L.formField} (hx : x ∈ L.comapSubalgebra R)
    (h : L.incl x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R (L.incl '' I' ∪ {x | ∃ c : g.Eb, g.vE c < 1 ∧ x = algebraMap g.Eb K c})) :
    x ∈ I' := by
  have hO : L.subfieldIntegers ⊆ L.comapSubalgebra R := fun y ⟨x', _, hx', hy⟩ => by
    show L.incl y ∈ R
    rw [hy]; exact R.algebraMap_mem (⟨x', hx'⟩ : g.vE.integer)
  have hG : L.incl '' I' ∪ {x | ∃ c : g.Eb, g.vE c < 1 ∧ x = algebraMap g.Eb K c} ⊆ L.baseChangeSubalgebra (L.comapSubalgebra R) := by
    rintro z (⟨i, hi, rfl⟩ | ⟨c, hc, rfl⟩)
    · exact L.embedding_mem_baseChangeSubalgebra _ (hIS hi)
    · exact L.algebraMap_mem_baseChangeSubalgebra _ hc.le
  have hs := L.mem_span_baseChangeSubalgebra_of_mem_span R hV hP _ hG (Or.inl ⟨L.formUniformizer, hpi, L.embedding_formUniformizer_eq_algebraMap_carrier_uniformizer⟩) (L.embedding_mem_baseChangeSubalgebra _ hx) h
  exact L.mem_of_isMemAddSmallCombination_embedding hI0 hIadd hImul hpi hO (L.isMemAddSmallCombination_of_mem_span hIS hI0 hIadd hImul hs)

theorem mem_spanIn_of_embedding_mem_span_image_union_small (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) (hV : Desingularization.SemistableReduction.LevelSubrings.IsVertical g R) (hP : Desingularization.SemistableReduction.LevelSubrings.IsPointDefinedOver L R) (J : Set L.formField)
    (hJ : J ⊆ L.comapSubalgebra R) (hpi : L.formUniformizer ∈ J) {x : L.formField} (hx : x ∈ L.comapSubalgebra R)
    (h : L.incl x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R (L.incl '' J ∪ {x | ∃ c : g.Eb, g.vE c < 1 ∧ x = algebraMap g.Eb K c})) :
    x ∈ Desingularization.LogRegularModels.spanIn (L.comapSubalgebra R) J := by
  have hIS : ∀ z ∈ Submodule.span (L.comapSubalgebra R) J, z ∈ L.comapSubalgebra R := fun z hz => by
    induction hz using Submodule.span_induction with
    | mem x hx => exact hJ hx
    | zero => exact Subalgebra.zero_mem _
    | add x y _ _ hx hy => exact Subalgebra.add_mem _ hx hy
    | smul a x _ hx => rw [Subalgebra.smul_def]; exact Subalgebra.mul_mem _ a.2 hx
  refine Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_of_embedding_mem_span_image_union_small L R hV hP (Desingularization.LogRegularModels.spanIn (L.comapSubalgebra R) J) hIS (Submodule.zero_mem _)
    (fun i hi j hj => Submodule.add_mem _ hi hj) (fun s hs i hi => ?_) (Submodule.subset_span hpi) hx ?_
  · have := Submodule.smul_mem (Submodule.span (L.comapSubalgebra R) J) (⟨s, hs⟩ : L.comapSubalgebra R) hi
    rwa [Subalgebra.smul_def] at this
  · exact Submodule.span_mono (Set.union_subset_union_left _ (Set.image_mono Submodule.subset_span)) h

end

theorem levelSpanDescends : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelSpanDescends.{u} := by
  intro p _ kk _ _ _ g K _ _ L R C he ys hys hW τ hτ hF hV hP x hx h
  refine Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_spanIn_of_embedding_mem_span_image_union_small L R hV hP _ ?_ ?_ hx h
  · rintro f (⟨a, ha, ha0, rfl⟩ | ⟨i, rfl⟩)
    · exact (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.prod_levelCoordinates_zpow_mem_nonUnits L R hV C he τ hτ a ha ha0).1
    · exact (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.freeParameters_lift_mem_nonUnits L R C ys hys i).1
  · refine Or.inl ⟨Pi.single (Fin.last C.r) 1, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.single_last_mem_levelMonoid τ, fun h0 => ?_, ?_⟩
    · have := congrFun h0 (Fin.last C.r); simp at this
    · rw [Finset.prod_eq_single (Fin.last C.r)]
      · simp [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates]
      · intro b _ hb; simp [hb]
      · simp

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
