import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.WeightedBounds
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.AdjoinVariablesLocalization
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

lemma mem_span_one_iff {K : Type u} [Field K] [Algebra k K] (R : Subalgebra vk.integer K) (f : K) :
    f ∈ span R ({1} : Set K) ↔ f ∈ R := by
  unfold span
  simp only [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    simp [Algebra.smul_def]
  · intro h
    exact ⟨⟨f, h⟩, by simp [Algebra.smul_def]⟩

lemma hasCoeffsIn_one_add_X {K : Type u} [Field K] [Algebra k K] {σ : Type} [DecidableEq σ] (R : Subalgebra vk.integer K) (j : σ) :
    HasCoeffsIn (R : Set K) (1 + X j : MvPowerSeries σ K) := by
  intro d
  simp only [map_add, coeff_one, coeff_X]
  split_ifs <;> simp [R.zero_mem, R.add_mem, R.one_mem]

lemma hasCoeffsIn_X {K : Type u} [Field K] [Algebra k K] {σ : Type} [DecidableEq σ] (R : Subalgebra vk.integer K) (j : σ) :
    HasCoeffsIn (R : Set K) (X j : MvPowerSeries σ K) := by
  intro d
  simp only [coeff_X]
  split_ifs <;> simp [R.one_mem, R.zero_mem]

lemma frameCoord_mem {K : Type u} [Field K] [Algebra k K] {η : SeminormPoint vk K} (C : FramedSemistableRing η) (i : Fin C.s) : C.x' i ∈ C.R := by
  have : C.x' i ∈ nonunitsIn C.R := by
    rw [C.maxl]; exact Submodule.subset_span (Or.inr ⟨i, rfl⟩)
  exact this.1

def toSemistable {K : Type u} [Field K] [Algebra k K] {η : SeminormPoint vk K} (C : FramedSemistableRing η) : FramedSemistableRing η where
  r := C.r
  c := C.c + C.s
  d := C.d
  R := C.R
  x := C.x
  y := Fin.append C.y C.x'
  W := C.W
  pt := C.pt
  cen := C.cen
  x_ne := C.x_ne
  ϖ := C.ϖ
  ϖne := C.ϖne
  ϖlt := C.ϖlt
  x0 := C.x0
  maxl := by
    have hra : Set.range (Fin.append C.y C.x') = Set.range C.y ∪ Set.range C.x' := by
      ext z; constructor
      · rintro ⟨j, rfl⟩
        refine Fin.addCases (fun a => ?_) (fun b => ?_) j
        · rw [Fin.append_left]; exact Or.inl ⟨a, rfl⟩
        · rw [Fin.append_right]; exact Or.inr ⟨b, rfl⟩
      · rintro (⟨a, rfl⟩ | ⟨b, rfl⟩)
        · exact ⟨Fin.castAdd _ a, Fin.append_left _ _ _⟩
        · exact ⟨Fin.natAdd _ b, Fin.append_right _ _ _⟩
    have hr0 : Set.range (fun _ : Fin 0 => (1 : K)) = ∅ := Set.range_eq_empty _
    rw [C.maxl, hra, hr0, Set.union_empty]
    congr 1
    ext z
    simp only [Set.mem_union]
    tauto
  res := C.res
  sep := C.sep
  dim := by rw [C.dim]; congr 1; omega

section
variable {K : Type u} [Field K] [Algebra k K] {σ τ : Type} [Finite σ]

noncomputable def compSubst (c : σ → MvPowerSeries τ K) (hc : ∀ i, constantCoeff (c i) = 0) (q : PowerSeriesHom vk K σ) : PowerSeriesHom vk K τ :=
  ((substAlgHom (R := K) (S := K) (hasSubst_of_constantCoeff_zero hc)).restrictScalars k).comp q

lemma compSubst_apply (c : σ → MvPowerSeries τ K) (hc : ∀ i, constantCoeff (c i) = 0) (q : PowerSeriesHom vk K σ) (f : K) :
    compSubst c hc q f = subst c (q f) := by
  simp [compSubst]

lemma constantCoeff_subst (c : σ → MvPowerSeries τ K) (hc : ∀ i, constantCoeff (c i) = 0)
    (F : MvPowerSeries σ K) : constantCoeff (subst c F) = constantCoeff F := by
  have ha := hasSubst_of_constantCoeff_zero hc
  have h1 : F = C (constantCoeff F) + (F - C (constantCoeff F)) := by ring
  have h2 : constantCoeff (F - C (constantCoeff F)) = 0 := by simp
  rw [h1, subst_add ha, subst_C, map_add, constantCoeff_subst_eq_zero ha hc h2]
  simp

lemma isDeformationMap_compSubst (c : σ → MvPowerSeries τ K) (hc : ∀ i, constantCoeff (c i) = 0) (q : PowerSeriesHom vk K σ) (hq : IsDeformationMap q) :
    IsDeformationMap (compSubst c hc q) := by
  intro f
  rw [compSubst_apply, constantCoeff_subst c hc, hq f]

lemma hasCoeffsIn_subst (hA : CoeffSpanProperties vk) {R : Subalgebra vk.integer K} (c : σ → MvPowerSeries τ K)
    (hc : ∀ i, constantCoeff (c i) = 0) (hcR : ∀ i, HasCoeffsIn (R : Set K) (c i)) {F : MvPowerSeries σ K}
    (hF : HasCoeffsIn (R : Set K) F) : HasCoeffsIn (R : Set K) (subst c F) := by
  have h1 : HasCoeffsIn (span R ({1} : Set K)) F := fun d => (mem_span_one_iff R _).2 (hF d)
  have := hA.coefIn_subst (R := R) (S := ({1} : Set K)) (c := c) (fun i => ⟨hcR i, hc i⟩) h1
  exact fun d => (mem_span_one_iff R _).1 (this d)

lemma mapsCoeffsInto_compSubst (hA : CoeffSpanProperties vk) {R : Subalgebra vk.integer K} (c : σ → MvPowerSeries τ K)
    (hc : ∀ i, constantCoeff (c i) = 0) (hcR : ∀ i, HasCoeffsIn (R : Set K) (c i)) (q : PowerSeriesHom vk K σ)
    (hq : MapsCoeffsInto q (R : Set K)) : MapsCoeffsInto (compSubst c hc q) (R : Set K) := by
  intro f hf
  rw [compSubst_apply]
  exact hasCoeffsIn_subst hA c hc hcR (hq f hf)

lemma scalesByUnit_compSubst (hA : CoeffSpanProperties vk) {R : Subalgebra vk.integer K} (c : σ → MvPowerSeries τ K)
    (hc : ∀ i, constantCoeff (c i) = 0) (hcR : ∀ i, HasCoeffsIn (R : Set K) (c i)) (q : PowerSeriesHom vk K σ) {m : K}
    (hq : ScalesByUnit (R : Set K) q m) : ScalesByUnit (R : Set K) (compSubst c hc q) m := by
  obtain ⟨u, hu, hu1, hqm⟩ := hq
  have ha := hasSubst_of_constantCoeff_zero hc
  refine ⟨subst c u, hasCoeffsIn_subst hA c hc hcR hu, by rw [constantCoeff_subst c hc, hu1], ?_⟩
  rw [compSubst_apply, hqm, subst_mul ha, subst_C]
end

lemma subst_one {K : Type u} [Field K] {σ τ : Type} [Finite σ] (c : σ → MvPowerSeries τ K)
    (hc : ∀ i, constantCoeff (c i) = 0) : subst c (1 : MvPowerSeries σ K) = 1 := by
  rw [← coe_substAlgHom (R := K) (hasSubst_of_constantCoeff_zero hc), map_one]

theorem exists_isTranslationBall_of_logCoordinates (hA : CoeffSpanProperties vk) (hT : LogCharts.TaylorMapExistsUnique vk) (hS : LogCharts.LogCoordIsSeparatingTranscendenceBasis vk) {K : Type u} [Field K] [Algebra k K]
    {η : SeminormPoint vk K} (C : FramedSemistableRing η) (π : IdealSheaf vk K) (L : LogCoordinates C.R (π C.R)) (hr : L.r = C.r) (hc : L.c = C.c + C.s)
    (hd : L.d = C.d) (he : ∀ i, (L.e i : K) = C.x (Fin.cast hr i))
    (hy : ∀ i, L.y i = Fin.append C.y C.x' (Fin.cast hc i)) (hW : ∀ i, L.W i = C.W (Fin.cast hd i)) :
    ∃ q : PowerSeriesHom vk K C.CoordIndex, IsTranslationBall vk q C.coord C.isMultiplicative ∧ C.PreservesCoordinates q := by
  classical
  obtain ⟨τ, h0, hτ, hkeep⟩ := (hT K π C.R C.pt L).1 1
  have hsep := (hS K π C.R C.pt L).2
  rcases L with ⟨r', c', d', m', e, t', y, W, _, _, _, _, _, _, _⟩
  simp only at hr hc hd he hy hW τ h0 hτ hkeep hsep
  subst hr hc hd
  simp only [Fin.cast_eq_self] at he hy hW
  let idx : Fin C.r ⊕ Fin (C.c + C.s) ⊕ Fin C.d → C.CoordIndex :=
    Sum.elim Sum.inl (Sum.elim (fun j => Fin.addCases (fun a => Sum.inr (Sum.inl a)) (fun b => Sum.inr (Sum.inr (Sum.inr b))) j)
      (fun l => Sum.inr (Sum.inr (Sum.inl l))))
  let vv : Fin C.r ⊕ Fin (C.c + C.s) ⊕ Fin C.d → K :=
    Sum.elim (fun _ => 1) (Sum.elim (fun j => Fin.addCases (fun _ => (1 : K)) (fun b => C.x' b) j) (fun _ => 1))
  let cf : Fin C.r ⊕ Fin (C.c + C.s) ⊕ Fin C.d → MvPowerSeries C.CoordIndex K := fun i => MvPowerSeries.C (vv i) * X (idx i)
  have hvv : ∀ i, vv i ∈ C.R := by
    rintro (i | j | l)
    · exact C.R.one_mem
    · refine Fin.addCases (fun a => ?_) (fun b => ?_) j
      · simp only [vv, Sum.elim_inr, Sum.elim_inl, Fin.addCases_left]; exact C.R.one_mem
      · simp only [vv, Sum.elim_inr, Sum.elim_inl, Fin.addCases_right]; exact frameCoord_mem C b
    · exact C.R.one_mem
  have hc0 : ∀ i, constantCoeff (cf i) = 0 := fun i => by simp [cf]
  have hcR : ∀ i, HasCoeffsIn (C.R : Set K) (cf i) := by
    intro i d
    simp only [cf, coeff_C_mul, coeff_X]
    split_ifs
    · rw [mul_one]; exact hvv i
    · rw [mul_zero]; exact C.R.zero_mem
  have ha := hasSubst_of_constantCoeff_zero hc0
  have h1 := subst_one cf hc0
  have hyl : ∀ a, y (Fin.castAdd C.s a) = C.y a := fun a => by rw [hy, Fin.append_left]
  have hyr : ∀ b, y (Fin.natAdd C.c b) = C.x' b := fun b => by rw [hy, Fin.append_right]
  have hx : ∀ i, compSubst (vk := vk) cf hc0 τ (C.x i) = MvPowerSeries.C (C.x i) * (1 + MvPowerSeries.C 1 * X (Sum.inl i)) := by
    intro i
    rw [compSubst_apply, ← he i, hτ.1 i, subst_mul ha, subst_C, subst_add ha, h1, subst_mul ha, subst_C, subst_X ha]
    simp [cf, vv, idx]
  have hyv : ∀ a, compSubst (vk := vk) cf hc0 τ (C.y a) = MvPowerSeries.C (C.y a) + MvPowerSeries.C 1 * X (Sum.inr (Sum.inl a)) := by
    intro a
    rw [compSubst_apply, ← hyl a, hτ.2.1, subst_add ha, subst_C, subst_mul ha, subst_C, subst_X ha]
    simp [cf, vv, idx]
  have hWv : ∀ l, compSubst (vk := vk) cf hc0 τ (C.W l) = MvPowerSeries.C (C.W l) + MvPowerSeries.C 1 * X (Sum.inr (Sum.inr (Sum.inl l))) := by
    intro l
    rw [compSubst_apply, ← hW l, hτ.2.2, subst_add ha, subst_C, subst_mul ha, subst_C, subst_X ha]
    simp [cf, vv, idx]
  have hx'v : ∀ b, compSubst (vk := vk) cf hc0 τ (C.x' b) =
      MvPowerSeries.C (C.x' b) * (1 + MvPowerSeries.C 1 * X (Sum.inr (Sum.inr (Sum.inr b)))) := by
    intro b
    rw [compSubst_apply, ← hyr b, hτ.2.1, subst_add ha, subst_C, subst_mul ha, subst_C, subst_X ha]
    simp [cf, vv, idx, hyr]
    ring
  have hrange : Set.range (Sum.elim (fun i => (e i : K)) (Sum.elim y W)) = Set.range C.coord := by
    ext z; constructor
    · rintro ⟨i, rfl⟩
      rcases i with i | j | l
      · exact ⟨Sum.inl i, by simp [FramedSemistableRing.coord, he]⟩
      · refine Fin.addCases (fun a => ?_) (fun b => ?_) j
        · exact ⟨Sum.inr (Sum.inl a), by simp [FramedSemistableRing.coord, hyl]⟩
        · exact ⟨Sum.inr (Sum.inr (Sum.inr b)), by simp [FramedSemistableRing.coord, hyr]⟩
      · exact ⟨Sum.inr (Sum.inr (Sum.inl l)), by simp [FramedSemistableRing.coord, hW]⟩
    · rintro ⟨i, rfl⟩
      rcases i with i | a | l | b
      · exact ⟨Sum.inl i, by simp [FramedSemistableRing.coord, he]⟩
      · exact ⟨Sum.inr (Sum.inl (Fin.castAdd C.s a)), by simp [FramedSemistableRing.coord, hyl]⟩
      · exact ⟨Sum.inr (Sum.inr l), by simp [FramedSemistableRing.coord, hW]⟩
      · exact ⟨Sum.inr (Sum.inl (Fin.natAdd C.c b)), by simp [FramedSemistableRing.coord, hyr]⟩
  rw [hrange] at hsep
  have hU : ∀ j : C.CoordIndex, HasCoeffsIn (C.R : Set K) (1 + MvPowerSeries.C 1 * X j : MvPowerSeries C.CoordIndex K) := fun j => by
    simpa using hasCoeffsIn_one_add_X C.R j
  refine ⟨compSubst (vk := vk) cf hc0 τ, ⟨isDeformationMap_compSubst cf hc0 τ h0, fun f => Algebra.IsSeparable.isSeparable _ f, ?_, ?_, ?_⟩,
    mapsCoeffsInto_compSubst hA cf hc0 hcR τ (hkeep C.R.one_mem), fun i => ⟨_, hU _, by simp, hx i⟩, fun b => ⟨_, hU _, by simp, hx'v b⟩⟩
  · rw [C.dim]; simp only [Fintype.card_sum, Fintype.card_fin]; push_cast; ring
  · rintro (i | a | l | b)
    · simpa [FramedSemistableRing.coord, FramedSemistableRing.isMultiplicative] using hx i
    · simpa [FramedSemistableRing.coord, FramedSemistableRing.isMultiplicative] using hyv a
    · simpa [FramedSemistableRing.coord, FramedSemistableRing.isMultiplicative] using hWv l
    · simpa [FramedSemistableRing.coord, FramedSemistableRing.isMultiplicative] using hx'v b
  · rintro (i | a | l | b) hi
    · simpa [FramedSemistableRing.coord] using C.x_ne i
    · simp [FramedSemistableRing.isMultiplicative] at hi
    · simp [FramedSemistableRing.isMultiplicative] at hi
    · simpa [FramedSemistableRing.coord] using (C.x'unit b).2.1

theorem exists_isTranslationBall_of_forall_logCoordinates (hA : CoeffSpanProperties vk) (hT : LogCharts.TaylorMapExistsUnique vk) (hS : LogCharts.LogCoordIsSeparatingTranscendenceBasis vk)
    (hTL : ∀ {K : Type u} [Field K] [Algebra k K] {η : SeminormPoint vk K} (C : FramedSemistableRing η) (πR : Set K), C.s = 0 →
      radical C.R πR = radical C.R {algebraMap k K C.ϖ * ∏ j, C.x' j} →
      ∃ (L : LogCoordinates C.R πR) (hr : L.r = C.r) (hc : L.c = C.c) (hd : L.d = C.d),
        (∀ q, q ∈ L.monoid ↔ vk q.1 ≤ 1 ∧ ∀ i, vk (q.1 * C.ϖ ^ q.2 i) ≤ 1) ∧
        (∀ i, (L.e i : K) = C.x (Fin.cast hr i)) ∧ (∀ i, L.y i = C.y (Fin.cast hc i)) ∧ ∀ i, L.W i = C.W (Fin.cast hd i))
    {K : Type u} [Field K] [Algebra k K] {η : SeminormPoint vk K} (C : FramedSemistableRing η) :
    ∃ q : PowerSeriesHom vk K C.CoordIndex, IsTranslationBall vk q C.coord C.isMultiplicative ∧ C.PreservesCoordinates q := by
  let π : IdealSheaf vk K := fun _ => {algebraMap k K (toSemistable C).ϖ * ∏ j, (toSemistable C).x' j}
  obtain ⟨L, hr, hc, hd, -, he, hy, hW⟩ := hTL (toSemistable C) (π (toSemistable C).R) rfl rfl
  exact exists_isTranslationBall_of_logCoordinates hA hT hS C π L hr hc hd he hy hW

theorem exists_isCoordinateTranslation_of_isTranslationBall (hA : CoeffSpanProperties vk) {K : Type u} [Field K] [Algebra k K] {η : SeminormPoint vk K} (C : FramedSemistableRing η)
    (q : PowerSeriesHom vk K C.CoordIndex) (hq : IsTranslationBall vk q C.coord C.isMultiplicative) (hk : C.PreservesCoordinates q) (l : C.CoordIndex) :
    ∃ α : PowerSeriesHom vk K Unit, C.IsCoordinateTranslation l α ∧ C.PreservesCoordinates α := by
  let c : C.CoordIndex → MvPowerSeries Unit K := fun i => if i = l then X () else 0
  have hc : ∀ i, constantCoeff (c i) = 0 := by
    intro i; by_cases h : i = l <;> simp [c, h]
  have hcR : ∀ i, HasCoeffsIn (C.R : Set K) (c i) := by
    intro i; by_cases h : i = l
    · simp only [c, h, if_true]; exact hasCoeffsIn_X C.R ()
    · simp only [c, h, if_false]; intro d; simp [C.R.zero_mem]
  refine ⟨compSubst c hc q, ⟨isDeformationMap_compSubst c hc q hq.1, ?_, ?_⟩, mapsCoeffsInto_compSubst hA c hc hcR q hk.1,
    fun i => scalesByUnit_compSubst hA c hc hcR q (hk.2.1 i), fun j => scalesByUnit_compSubst hA c hc hcR q (hk.2.2 j)⟩
  · have hne : ∏ i, C.x i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => C.x_ne i
    rw [← map_prod, ← map_mul, FramedSemistableRing.complementaryCoord, div_mul_cancel₀ _ hne, AlgHom.commutes, MvPowerSeries.algebraMap_apply]
  intro i
  have ha := hasSubst_of_constantCoeff_zero hc
  have h1 := subst_one c hc
  rw [compSubst_apply, hq.2.2.2.1 i]
  by_cases h : i = l
  · subst h
    rw [if_pos rfl]
    cases C.isMultiplicative i <;> simp [subst_mul ha, subst_add ha, subst_X ha, c, h1]
  · rw [if_neg h]
    cases C.isMultiplicative i <;> simp [subst_mul ha, subst_add ha, subst_X ha, c, h, h1]

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.AdjoinVariablesLocalization
