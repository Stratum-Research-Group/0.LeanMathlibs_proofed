import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.FunctionFieldFormExistence
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.NormalizationFiniteness
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.ValuationPow
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.EmbeddingMultiple
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.ResidueTranscendenceDegree
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.CenterIdeal
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem EventuallyUniformizerOfVertexValuation.isFractionRing_of_fractionFieldEq (A : Subalgebra g.vE.integer K) (h : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.FractionFieldEq A) : IsFractionRing A K := by
  apply IsFractionRing.of_field
  intro z
  obtain ⟨a, ha, b, hb, -, rfl⟩ := h z
  exact ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩

theorem EventuallyUniformizerOfVertexValuation.exists_mul_eq_mem_of_isFractionRing_localization (w : Valuation K ℝ≥0) (E Rc : Subalgebra g.vE.integer K)
    (hR : ∀ z : K, z ∈ Rc ↔ ∃ a ∈ E, ∃ b ∈ E, w b = 1 ∧ z = a / b) (hfr : IsFractionRing Rc K) :
    ∀ x : K, ∃ a ∈ E, ∃ b ∈ E, b ≠ 0 ∧ x * b = a := by
  intro x
  obtain ⟨y1, y2, hy2, hxy⟩ := IsFractionRing.div_surjective (A := Rc) x
  have hy20 : (y2 : K) ≠ 0 := by
    intro h
    have : y2 = 0 := Subtype.ext h
    exact nonZeroDivisors.ne_zero hy2 this
  obtain ⟨a1, ha1, b1, hb1, hw1, h1⟩ := (hR y1).1 y1.2
  obtain ⟨a2, ha2, b2, hb2, hw2, h2⟩ := (hR y2).1 y2.2
  have hb10 : b1 ≠ 0 := fun h => by rw [h, map_zero] at hw1; exact zero_ne_one hw1
  have hb20 : b2 ≠ 0 := fun h => by rw [h, map_zero] at hw2; exact zero_ne_one hw2
  have ha20 : a2 ≠ 0 := fun h => hy20 (by rw [h2, h, zero_div])
  refine ⟨a1 * b2, E.mul_mem ha1 hb2, b1 * a2, E.mul_mem hb1 ha2, mul_ne_zero hb10 ha20, ?_⟩
  rw [← hxy]
  change (y1 : K) / (y2 : K) * (b1 * a2) = a1 * b2
  rw [h1, h2]
  field_simp

end

theorem uniformizer_of_vertexValuation : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.PosCharLocalUniformizationImpliesEventuallyUniformizer.{u} := by
  intro hR p _ kk _ _ _ g K _ _ A hA hF w hvw
  classical
  obtain ⟨hw, hwA, n, W0, hn, -, hW0⟩ := hvw
  have : CharP g.Eb p := charP_of_injective_algebraMap (algebraMap kk g.Eb).injective p
  have hess := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.essFiniteTypeOfFGFractionField kk g K A hA hF
  obtain ⟨r, s, c, -, hs, hrsc, hchart⟩ := hR p g.Eb g.vE g.ground K w ⟨hess, hw⟩
  obtain ⟨hr0, hc0⟩ := Desingularization.SemistableReduction.LevelSubrings.EventuallyUniformizerOfVertexValuation.trdeg_summands_eq_zero_of_isResidueAlgIndependent g.vE w W0 hn hW0 hs hrsc
  subst hr0; subst hc0
  obtain ⟨π, Rc, x, y, W, hC, -, -⟩ := hchart A hA hwA (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyUniformizerOfVertexValuation.isFractionRing_of_fractionFieldEq A hF) ∅ (by simp)
  obtain ⟨-, -, ⟨E, f, hfet, -, -, hfW, hEw, hRc⟩, hfrac, -, -, hWi, -⟩ := hC
  have hEfg : E.FG := by
    letI : Algebra (Desingularization.SemistableReduction.PositiveCharUniformization.SemistablePolynomialRing g.vE.integer 0 0 s π) E := f.toRingHom.toAlgebra
    have : Algebra.Etale (Desingularization.SemistableReduction.PositiveCharUniformization.SemistablePolynomialRing g.vE.integer 0 0 s π) E := by
      rw [← RingHom.etale_algebraMap]; exact hfet
    have : IsScalarTower g.vE.integer (Desingularization.SemistableReduction.PositiveCharUniformization.SemistablePolynomialRing g.vE.integer 0 0 s π) E :=
      IsScalarTower.of_algebraMap_eq fun a => (f.commutes a).symm
    have : Algebra.FiniteType g.vE.integer E :=
      Algebra.FiniteType.trans (S := Desingularization.SemistableReduction.PositiveCharUniformization.SemistablePolynomialRing g.vE.integer 0 0 s π) inferInstance inferInstance
    exact Subalgebra.fg_iff_finiteType E |>.2 this
  have hFE := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyUniformizerOfVertexValuation.exists_mul_eq_mem_of_isFractionRing_localization w E Rc hRc hfrac
  set q := Desingularization.SemistableReduction.LevelSubrings.EventuallyUniformizerOfVertexValuation.centerIdeal w E hEw with hqdef
  have hq : q.IsPrime := Desingularization.SemistableReduction.LevelSubrings.EventuallyUniformizerOfVertexValuation.centerIdeal_isPrime w E hEw
  set R := Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt E q with hRdef
  have hwR : ∀ z ∈ R, w z ≤ 1 := by
    intro z hz
    obtain ⟨a, b, hb, hab⟩ := Desingularization.SemistableReduction.LevelSubrings.exists_mul_eq_of_mem_localizationAt_of_isPrime hq hz
    have hb1 : w (b : K) = 1 := le_antisymm (hEw b b.2) (not_lt.1 hb)
    have := congrArg w hab
    rw [map_mul, hb1, mul_one] at this
    rw [this]; exact hEw a a.2
  have hER : ∀ z ∈ E, z ∈ R := fun z hz => Algebra.subset_adjoin (Or.inl hz)
  have hV : Desingularization.SemistableReduction.LevelSubrings.IsVertical g R := by
    refine ⟨hER _ (E.algebraMap_mem (⟨g.π, g.π_lt.le⟩ : g.vE.integer)), fun hu => ?_⟩
    have h1 := hwR _ hu.2.2
    rw [map_inv₀] at h1
    have h2 : w (algebraMap g.Eb K g.π) < 1 := by rw [hw]; exact g.π_lt
    have h3 : w (algebraMap g.Eb K g.π) ≠ 0 := by rw [hw]; exact (Valuation.ne_zero_iff _).2 g.π_ne
    exact absurd ((inv_le_one₀ (pos_iff_ne_zero.2 h3)).1 h1) (not_le.2 h2)
  obtain ⟨L₀⟩ := Desingularization.SemistableReduction.LevelSubrings.existsForm kk g K hess
  obtain ⟨L₁, -, hch₁, -⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_ge_isChartDefinedOver_and_mem_range Desingularization.SemistableReduction.LevelSubrings.formsDirected L₀ E hEfg 0
  refine ⟨L₁, fun L hL => ?_⟩
  have hch : Desingularization.SemistableReduction.LevelSubrings.IsChartDefinedOver L E := (Desingularization.SemistableReduction.LevelSubrings.definedOver_mono kk g K L₁ L hL).1 E hch₁
  have hP : Desingularization.SemistableReduction.LevelSubrings.IsPointDefinedOver L R := (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.seriesIsOfLevel_refinement kk g K L E q hq hch hV).1
  have hpis : L.incl L.formUniformizer = algebraMap g.Eb K L.ϖ := (L.base L.ϖ L.mem).choose_spec
  have hle : ∀ z ∈ (L.comapSubalgebra R : Set L.formField), w.comap L.incl z ≤ 1 := fun z hz => hwR _ hz
  have hdiv : ∀ z ∈ (L.comapSubalgebra R : Set L.formField), w.comap L.incl z < 1 → ∃ z' ∈ (L.comapSubalgebra R : Set L.formField), z = L.formUniformizer * z' := by
    intro z hz hlt
    change w (L.incl z) < 1 at hlt
    obtain ⟨a, b, hb, hab⟩ := Desingularization.SemistableReduction.LevelSubrings.exists_mul_eq_of_mem_localizationAt_of_isPrime hq (show L.incl z ∈ R from hz)
    have hb1 : w (b : K) = 1 := le_antisymm (hEw b b.2) (not_lt.1 hb)
    have hwa : w (a : K) < 1 := by rw [← hab, map_mul, hb1, mul_one]; exact hlt
    obtain ⟨t, htE, ht1, c, hc, e, he, hte⟩ :=
      Desingularization.SemistableReduction.LevelSubrings.EventuallyUniformizerOfVertexValuation.exists_valuation_eq_one_mul_eq_of_etale w hw π E hEw f hfet W hfW hWi a.2 hwa
    have htb0 : t * (b : K) ≠ 0 := by
      intro h0; have := congrArg w h0; rw [map_mul, ht1, hb1, map_zero, one_mul] at this; exact one_ne_zero this
    have htbq : (⟨t * b, E.mul_mem htE b.2⟩ : E) ∉ q := by
      change ¬ w (t * (b : K)) < 1; rw [map_mul, ht1, hb1]; simp
    have hinv : (t * (b : K))⁻¹ ∈ R := Algebra.subset_adjoin (Or.inr ⟨_, htbq, rfl⟩)
    have hzz : L.incl z = algebraMap g.Eb K c * (e * (t * (b : K))⁻¹) := by
      rw [← mul_assoc, ← hte, ← hab, eq_comm, mul_inv_eq_iff_eq_mul₀ htb0]; ring
    have hspan : L.incl z ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R (L.incl '' (∅ : Set L.formField) ∪
        {y | ∃ c : g.Eb, g.vE c < 1 ∧ y = algebraMap g.Eb K c}) := by
      rw [hzz]
      have hm : (e * (t * (b : K))⁻¹) ∈ R := R.mul_mem (hER e he) hinv
      have : algebraMap g.Eb K c * (e * (t * (b : K))⁻¹) = (⟨e * (t * (b : K))⁻¹, hm⟩ : R) • algebraMap g.Eb K c := by
        rw [Subalgebra.smul_def, smul_eq_mul, mul_comm]
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨c, hc, rfl⟩))
    have hz' := (Desingularization.SemistableReduction.LevelSubrings.specialFiberMemIffFormMem kk g K L R hV hP ∅ z (Set.empty_subset _) hz).1 hspan
    rw [Set.empty_union] at hz'
    obtain ⟨r', hr'⟩ := Submodule.mem_span_singleton.1 hz'
    exact ⟨r', r'.2, by rw [← hr', Subalgebra.smul_def, smul_eq_mul, mul_comm]⟩
  have ht1 : w.comap L.incl L.formUniformizer < 1 := by
    change w (L.incl L.formUniformizer) < 1; rw [hpis, hw]; exact L.lt
  have ht0 : 0 < w.comap L.incl L.formUniformizer := by
    change 0 < w (L.incl L.formUniformizer); rw [hpis, hw, pos_iff_ne_zero]; exact (Valuation.ne_zero_iff _).2 L.ne
  intro x' hx'
  obtain ⟨a, d, ha, hd, hd0, hxd⟩ := L.exists_mul_eq_embedding_mem E hch hFE x'
  have := Desingularization.SemistableReduction.LevelSubrings.EventuallyUniformizerOfVertexValuation.valuation_le_of_lt_one (w.comap L.incl) (L.comapSubalgebra R : Set L.formField) L.formUniformizer hle hdiv ht0 ht1 (hER _ ha) (hER _ hd) hd0 hxd hx'
  change w (L.incl x') ≤ w (L.incl L.formUniformizer) at this
  rwa [hpis, hw] at this

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
