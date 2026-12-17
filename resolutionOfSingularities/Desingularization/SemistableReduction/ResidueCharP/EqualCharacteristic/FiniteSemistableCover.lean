import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.HorizontalEtaleLevelChart
import Desingularization.SemistableReduction.ResidueCharP.ChartFormDescent.RegularSemistableLocalRings.SemistableChartCover
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.CoherenceAtChartsAndPoints
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.SpecLocalizationFromCoherence
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.GradedCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.VarietyProperties
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.OpenSubspace
open scoped NNReal
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
universe u
namespace Desingularization.SemistableReduction.LevelIdeals

section
variable {k K : Type u} [Field k] {vk : Valuation k ℝ≥0} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

private theorem isLogChart_of_change_orderUnit {π : IdealSheaf vk K} {A : Subalgebra vk.integer K} {r c d : ℕ} {e : Fin r → Kˣ} {Q : Set (k × (Fin r → ℤ))}
    {y : Fin c → K} {W : Fin d → K} {a₀ a₁ : k × (Fin r → ℤ)} (h : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.IsLogChart π A e Q y W a₀) (h1 : a₁ ∈ Q) (h2 : a₁.1 ≠ 0)
    (h3 : ∀ q ∈ Q, q.1 ≠ 0 → ∃ n : ℕ, (a₁.1 ^ n / q.1, n • a₁.2 - q.2) ∈ Q)
    (h4 : ∀ R ∈ spec A, radical R (π R) = radical R {monomialTerm e a₁}) : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.IsLogChart π A e Q y W a₁ :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h1, h2, h3, h4⟩

private theorem radical_span_singleton (R : Subalgebra vk.integer K) (x : K) : radical R (span R {x}) = radical R {x} := by
  unfold radical span
  rw [Submodule.span_eq]

private theorem monomialTerm_zero_exponent {r : ℕ} (e : Fin r → Kˣ) (c : k) : monomialTerm e (c, 0) = algebraMap k K c := by
  simp [monomialTerm]

private theorem exists_pow_uniformizer_div_mem_standardSimplexMonoid (r : ℕ) (q : k × (Fin r → ℤ)) :
    ∃ n : ℕ, ((Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ^ n / q.1, n • (0 : Fin r → ℤ) - q.2) ∈ standardSimplexMonoid vk (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) r := by
  have hle : vk (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ≤ 1 := (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.lt (vk := vk)).le
  have mono : ∀ (c : k) (N n : ℕ), N ≤ n → vk (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk ^ N * c) ≤ 1 → vk (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk ^ n * c) ≤ 1 := by
    intro c N n hn h
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [add_comm, pow_add, mul_assoc, map_mul, map_pow]
    exact mul_le_one' (pow_le_one' hle m) h
  obtain ⟨N₀, hN₀⟩ := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.UniformizerPowers.exists_valuation_uniformizer_pow_mul_le_one (vk := vk) q.1⁻¹
  choose N hN using fun i : Fin r => Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.UniformizerPowers.exists_valuation_uniformizer_pow_mul_le_one (vk := vk) (q.1⁻¹ * Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk ^ (-(q.2 i)))
  refine ⟨N₀ + Finset.univ.sup N, ?_, fun i => ?_⟩
  · show vk (_ / q.1) ≤ 1
    rw [div_eq_mul_inv]
    exact mono _ N₀ _ (Nat.le_add_right _ _) hN₀
  · show vk (_ / q.1 * _ ^ ((_ • (0 : Fin r → ℤ) - q.2) i)) ≤ 1
    have e1 : ((N₀ + Finset.univ.sup N) • (0 : Fin r → ℤ) - q.2) i = -(q.2 i) := by simp
    rw [e1, div_eq_mul_inv, mul_assoc]
    exact mono _ (N i) _ (le_trans (Finset.le_sup (Finset.mem_univ i)) (Nat.le_add_left _ _)) (hN i)

private theorem uniformizer_zero_mem_standardSimplexMonoid (r : ℕ) : (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk, (0 : Fin r → ℤ)) ∈ standardSimplexMonoid vk (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) r := by
  have hle : vk (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ≤ 1 := (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.lt (vk := vk)).le
  exact ⟨hle, fun i => by simpa using hle⟩

private theorem polytopeMonoid_eq_univ_of_no_vertices {r : ℕ} (m : ℕ) (hm : m = 0) (t : Fin m → Fin r → kˣ) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid vk t = Set.univ := by
  subst hm
  ext q
  simp [Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid]

private theorem isLogChart_one_zero_of_rank_zero {A : Subalgebra vk.integer K} (ϖ : k) (hϖ : ϖ ≠ 0) (r : ℕ) (hr : r = 0) {c d : ℕ} (e : Fin r → Kˣ)
    (Q : Set (k × (Fin r → ℤ))) (hQ : Q = Set.univ) (y : Fin c → K) (W : Fin d → K) (a₀ : k × (Fin r → ℤ))
    (h : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.IsLogChart (fun S => span S {algebraMap k K ϖ}) A e Q y W a₀) :
    Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.IsLogChart (fun S => span S {algebraMap k K ϖ}) A (r := 0) (fun i => i.elim0) Set.univ y W (1, 0) := by
  subst hr
  subst hQ
  have he : e = fun i => i.elim0 := funext fun i => i.elim0
  subst he
  refine isLogChart_of_change_orderUnit h (Set.mem_univ _) one_ne_zero (fun _ _ _ => ⟨0, Set.mem_univ _⟩) fun R hR => ?_
  obtain ⟨hPA, -⟩ := h.2.2.1
  have hAR : A ≤ R := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.le_of_mem_spec hR
  have hinv : algebraMap k K ϖ⁻¹ ∈ R := by
    apply hAR
    apply hPA
    refine Algebra.subset_adjoin (Or.inl (Or.inl ⟨(ϖ⁻¹, 0), Set.mem_univ _, ?_⟩))
    rw [monomialTerm_zero_exponent]
  show radical R (span R {algebraMap k K ϖ}) = _
  rw [radical_span_singleton, monomialTerm_zero_exponent, map_one]
  ext f
  constructor
  · rintro ⟨hf, -⟩
    refine ⟨hf, 1, ?_⟩
    rw [pow_one]
    have := Submodule.smul_mem (Submodule.span R ({1} : Set K)) (⟨f, hf⟩ : R) (Submodule.subset_span rfl)
    rw [Subalgebra.smul_def, smul_eq_mul, mul_one] at this
    exact this
  · rintro ⟨hf, -⟩
    refine ⟨hf, 1, ?_⟩
    rw [pow_one]
    have := Submodule.smul_mem (Submodule.span R ({algebraMap k K ϖ} : Set K)) (⟨f * algebraMap k K ϖ⁻¹, R.mul_mem hf hinv⟩ : R)
      (Submodule.subset_span rfl)
    have e1 : f * algebraMap k K ϖ⁻¹ * algebraMap k K ϖ = f := by
      rw [mul_assoc, ← map_mul, inv_mul_cancel₀ hϖ, map_one, mul_one]
    rw [Subalgebra.smul_def, smul_eq_mul, e1] at this
    exact this

end

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {B : Subfield g.Eb} {K : Type u} [Field K] [Algebra g.Eb K]

private theorem inclusion_ne_zero (L : FunctionFieldFormOver g B K) {s : L.FormField} (h : s ≠ 0) : L.incl s ≠ 0 :=
  fun h0 => h (L.incl.injective (by rw [h0, map_zero]))

private theorem isUnitIn_inclusion_of_isUnitIn_restrictSubalgebra (L : FunctionFieldFormOver g B K) (R : Subalgebra g.vE.integer K) {s : L.FormField} (h : IsUnitIn (L.restrictSubalgebra R) s) : IsUnitIn R (L.incl s) :=
  ⟨h.1, inclusion_ne_zero L h.2.1, by rw [← map_inv₀]; exact h.2.2⟩

private theorem exists_isUnitIn_semistable_or_genericFiber_away (L : FunctionFieldFormOver g B K) (hG : LogChartNearGoodPoint L.valuation) (A' S : Subalgebra L.valuation.integer L.FormField) (hA' : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A') (hS : S ∈ spec A')
    (C : LogCoordinates S (L.uniformizerIdeal S))
    (hC : C.m = 0 ∨ ∀ q : L.E × (Fin C.r → ℤ), q ∈ C.monoid ↔ L.valuation q.1 ≤ 1 ∧ ∀ i, L.valuation (q.1 * L.subfieldUniformizer ^ q.2 i) ≤ 1) :
    ∃ s ∈ A', IsUnitIn S s ∧ (IsSemistableLogChartAt L (away A' s) ∨ IsGenericFiberChartAt L (away A' s)) := by
  have hpi : L.subfieldUniformizer ≠ 0 := fun h0 => L.ne (congrArg Subtype.val h0)
  have hgen : ∃ T : Set L.FormField, T.Finite ∧ IsGeneratedOn A' L.uniformizerIdeal T :=
    ⟨{L.uniformizerForm}, Set.finite_singleton _, by
      rintro _ rfl
      exact Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.UniformizerPowers.algebraMap_uniformizer_mem (vk := L.valuation) A', fun _ _ => rfl⟩
  obtain ⟨s, hs, hU, a₀, hlog⟩ := hG L.FormField L.uniformizerIdeal A' S hA' hS hgen C
  refine ⟨s, hs, hU, ?_⟩
  rcases hC with hm | hQ
  · right
    exact ⟨C.c, C.d, C.y, C.W, isLogChart_one_zero_of_rank_zero L.subfieldUniformizer hpi C.r (C.hor hm).1 C.e C.monoid (polytopeMonoid_eq_univ_of_no_vertices C.m hm C.t) C.y C.W a₀ hlog⟩
  · left
    have hQ' : C.monoid = standardSimplexMonoid L.valuation L.subfieldUniformizer C.r := Set.ext hQ
    rw [hQ'] at hlog
    refine ⟨C.r, C.c, C.d, C.e, C.y, C.W, isLogChart_of_change_orderUnit hlog (uniformizer_zero_mem_standardSimplexMonoid (vk := L.valuation) C.r) hpi
      (fun q _ _ => exists_pow_uniformizer_div_mem_standardSimplexMonoid (vk := L.valuation) C.r q) fun R _ => ?_⟩
    show radical R (span R {L.uniformizerForm}) = _
    rw [radical_span_singleton, monomialTerm_zero_exponent]
    rfl

end

theorem exists_finite_cover_semistable_or_genericFiber_of_descent (hH : ExistsEtaleLevelChartAtHorizontalPoint.{u}) (hS : ChartSpecDescends.{u}) {kk : Type u} [Field kk] (g : RankOneBase kk)
    (K : Type u) [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K) (hG : LogChartNearGoodPoint L.valuation) (A : Subalgebra g.vE.integer K)
    (hF : IsFunctionField g K) (hch : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A) (hlev : IsChartDefinedOverForm L A)
    (hver : ∀ R ∈ spec A, IsVertical g R → IsSemistableForm L (L.restrictSubalgebra R)) (hhor : ∀ R ∈ spec A, ¬ IsVertical g R → HasLogCoordinates (groundConstantIdealOnBase g K) R) :
    ∃ t : Set (Subalgebra g.vE.integer K), t.Finite ∧ spec A = (⋃ A' ∈ t, spec A') ∧
      ∀ A' ∈ t, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A' ∧ IsChartDefinedOverForm L A' ∧ (IsSemistableLogChartAt L (L.restrictSubalgebra A') ∨ IsGenericFiberChartAt L (L.restrictSubalgebra A')) := by
  have hB : SpecLocalizationProperties g.vE := specLocalizationProperties_of_isCoherentAtChartsAndPoints g.Eb (isCoherentAtChartsAndPoints_valuation g)
  have hV : VarietyProperties g.vE := varietyProperties g.vE hB (gradedSubalgebraProperties_of_specLocalizationProperties g.vE hB)
  obtain ⟨hch', hsp⟩ := hS kk g g.E₀ K L A hch hlev
  have hloc : ∀ R ∈ spec A, ∃ A' : Subalgebra g.vE.integer K, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A' ∧ IsChartDefinedOverForm L A' ∧ R ∈ spec A' ∧ spec A' ⊆ spec A ∧
      (IsSemistableLogChartAt L (L.restrictSubalgebra A') ∨ IsGenericFiberChartAt L (L.restrictSubalgebra A')) := by
    intro R hR
    by_cases hv : IsVertical g R
    · have hR' : L.restrictSubalgebra R ∈ spec (L.restrictSubalgebra A) := by rw [← hsp]; exact ⟨R, hR, rfl⟩
      obtain ⟨C, hC⟩ := hver R hR hv
      obtain ⟨s, hs, hU, h⟩ := exists_isUnitIn_semistable_or_genericFiber_away L hG _ _ hch' hR' C hC
      have hac := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.UniformizerPowers.isAffineChart_away hch hs (inclusion_ne_zero L hU.2.1)
      refine ⟨away A (L.incl s), hac.1, isChartDefinedOverForm_away L A hlev s, ?_, ?_, ?_⟩
      · rw [hac.2]; exact ⟨hR, isUnitIn_inclusion_of_isUnitIn_restrictSubalgebra L R hU⟩
      · intro R' h'
        rw [hac.2] at h'
        exact h'.1
      · rw [restrictSubalgebra_away_inclusion L A hs hU.2.1]; exact h
    · obtain ⟨A', h1, h2, h3, h4, h5⟩ := hH kk g K L A hF hch hlev hhor R hR hv
      exact ⟨A', h1, h2, h3, h4, Or.inr h5⟩
  choose! 𝒜 h1 h2 h3 h4 h5 using hloc
  obtain ⟨s, hs, hcov⟩ := hV.subcover (W := spec A) (ι := {R // R ∈ spec A}) (fun R => spec (𝒜 R.1)) (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties.isSeparatedVariety_spec hB hch)
    (fun R => ⟨h4 R.1 R.2, fun R' hR' => ⟨𝒜 R.1, h1 R.1 R.2, hR', subset_rfl⟩⟩)
  refine ⟨(fun R : {R // R ∈ spec A} => 𝒜 R.1) '' s, hs.image _, ?_, ?_⟩
  · ext R
    simp only [Set.mem_iUnion, Set.mem_image, exists_prop]
    constructor
    · intro hR
      have hm : R ∈ ⋃ i : {R // R ∈ spec A}, spec (𝒜 i.1) := Set.mem_iUnion.2 ⟨⟨R, hR⟩, h3 R hR⟩
      rw [hcov] at hm
      simp only [Set.mem_iUnion] at hm
      obtain ⟨i, his, hi⟩ := hm
      exact ⟨_, ⟨i, his, rfl⟩, hi⟩
    · rintro ⟨_, ⟨i, -, rfl⟩, hi⟩
      exact h4 i.1 i.2 hi
  · rintro _ ⟨i, -, rfl⟩
    exact ⟨h1 i.1 i.2, h2 i.1 i.2, h5 i.1 i.2⟩

theorem exists_finite_cover_semistable_or_genericFiber {kk : Type u} [Field kk] (g : RankOneBase kk) (K : Type u) [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K)
    (hG : LogChartNearGoodPoint L.valuation) (A : Subalgebra g.vE.integer K) (hF : IsFunctionField g K) (hch : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A) (hlev : IsChartDefinedOverForm L A)
    (hver : ∀ R ∈ spec A, IsVertical g R → IsSemistableForm L (L.restrictSubalgebra R)) (hhor : ∀ R ∈ spec A, ¬ IsVertical g R → HasLogCoordinates (groundConstantIdealOnBase g K) R) :
    ∃ t : Set (Subalgebra g.vE.integer K), t.Finite ∧ spec A = (⋃ A' ∈ t, spec A') ∧
      ∀ A' ∈ t, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A' ∧ IsChartDefinedOverForm L A' ∧ (IsSemistableLogChartAt L (L.restrictSubalgebra A') ∨ IsGenericFiberChartAt L (L.restrictSubalgebra A')) :=
  exists_finite_cover_semistable_or_genericFiber_of_descent existsEtaleLevelChartAtHorizontalPoint (chartSpecDescends_of_adjoin_of_localization FormsOverSubfield.adjoinHasFormOverSubfield FormsOverSubfield.formOfLocalizationEqOverSubfield FormsOverSubfield.existsPrimeLyingOverOverSubfield) g K L hG A hF hch hlev hver hhor

end Desingularization.SemistableReduction.LevelIdeals
