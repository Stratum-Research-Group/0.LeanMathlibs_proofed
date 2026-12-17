import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.TorificIdealWeights
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.GoodOfHorizontalPoint
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators Pointwise
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.GoodOfTorificBlowup
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u

section
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']
  {i : K →ₐ[k] K'} {μ : K'} {M : ℕ} {g : K} {R' : Subalgebra vk.integer K'}

theorem isUnitIn_of_dominates {R₃ R'' : Subalgebra vk.integer K'} (hd : Dominates R'' R₃) {u : K'} (hu : u ∈ R₃)
    (hu' : IsUnitIn R'' u) : IsUnitIn R₃ u := by
  by_contra hn
  exact (hd.2 ⟨hu, hn⟩).2 hu'

theorem algebraMap_mem_radical_of_valuation_lt_one {L : Type u} [Field L] [Algebra k L] (T : Subalgebra vk.integer L) {ϖ ϖ' : k} (hϖ : vk ϖ < 1) (hϖ' : ϖ' ≠ 0) :
    algebraMap k L ϖ ∈ GlobalPrincipalization.radical T {algebraMap k L ϖ'} := by
  rw [mem_radical_singleton]
  have hpos : 0 < vk ϖ' := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff vk).2 hϖ')
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hpos hϖ
  have hc : vk (ϖ ^ n / ϖ') ≤ 1 := by rw [map_div₀, map_pow]; exact div_le_one_of_le₀ hn.le zero_le
  refine ⟨T.algebraMap_mem (⟨ϖ, hϖ.le⟩ : vk.integer), n, algebraMap k L (ϖ ^ n / ϖ'), T.algebraMap_mem (⟨_, hc⟩ : vk.integer), ?_⟩
  rw [← map_pow, ← map_mul, div_mul_cancel₀ _ hϖ']

theorem not_isUnitIn_algebraMap_of_valuation_lt_one {R : Subalgebra vk.integer K'} (hv : ∃ a : k, a ≠ 0 ∧ vk a < 1 ∧ algebraMap k K' a ∈ nonunitsIn R) {b : k}
    (hb : vk b < 1) : ¬ IsUnitIn R (algebraMap k K' b) := by
  obtain ⟨a, ha0, -, haN⟩ := hv
  intro hU
  obtain ⟨-, n, r, hr, e⟩ := mem_radical_singleton.1 (algebraMap_mem_radical_of_valuation_lt_one R hb ha0)
  have ha : algebraMap k K' a ≠ 0 := (map_ne_zero _).2 ha0
  refine haN.2 ⟨haN.1, ha, ?_⟩
  have e2 : (algebraMap k K' a)⁻¹ = r * ((algebraMap k K' b)⁻¹) ^ n := by
    rw [inv_pow, e, mul_inv, ← mul_assoc, mul_inv_cancel₀ (fun h0 => pow_ne_zero n hU.2.1 (by rw [e, h0, zero_mul])), one_mul]
  rw [e2]
  exact R.mul_mem hr (R.pow_mem hU.2.2 n)

theorem term_mk_zero (D : HomogeneousLogCoordinates i μ M g R') (a : k) : term D.χ (a, 0) = algebraMap k K' a := by
  show algebraMap k K' a * D.χ 0 = _
  rw [character_zero D, mul_one]

theorem exists_torificChartMonoid_chart_of_mem_normalizedBlowup (hB : SpecLocalizationProperties vk) (hM1 : Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.PolytopeMonoidFinitelyGenerated.{u}) (hMG : UnramifiedOverMonoidAlgebraIsGoodChart vk) (hTC : TorificMonoidFiniteAndSplitWithConstants vk) (hM : 0 < M)
    (htop : IntermediateField.adjoin k (Set.range i ∪ {μ}) = ⊤) (hgR : i g ∈ R')
    (hvert : ∃ a : k, a ≠ 0 ∧ vk a < 1 ∧ algebraMap k K' a ∈ nonunitsIn R')
    (hbd : ∃ ϖ' : k, ϖ' ≠ 0 ∧ vk ϖ' < 1 ∧ GlobalPrincipalization.radical R' {i g} = GlobalPrincipalization.radical R' {algebraMap k K' ϖ'}) (D : HomogeneousLogCoordinates i μ M g R')
    (A₀ : Subalgebra vk.integer K) (χ₀ : D.wt.ker → K) (hχ₀ : ∀ x, i (χ₀ x) = D.χ x) (hA₀ : GlobalPrincipalization.IsAffineChart A₀)
    (hsp₀ : R'.comap (i.restrictScalars vk.integer) ∈ spec A₀)
    (hU₀ : IsUnramifiedOver (monomialSubalgebra vk χ₀ {x : k × D.wt.ker | (x.1, (x.2 : ExponentLattice D.r D.c)) ∈ extendedExponentMonoid D.vertexMonoid D.c} D.W) A₀)
    (hR'B : R' ∈ spec (adjoinImageAndCharacterTerms i A₀ D.χ (extendedExponentMonoid D.vertexMonoid D.c))) {R'' : Subalgebra vk.integer K'} (hR'' : R'' ∈ normalizedBlowup {R'} (torificIdeal i μ M)) :
    ∃ gl : Fin M → k × ExponentLattice D.r D.c, (∀ l : Fin M, gl l ∈ extendedExponentMonoid D.vertexMonoid D.c ∧ D.wt (gl l).2 = (l : ℕ)) ∧
      (∀ a : k, (a, (0 : ExponentLattice D.r D.c)) ∈ torificChartMonoid vk D.vertexMonoid D.wt gl → vk a ≤ 1) ∧
      GlobalPrincipalization.IsAffineChart (adjoinImageAndCharacterTerms i A₀ D.χ (torificChartMonoid vk D.vertexMonoid D.wt gl)) ∧ R'' ∈ spec (adjoinImageAndCharacterTerms i A₀ D.χ (torificChartMonoid vk D.vertexMonoid D.wt gl)) ∧ R' ≤ R'' ∧
      HasLogCoordinates (principalIdeal (i g)) R'' := by
  obtain ⟨R₀, hR₀, j, hjJ, hj0, N, hN, hRN, hdom⟩ := hR''
  rw [Set.mem_singleton_iff] at hR₀
  subst hR₀
  have hRR : R₀ ≤ R'' := hdom.1
  have hNR : N ≤ R'' := le_of_mem_spec hRN
  have hNn : ∀ x, IsIntegral N x → x ∈ N := fun x hx => by rw [hN] at hx ⊢; exact mem_normalization_of_isIntegral _ hx
  have hXN : Algebra.adjoin vk.integer ((R₀ : Set K') ∪ (fun f => f / j) '' torificIdeal i μ M R₀) ≤ N := hN ▸ le_normalization _
  have hL : IsLocalSubalgebra R'' := (hB.spec_iff.1 hRN).1
  have hj : Submodule.span R'' (torificIdeal i μ M R₀) = Submodule.span R'' {j} := by
    apply le_antisymm
    · rw [Submodule.span_le]
      intro f hf
      rw [SetLike.mem_coe, Submodule.mem_span_singleton]
      exact ⟨⟨f / j, hNR (hXN (Algebra.subset_adjoin (Or.inr ⟨f, hf, rfl⟩)))⟩, div_mul_cancel₀ f hj0⟩
    · rw [Submodule.span_le, Set.singleton_subset_iff]; exact Submodule.subset_span hjJ
  obtain ⟨-, hSex, hrest⟩ := hTC D.r D.c M D.m D.t D.wt D.q D.m₁ D.vert hM D.hq D.hm.1 D.hm.2.1 D.hm.2.2
  choose S _ hS1 hS2 using hSex
  choose gl hgl hgle using exists_span_image_eq_span_singleton D hB hL hRR hj0 hj S hS1 hS2
  have hglp : ∀ l : Fin M, gl l ∈ extendedExponentMonoid D.vertexMonoid D.c ∧ D.wt (gl l).2 = (l : ℕ) := fun l => hS1 _ _ (hgl l)
  have hsub : ∀ l : Fin M, ∀ m ∈ extendedExponentMonoid D.vertexMonoid D.c, D.wt m.2 = (l : ℕ) → term D.χ (m.1 / (gl l).1, m.2 - (gl l).2) ∈ R'' :=
    fun l m hm hw => term_div_mem_of_span_eq_span_singleton D hRR (hS2 _) (hglp l).1.1 (hgle l) hm hw
  have hQ : ∀ x ∈ torificChartMonoid vk D.vertexMonoid D.wt gl, term D.χ x ∈ R'' := fun x hx => term_mem_of_mem_torificChartMonoid D hB hNn hRN hRR gl hsub hx
  have hconst : ∀ a : k, (a, (0 : ExponentLattice D.r D.c)) ∈ torificChartMonoid vk D.vertexMonoid D.wt gl → vk a ≤ 1 := by
    intro a ha
    by_contra hlt
    have hlt' : 1 < vk a := not_le.1 hlt
    have ha0 : a ≠ 0 := by rintro rfl; simp at hlt'
    have hmem : algebraMap k K' a ∈ R'' := by rw [← term_mk_zero D]; exact hQ _ ha
    have hinv : vk a⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hlt'
    obtain ⟨a₁, h1, h2, h3⟩ := hvert
    refine not_isUnitIn_algebraMap_of_valuation_lt_one ⟨a₁, h1, h2, hdom.2 h3⟩ hinv ⟨R''.algebraMap_mem (⟨a⁻¹, hinv.le⟩ : vk.integer),
      (map_ne_zero _).2 (inv_ne_zero ha0), ?_⟩
    rw [map_inv₀, inv_inv]; exact hmem
  obtain ⟨ϖ, hϖ0, hϖ1, hspl, -⟩ := hrest gl hglp hconst
  set A' := adjoinImageAndCharacterTerms i A₀ D.χ (torificChartMonoid vk D.vertexMonoid D.wt gl) with hA'
  have hA₀R : A₀ ≤ R₀.comap (i.restrictScalars vk.integer) := le_of_mem_spec hsp₀
  have hA'R : A' ≤ R'' := by
    apply Algebra.adjoin_le
    rintro _ (⟨a, ha, rfl⟩ | ⟨x, hx, rfl⟩)
    · exact hRR (hA₀R ha)
    · exact hQ x hx
  obtain ⟨h1, e1⟩ := hasWeight_term D D.m₁
  rw [D.hm.2.2, zpow_one] at e1
  obtain ⟨hch, hgood⟩ := hMG D.χ (torificChartMonoid vk D.vertexMonoid D.wt gl) (ϖ, 0) (fun l => i (D.W l)) A' D.char hspl
    (adjoinImageAndCharacterTerms_fg hM1 i (character_zero D) (character_add D) hA₀.1 hspl)
    (isFractionSubalgebra_of_adjoin_eq_top i μ htop A' A₀ hA₀.2.1 (fun a ha => map_mem_adjoinImageAndCharacterTerms i _ _ ha)
      (term_mem_adjoinImageAndCharacterTerms i A₀ D.χ (mem_torificChartMonoid_of_mem_extendedExponentMonoid D.hm.1)) e1 (term_ne_zero D D.hm.1.1))
    (isUnramifiedOver_adjoinImageAndCharacterTerms i χ₀ {x : k × D.wt.ker | (x.1, (x.2 : ExponentLattice D.r D.c)) ∈ extendedExponentMonoid D.vertexMonoid D.c} D.χ (torificChartMonoid vk D.vertexMonoid D.wt gl) D.W A₀ hU₀
      (fun x hx => ⟨(x.1, (x.2 : ExponentLattice D.r D.c)), mem_torificChartMonoid_of_mem_extendedExponentMonoid hx, by unfold term; rw [map_mul, AlgHom.commutes, hχ₀]⟩))
  obtain ⟨R₃, ⟨hR₃, hdom₃⟩, -⟩ := hB.centre hL hA'R
  have hpt := hB.pt ⟨A', hch, hR₃⟩
  have hR₃n : ∀ x, IsIntegral R₃ x → x ∈ R₃ := hpt.2.1
  have hA'3 : A' ≤ R₃ := le_of_mem_spec hR₃
  have hR'3 : R₀ ≤ R₃ := by
    obtain ⟨-, hloc⟩ := hB.spec_iff.1 hR'B
    intro x hx
    obtain ⟨a, ha, b, hb, hub, rfl⟩ := hloc.2 x hx
    have hBA : adjoinImageAndCharacterTerms i A₀ D.χ (extendedExponentMonoid D.vertexMonoid D.c) ≤ A' :=
      Algebra.adjoin_mono (Set.union_subset_union le_rfl (Set.image_mono fun y hy => mem_torificChartMonoid_of_mem_extendedExponentMonoid hy))
    have hb3 : IsUnitIn R₃ b := isUnitIn_of_dominates hdom₃ (hA'3 (hBA hb)) ⟨hRR hub.1, hub.2.1, hRR hub.2.2⟩
    rw [div_eq_mul_inv]; exact R₃.mul_mem (hA'3 (hBA ha)) hb3.2.2
  set P := ∏ l : Fin M, term D.χ (gl l) with hPdef
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => term_ne_zero D (hglp l).1.1
  have hPT : P ∈ torificIdeal i μ M R₀ := by
    apply Submodule.subset_span
    refine ⟨fun l => term D.χ (gl l), fun l => ?_, rfl⟩
    apply Submodule.subset_span
    obtain ⟨g', e'⟩ := hasWeight_term D (gl l)
    refine ⟨D.mem _ (hglp l).1, g', ?_⟩
    show term D.χ (gl l) = _
    rw [e', (hglp l).2, zpow_natCast]
  have hpiece : ∀ l : Fin M, ∀ a ∈ Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.weightIdeal i μ (l : ℕ) R₀, a / term D.χ (gl l) ∈ R₃ := by
    intro l
    apply div_mem_of_mem_span hR'3
    rintro f ⟨hf, g', rfl⟩
    have hf' := D.span (l : ℕ) _ hf ⟨g', by rw [zpow_natCast]⟩
    refine div_mem_of_mem_span (fun x hx => ?_) ?_ _ hf'
    · obtain ⟨y, hy, rfl⟩ := hx; exact hR'3 hy
    · rintro _ ⟨x, hx, hw, rfl⟩
      rw [← term_div]
      apply hA'3
      apply term_mem_adjoinImageAndCharacterTerms
      exact div_sub_mem_torificChartMonoid hx hw
  have hdivP : ∀ f ∈ torificIdeal i μ M R₀, f / P ∈ R₃ := by
    apply div_mem_of_mem_span hR'3
    rintro _ ⟨a, ha, rfl⟩
    rw [hPdef, ← Finset.prod_div_distrib]
    exact prod_mem fun l _ => hpiece l _ (ha l)
  have hu3 : j / P ∈ R₃ := hdivP j hjJ
  have hPj : P / j ∈ R'' := by
    have : P ∈ Submodule.span R'' {j} := hj ▸ Submodule.subset_span hPT
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 this
    rw [← hr, Subalgebra.smul_def, smul_eq_mul, mul_div_cancel_right₀ _ hj0]; exact r.2
  have huU : IsUnitIn R₃ (j / P) := by
    refine isUnitIn_of_dominates hdom₃ hu3 ⟨hdom₃.1 hu3, div_ne_zero hj0 hP0, ?_⟩
    rw [inv_div]; exact hPj
  have hX3 : Algebra.adjoin vk.integer ((R₀ : Set K') ∪ (fun f => f / j) '' torificIdeal i μ M R₀) ≤ R₃ := by
    apply Algebra.adjoin_le
    rintro _ (hx | ⟨f, hf, rfl⟩)
    · exact hR'3 hx
    · have e : f / j = f / P * (j / P)⁻¹ := by field_simp
      show f / j ∈ R₃
      rw [e]; exact R₃.mul_mem (hdivP f hf) huU.2.2
  have hN3 : N ≤ R₃ := hN ▸ normalization_le hX3 hR₃n
  have hR''3 : R'' ∈ spec R₃ := hB.mid hRN hN3 hdom₃.1
  have heq : R'' = R₃ := (hB.centre hL hdom₃.1).unique ⟨hR''3, le_rfl, subset_rfl⟩ ⟨hB.self hpt.1, hdom₃⟩
  rw [← heq] at hR₃
  refine ⟨gl, hglp, hconst, hch, hR₃, hRR, hgood R'' hR₃ _ ?_⟩
  show GlobalPrincipalization.radical R'' (span R'' {i g}) = _
  rw [radical_span, term_mk_zero D]
  obtain ⟨ϖ', hϖ'0, hϖ'1, hbd⟩ := hbd
  apply radical_singleton_eq_of_mem
  · have : i g ∈ GlobalPrincipalization.radical R₀ {i g} := mem_radical_singleton_self hgR
    rw [hbd] at this
    exact mem_radical_singleton_trans (radical_mono hRR this) (algebraMap_mem_radical_of_valuation_lt_one R'' hϖ'1 hϖ0)
  · have : algebraMap k K' ϖ' ∈ GlobalPrincipalization.radical R₀ {algebraMap k K' ϖ'} :=
      mem_radical_singleton_self (R₀.algebraMap_mem (⟨ϖ', hϖ'1.le⟩ : vk.integer))
    rw [← hbd] at this
    exact mem_radical_singleton_trans (algebraMap_mem_radical_of_valuation_lt_one R'' hϖ1 hϖ'0) (radical_mono hRR this)

end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.GoodOfTorificBlowup
