import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.ProductChartRefinement
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.ToricChartAdjoin
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.HenselRootMonomial
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.HenselizationDescentProperties
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.UniformizationReduction.LaurentMonomials.ModelSubalgebraCoordinates
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.UniformizationReduction.ResidueIndependence.RationalRankResidueTrdeg
noncomputable section

open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.ProductChartsFromDecompositions
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.ProductCharts Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.MonomialDenominators

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem isAlgClosedNontrivialCountableValued_of_chart {K : IntermediateField k Ω} (C : ValuationChart w K)
    (hw : (∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) ∨ Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued (w.comap (algebraMap k Ω))) :
    Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued (w.comap (algebraMap k Ω)) := by
  rcases hw with h | h
  · exact absurd (h C.π C.pi_ne) (ne_of_lt C.pi_lt)
  · exact h

theorem le_numBoundaryCoord_of_valuesMulIndependent (hw : (∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) ∨ Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued (w.comap (algebraMap k Ω)))
    (hA : AbhyankarInequality k Ω w) (hR : RatRankResTrdegOfGaussExtension k Ω w) {K : IntermediateField k Ω} (C : ValuationChart w K) {a : Ω}
    (hG : IsGaussVariable w K a) (hold : ∃ n : ℕ, 0 < n ∧ ∃ h ∈ K, w a ^ n = w h) :
    ∀ (m : ℕ) (z : Fin m → Ω), (∀ j, z j ∈ (K ⊔ k⟮a⟯ : IntermediateField k Ω)) → ValuesMulIndependent k w z → m ≤ C.r := by
  intro m z hz hVI
  have hK := C.essFiniteType
  have hK' : Algebra.EssFiniteType k (K ⊔ k⟮a⟯ : IntermediateField k Ω) := HenselianInvariance.essFiniteType_sup hK a
  obtain ⟨-, -, hc2⟩ := hR K a hK hG
  have h2 := le_rationalRank hw hA hK' hz hVI
  rw [(hc2 hold).1, ← C.r_eq] at h2
  exact h2

open Classical in
def prescribedMonomials {K : IntermediateField k Ω} (C : ValuationChart w K) : Finset (k × (Fin C.r → ℤ) × ℤ) :=
  insert (C.π, (fun _ : Fin C.r => (-1 : ℤ)), (0 : ℤ)) (Finset.univ.image fun i : Fin C.r => ((1 : k), (Pi.single i (1 : ℤ) : Fin C.r → ℤ), (0 : ℤ)))

theorem prescribedMonomials_ne_zero_and_lt_one {K : IntermediateField k Ω} (C : ValuationChart w K) {a : Ω} :
    ∀ m ∈ prescribedMonomials C, m.1 ≠ 0 ∧ w (algebraMap k Ω m.1 * laurentMonomial C.x m.2.1 * a ^ m.2.2) < 1 := by
  classical
  intro m hm
  unfold prescribedMonomials at hm
  rcases Finset.mem_insert.1 hm with rfl | hm
  · refine ⟨C.pi_ne, ?_⟩
    have hx0 : algebraMap k Ω C.π * laurentMonomial C.x (fun _ => -1) = C.x0 := by
      have hx : ∀ i, C.x i ≠ 0 := C.valIndep.1
      rw [← C.prod_eq]
      simp only [laurentMonomial, zpow_neg, zpow_one]
      rw [mul_assoc, ← Finset.prod_mul_distrib]
      simp [hx]
    simpa [hx0] using C.x0_mem.2
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hm
    refine ⟨one_ne_zero, ?_⟩
    simpa [laurentMonomial_single] using (C.x_mem i).2

theorem algebraMap_pi_mul_laurentMonomial_eq_complementCoord {K : IntermediateField k Ω} (C : ValuationChart w K) :
    algebraMap k Ω C.π * laurentMonomial C.x (fun _ => -1) = C.x0 := by
  have hx : ∀ i, C.x i ≠ 0 := C.valIndep.1
  rw [← C.prod_eq]
  simp only [laurentMonomial, zpow_neg, zpow_one]
  rw [mul_assoc, ← Finset.prod_mul_distrib]
  simp [hx]

open Classical in
def adjoinedCoordinates {r : ℕ} (x0' : Ω) (x' : Fin r → Ω) : Finset Ω := insert x0' (Finset.univ.image x')

theorem mem_adjoinedCoordinates {r : ℕ} {x0' : Ω} {x' : Fin r → Ω} {z : Ω} :
    z ∈ (adjoinedCoordinates x0' x' : Set Ω) ↔ z = x0' ∨ ∃ i, x' i = z := by
  classical
  simp [adjoinedCoordinates]

theorem residuesAlgebraicIndependent_snoc_residueCoord {K : IntermediateField k Ω} (C : ValuationChart w K) {a : Ω} (hG : IsGaussVariable w K a)
    {e : ℕ} {ν : Fin C.r → ℤ} {γ : k} {ζ : Ω} (he : 0 < e) (hγ : γ ≠ 0)
    (hζ : ζ = a ^ e / (algebraMap k Ω γ * laurentMonomial C.x ν)) (hζ1 : w ζ = 1) :
    ResiduesAlgebraicIndependent k w (Fin.snoc (α := fun _ => Ω) C.W ζ) := by
  set h : Ω := (algebraMap k Ω γ * laurentMonomial C.x ν)⁻¹ with hh
  have hhK : h ∈ K := by
    refine inv_mem (mul_mem (IntermediateField.algebraMap_mem K γ) ?_)
    exact prod_mem fun i _ => zpow_mem (C.mem_field_of_mem_ring (C.x_mem i).1) _
  have hζ' : ζ = a ^ e * h := by rw [hζ, div_eq_mul_inv]
  refine residuesAlgebraicIndependent_snoc C.resIndep (fun l => C.mem_field_of_mem_ring (C.W_mem l)) (fun l => C.valuation_le_one (C.W_mem l)) hζ1 ?_
  intro H hH i
  rw [hζ'] at hζ1 ⊢
  exact valuation_coeff_le_eval_pow_mul hG he hhK hζ1 H hH i

theorem sup_adjoin_eq_sup_adjoin_adjoinedCoordinates {K : IntermediateField k Ω} {a x0' ζ : Ω} {r : ℕ} {x' : Fin r → Ω}
    (hζF : ζ ∈ (K ⊔ k⟮a⟯ : IntermediateField k Ω)) (hx0F : x0' ∈ (K ⊔ k⟮a⟯ : IntermediateField k Ω))
    (hx'F : ∀ i, x' i ∈ (K ⊔ k⟮a⟯ : IntermediateField k Ω))
    (haG : ∃ (γ' : k) (α : Fin r → ℤ) (β : ℤ), a = algebraMap k Ω γ' * laurentMonomial x' α * ζ ^ β) :
    (K ⊔ k⟮a⟯ : IntermediateField k Ω) = K ⊔ IntermediateField.adjoin k (insert ζ (adjoinedCoordinates x0' x' : Set Ω)) := by
  apply le_antisymm
  · refine sup_le le_sup_left (IntermediateField.adjoin_simple_le_iff.2 ?_)
    obtain ⟨γ', α, β, hae⟩ := haG
    have hA : ∀ z ∈ insert ζ (adjoinedCoordinates x0' x' : Set Ω), z ∈ (K ⊔ IntermediateField.adjoin k (insert ζ (adjoinedCoordinates x0' x' : Set Ω))) :=
      fun z hz => (le_sup_right : IntermediateField.adjoin k _ ≤ _) (IntermediateField.subset_adjoin k _ hz)
    rw [hae]
    exact mul_mem (mul_mem (IntermediateField.algebraMap_mem _ _) (Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.MonomialDenominators.laurentMonomial_mem _ (fun i =>
      hA _ (Set.mem_insert_of_mem _ (mem_adjoinedCoordinates.2 (Or.inr ⟨i, rfl⟩)))) _)) (zpow_mem (hA _ (Set.mem_insert _ _)) _)
  · refine sup_le le_sup_left (IntermediateField.adjoin_le_iff.2 ?_)
    rintro z (rfl | hz)
    · exact hζF
    · rcases mem_adjoinedCoordinates.1 hz with rfl | ⟨i, rfl⟩
      · exact hx0F
      · exact hx'F i

theorem memIdealSpanSupMaximalIdealOfBase_of_eq_mul {R : Subalgebra (groundValuationRing k w) Ω} {ι : Type} [Fintype ι] (z : ι → Ω) {f g : Ω} {ϖ : k}
    (hϖ : w (algebraMap k Ω ϖ) < 1) (hg : g ∈ R) (hf : f = algebraMap k Ω ϖ * g) : MemIdealSpanSupMaximalIdealOfBase R z f :=
  ⟨ϖ, g, 0, hϖ, hg, fun _ => zero_mem _, by simp [hf]⟩

theorem memIdealSpanSupMaximalIdealOfBase_self {R : Subalgebra (groundValuationRing k w) Ω} {ι : Type} [Fintype ι] [DecidableEq ι] (z : ι → Ω) (i : ι) :
    MemIdealSpanSupMaximalIdealOfBase R z (z i) :=
  ⟨0, 0, Pi.single i 1, by simp, zero_mem _, fun j => by
    by_cases h : j = i
    · subst h; simp
    · simp [h], by simp [Pi.single_apply]⟩

theorem exists_valuationChart_sup_adjoin_of_decomposition (hw : (∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) ∨ Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued (w.comap (algebraMap k Ω)))
    (hA : AbhyankarInequality k Ω w) (hR : RatRankResTrdegOfGaussExtension k Ω w) (hT : ChartExtendsTranscendentalResidue k Ω w)
    {K : IntermediateField k Ω} (C : ValuationChart w K) {a : Ω} (hG : IsGaussVariable w K a)
    (hold : ∃ n : ℕ, 0 < n ∧ ∃ h ∈ K, w a ^ n = w h)
    {e : ℕ} {ν : Fin C.r → ℤ} {γ π' ϖ : k} {x0' : Ω} {x' : Fin C.r → Ω} {ζ : Ω}
    (he : 0 < e) (hγ : γ ≠ 0) (hζ : ζ = a ^ e / (algebraMap k Ω γ * laurentMonomial C.x ν)) (hζ1 : w ζ = 1)
    (hπ' : π' ≠ 0) (hπ'1 : w (algebraMap k Ω π') < 1) (hprod : x0' * ∏ i, x' i = algebraMap k Ω π')
    (hx0' : w x0' < 1) (hϖ1 : w (algebraMap k Ω ϖ) < 1)
    (hx' : ∀ i, w (x' i) < 1 ∧ ∃ (γ' : k) (a' : Fin C.r → ℤ) (n : ℤ), γ' ≠ 0 ∧
        x' i = algebraMap k Ω γ' * laurentMonomial C.x a' * a ^ n)
    (hVI' : ValuesMulIndependent k w x')
    (hdec : ∀ (a' : Fin C.r → ℤ) (n : ℤ), ∃ (γ' : k) (α : Fin C.r → ℤ) (β : ℤ), γ' ≠ 0 ∧
        laurentMonomial C.x a' * a ^ n = algebraMap k Ω γ' * laurentMonomial x' α * ζ ^ β ∧
        ((∃ c : k, c ≠ 0 ∧ w (laurentMonomial C.x a' * a ^ n) = w (algebraMap k Ω c)) → α = 0 ∧ n = e * β))
    (hΛ : ∀ m ∈ prescribedMonomials C, ∃ (γ' : k) (α : Fin C.r → ℤ) (β : ℤ), γ' ≠ 0 ∧
        algebraMap k Ω m.1 * laurentMonomial C.x m.2.1 * a ^ m.2.2 = algebraMap k Ω γ' * laurentMonomial x' α * ζ ^ β ∧
        ∃ g ∈ Desingularization.SemistableReduction.TerminalPresentations.ChartDescent.modelSubalgebra (k := k) w x0' x', algebraMap k Ω γ' * laurentMonomial x' α = algebraMap k Ω ϖ * g) :
    ∃ C' : ValuationChart w (K ⊔ k⟮a⟯),
      C'.R = localizationAtCenterSubalgebra w (C.R ⊔ Algebra.adjoin (groundValuationRing k w) (insert ζ (adjoinedCoordinates x0' x' : Set Ω))) ∧ C'.HasParameters x' C.y ∧
      C'.HasResidueCoordinates (Fin.snoc (α := fun _ => Ω) C.W ζ) ∧ C'.HasPiAndComplementaryParameter π' x0' := by
  classical
  have ha : a ≠ 0 := hG.1
  have hK := C.essFiniteType
  obtain ⟨htr, -, hc2⟩ := hR K a hK hG
  obtain ⟨hrk, hres⟩ := hc2 hold
  set R' := localizationAtCenterSubalgebra w (C.R ⊔ Algebra.adjoin (groundValuationRing k w) (insert ζ (adjoinedCoordinates x0' x' : Set Ω))) with hR'
  have hCR : C.R ≤ R' := le_sup_left.trans (le_centerSubalgebra _)
  have hadj : ∀ z ∈ insert ζ (adjoinedCoordinates x0' x' : Set Ω), z ∈ R' := fun z hz =>
    le_centerSubalgebra _ ((le_sup_right : Algebra.adjoin (groundValuationRing k w) _ ≤ _) (Algebra.subset_adjoin hz))
  have hζR : ζ ∈ R' := hadj _ (Set.mem_insert _ _)
  have hx0R : x0' ∈ R' := hadj _ (Set.mem_insert_of_mem _ (mem_adjoinedCoordinates.2 (Or.inl rfl)))
  have hx'R : ∀ i, x' i ∈ R' := fun i => hadj _ (Set.mem_insert_of_mem _ (mem_adjoinedCoordinates.2 (Or.inr ⟨i, rfl⟩)))
  have hζpow : ∀ n : ℤ, ζ ^ n ∈ R' := Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.MonomialDenominators.zpow_mem_of_inv_mem hζR (inv_mem_centerSubalgebra hζR hζ1)
  have hTp : Desingularization.SemistableReduction.TerminalPresentations.ChartDescent.modelSubalgebra (k := k) w x0' x' ≤ R' := Algebra.adjoin_le (by
    rintro z (rfl | ⟨i, rfl⟩)
    · exact hx0R
    · exact hx'R i)
  have hΛR : ∀ m ∈ prescribedMonomials C, MemIdealSpanSupMaximalIdealOfBase R' (maxIdealGenerators x0' x' C.y) (algebraMap k Ω m.1 * laurentMonomial C.x m.2.1 * a ^ m.2.2) := by
    intro m hm
    obtain ⟨γ', α, β, -, h1, g, hg, h2⟩ := hΛ m hm
    exact memIdealSpanSupMaximalIdealOfBase_of_eq_mul _ hϖ1 (mul_mem (hTp hg) (hζpow β)) (by rw [h1, h2, mul_assoc])
  have hxF : ∀ i, C.x i ∈ (K ⊔ k⟮a⟯ : IntermediateField k Ω) := fun i =>
    (le_sup_left : K ≤ K ⊔ k⟮a⟯) (C.mem_field_of_mem_ring (C.x_mem _).1)
  have haF : a ∈ (K ⊔ k⟮a⟯ : IntermediateField k Ω) :=
    (le_sup_right : k⟮a⟯ ≤ K ⊔ k⟮a⟯) (mem_adjoin_simple_self k a)
  have hx'F : ∀ i, x' i ∈ (K ⊔ k⟮a⟯ : IntermediateField k Ω) := by
    intro i
    obtain ⟨-, γ', a', n, -, hx⟩ := hx' i
    rw [hx]
    exact mul_mem (mul_mem (IntermediateField.algebraMap_mem _ _) (Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.MonomialDenominators.laurentMonomial_mem _ hxF _)) (zpow_mem haF _)
  have hKeq := sup_adjoin_eq_sup_adjoin_adjoinedCoordinates (K := K) (a := a) (ζ := ζ) (x0' := x0') (x' := x')
    (by rw [hζ]; exact div_mem (pow_mem haF _) (mul_mem (IntermediateField.algebraMap_mem _ _) (Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.MonomialDenominators.laurentMonomial_mem _ hxF _)))
    (by
      have hne : ∏ i, x' i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hVI'.1 i
      rw [eq_div_of_mul_eq hne hprod]
      exact div_mem (IntermediateField.algebraMap_mem _ _) (prod_mem fun i _ => hx'F i))
    hx'F (by
      obtain ⟨γ', α, β, -, h, -⟩ := hdec 0 1
      exact ⟨γ', α, β, by simpa [laurentMonomial] using h⟩)
  have hxy : ∀ o, MemIdealSpanSupMaximalIdealOfBase R' (maxIdealGenerators x0' x' C.y) (C.maxIdealGenerators o) := by
    rintro (⟨⟩ | i | j)
    · have := hΛR _ (Finset.mem_insert_self _ _)
      simpa [algebraMap_pi_mul_laurentMonomial_eq_complementCoord C, ValuationChart.maxIdealGenerators] using this
    · have := hΛR ((1 : k), (Pi.single i (1 : ℤ) : Fin C.r → ℤ), (0 : ℤ))
        (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩))
      simpa [laurentMonomial_single, ValuationChart.maxIdealGenerators, ValuationChart.parameters] using this
    · exact memIdealSpanSupMaximalIdealOfBase_self (R := R') (maxIdealGenerators x0' x' C.y) (Sum.inr (Sum.inr j))
  obtain ⟨C', h1, h2, h3, h4⟩ := hT K (K ⊔ k⟮a⟯) C (adjoinedCoordinates x0' x') ζ C.r C.c π' x0' x' C.y R' hKeq rfl
    (fun z hz => by
      rcases mem_adjoinedCoordinates.1 (Finset.mem_coe.2 hz) with rfl | ⟨i, rfl⟩
      · exact hx0'.le
      · exact (hx' i).1.le)
    hπ' hπ'1 hprod ⟨hx0R, hx0'⟩ (fun i => ⟨hx'R i, (hx' i).1⟩) (fun j => ⟨hCR (C.y_mem j).1, (C.y_mem j).2⟩)
    (fun z hz => by
      rcases mem_adjoinedCoordinates.1 (Finset.mem_coe.2 hz) with rfl | ⟨i, rfl⟩
      · exact memIdealSpanSupMaximalIdealOfBase_self (R := R') (maxIdealGenerators z x' C.y) (Sum.inl ())
      · exact memIdealSpanSupMaximalIdealOfBase_self (R := R') (maxIdealGenerators x0' x' C.y) (Sum.inr (Sum.inl i)))
    hxy (residuesAlgebraicIndependent_snoc_residueCoord C hG he hγ hζ hζ1) hVI' (by rw [hrk, ← C.r_eq]) (by rw [hres, C.s_eq])
    (by rw [trdeg_sup_adjoin_of_transcendental htr, ← C.dim_eq]; push_cast; ring)
  exact ⟨C', h1, h2, h3, h4⟩

theorem isMonomial_of_eq_const_mul_laurentMonomial {L : IntermediateField k Ω} {C' : ValuationChart w L} {r c : ℕ} {x' : Fin r → Ω} {y' : Fin c → Ω}
    (hxy : C'.HasParameters x' y') {ζ : Ω} (hζR : ζ ∈ C'.R) (hζ1 : w ζ = 1) {ψ : Ω} {γ' : k} {α : Fin r → ℤ} {β : ℤ}
    (hγ' : γ' ≠ 0) (h : ψ = algebraMap k Ω γ' * laurentMonomial x' α * ζ ^ β) : C'.IsMonomial ψ :=
  (hxy.isMonomial_iff).2 ⟨γ', hγ', ζ ^ β, Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.ProductCharts.zpow_mem_of_inv_mem hζR (C'.inv_mem_of_valuation_eq_one hζR hζ1) β, by rw [map_zpow₀, hζ1, one_zpow],
    α, by rw [h]; ring⟩

theorem hasMonomialDenominator_algebraMap {L : IntermediateField k Ω} (C' : ValuationChart w L) (B : Subalgebra (groundValuationRing k w) Ω) {c : k} (hc : c ≠ 0) :
    C'.HasMonomialDenominator B (algebraMap k Ω c) := by
  rcases le_or_gt (w (algebraMap k Ω c)) 1 with h | h
  · exact ValuationChart.HasMonomialDenominator.of_mem (ValuationLeOneSubalgebra.algebraMap_mem_of_valuation_le_one B h)
  · have hi : w (algebraMap k Ω c⁻¹) ≤ 1 := by
      rw [map_inv₀, map_inv₀]; exact inv_le_one_of_one_le₀ h.le
    have := ValuationChart.HasMonomialDenominator.div (C := C') (ValuationChart.HasMonomialDenominator.of_mem (one_mem B)) (ValuationChart.HasMonomialDenominator.of_mem (ValuationLeOneSubalgebra.algebraMap_mem_of_valuation_le_one B hi))
      (C'.isMonomial_algebraMap (inv_ne_zero hc))
    rwa [map_inv₀, one_div, inv_inv] at this

theorem zpow_mem_of_isMonomial {L : IntermediateField k Ω} (C' : ValuationChart w L) {B D : Subalgebra (groundValuationRing k w) Ω}
    (hD : ∀ f, C'.HasMonomialDenominator B f ↔ f ∈ D) {g : Ω} (hg : g ∈ D) (hm : C'.IsMonomial g) (n : ℤ) : g ^ n ∈ D := by
  rcases n with n | n
  · rw [Int.ofNat_eq_natCast, zpow_natCast]; exact pow_mem hg _
  · rw [zpow_negSucc, inv_eq_one_div]
    exact (hD _).1 (ValuationChart.HasMonomialDenominator.div (ValuationChart.HasMonomialDenominator.of_mem (one_mem _)) ((hD _).2 (pow_mem hg _)) (hm.pow _))

theorem hasMonomialDenominator_sup_adjoin_of_hasMonomialDenominatorsOver (hw : (∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) ∨ Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued (w.comap (algebraMap k Ω)))
    (hA : AbhyankarInequality k Ω w) (hR : RatRankResTrdegOfGaussExtension k Ω w) (hT : ChartExtendsTranscendentalResidue k Ω w)
    {K : IntermediateField k Ω} (C : ValuationChart w K) {a : Ω} (hG : IsGaussVariable w K a)
    (hold : ∃ n : ℕ, 0 < n ∧ ∃ h ∈ K, w a ^ n = w h)
    {e : ℕ} {ν : Fin C.r → ℤ} {γ π' ϖ : k} {x0' : Ω} {x' : Fin C.r → Ω} {ζ : Ω}
    (he : 0 < e) (hγ : γ ≠ 0) (hζ : ζ = a ^ e / (algebraMap k Ω γ * laurentMonomial C.x ν)) (hζ1 : w ζ = 1)
    (hπ' : π' ≠ 0) (hπ'1 : w (algebraMap k Ω π') < 1) (hprod : x0' * ∏ i, x' i = algebraMap k Ω π')
    (hx0' : w x0' < 1) (hϖ1 : w (algebraMap k Ω ϖ) < 1)
    (hx' : ∀ i, w (x' i) < 1 ∧ ∃ (γ' : k) (a' : Fin C.r → ℤ) (n : ℤ), γ' ≠ 0 ∧
        x' i = algebraMap k Ω γ' * laurentMonomial C.x a' * a ^ n)
    (hVI' : ValuesMulIndependent k w x')
    (hdec : ∀ (a' : Fin C.r → ℤ) (n : ℤ), ∃ (γ' : k) (α : Fin C.r → ℤ) (β : ℤ), γ' ≠ 0 ∧
        laurentMonomial C.x a' * a ^ n = algebraMap k Ω γ' * laurentMonomial x' α * ζ ^ β ∧
        ((∃ c : k, c ≠ 0 ∧ w (laurentMonomial C.x a' * a ^ n) = w (algebraMap k Ω c)) → α = 0 ∧ n = e * β))
    (hΛ : ∀ m ∈ prescribedMonomials C, ∃ (γ' : k) (α : Fin C.r → ℤ) (β : ℤ), γ' ≠ 0 ∧
        algebraMap k Ω m.1 * laurentMonomial C.x m.2.1 * a ^ m.2.2 = algebraMap k Ω γ' * laurentMonomial x' α * ζ ^ β ∧
        ∃ g ∈ Desingularization.SemistableReduction.TerminalPresentations.ChartDescent.modelSubalgebra (k := k) w x0' x', algebraMap k Ω γ' * laurentMonomial x' α = algebraMap k Ω ϖ * g)
    (C' : ValuationChart w (K ⊔ k⟮a⟯)) (h1 : C'.R = localizationAtCenterSubalgebra w (C.R ⊔ Algebra.adjoin (groundValuationRing k w) (insert ζ (adjoinedCoordinates x0' x' : Set Ω))))
    (h2 : C'.HasParameters x' C.y) (haM : C'.IsMonomial a) (hxM : ∀ i, C'.IsMonomial (C.x i)) (hx'M : ∀ i, C'.IsMonomial (x' i)) :
    ∀ A, C.HasMonomialDenominatorsOver A → ∀ f ∈ C'.R, C'.HasMonomialDenominator (A ⊔ Algebra.adjoin (groundValuationRing k w) {a}) f := by
  intro A hA f hf
  obtain ⟨D, hAD, hD⟩ := C'.exists_subalgebra_mem_iff_hasMonomialDenominator (A ⊔ Algebra.adjoin (groundValuationRing k w) {a})
  have hCR : C.R ≤ C'.R := by rw [h1]; exact le_sup_left.trans (le_centerSubalgebra _)
  have hCD : ∀ f ∈ C.R, f ∈ D := fun f hf => (hD f).2
    (ValuationChart.HasMonomialDenominator.of_ring_le (C := C) hCR hxM le_sup_left (hA.2 f hf))
  have haD : a ∈ D := hAD ((le_sup_right : Algebra.adjoin (groundValuationRing k w) {a} ≤ _) (Algebra.subset_adjoin rfl))
  have hcD : ∀ c : k, c ≠ 0 → algebraMap k Ω c ∈ D := fun c hc => (hD _).2 (hasMonomialDenominator_algebraMap C' _ hc)
  have hmonD : ∀ α : Fin C.r → ℤ, laurentMonomial C.x α ∈ D := fun α => prod_mem fun i _ =>
    zpow_mem_of_isMonomial C' (fun f => (hD f).symm) (hCD _ (C.x_mem i).1) (hxM i) _
  have hmonM : ∀ α : Fin C.r → ℤ, C'.IsMonomial (laurentMonomial C.x α) := fun α => ValuationChart.IsMonomial.prod _ fun i _ => (hxM i).zpow _
  have hx'D : ∀ i, x' i ∈ D := by
    intro i
    obtain ⟨-, γ', a', n, hγ', hx⟩ := hx' i
    rw [hx]
    exact mul_mem (mul_mem (hcD γ' hγ') (hmonD a')) (zpow_mem_of_isMonomial C' (fun f => (hD f).symm) haD haM n)
  have hζD : ζ ∈ D := by
    rw [hζ]
    exact (hD _).2 (ValuationChart.HasMonomialDenominator.div ((hD _).1 (pow_mem haD e)) ((hD _).1 (mul_mem (hcD γ hγ) (hmonD ν)))
      ((C'.isMonomial_algebraMap hγ).mul (hmonM ν)))
  have hx0D : x0' ∈ D := by
    have hne : ∏ i, x' i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hVI'.1 i
    rw [eq_div_of_mul_eq hne hprod]
    exact (hD _).2 (ValuationChart.HasMonomialDenominator.div ((hD _).1 (hcD π' hπ')) ((hD _).1 (prod_mem fun i _ => hx'D i))
      (ValuationChart.IsMonomial.prod _ fun i _ => hx'M i))
  have hle : C.R ⊔ Algebra.adjoin (groundValuationRing k w) (insert ζ (adjoinedCoordinates x0' x' : Set Ω)) ≤ D := by
    refine sup_le (fun f hf => hCD f hf) (Algebra.adjoin_le ?_)
    rintro z (rfl | hz)
    · exact hζD
    · rcases mem_adjoinedCoordinates.1 hz with rfl | ⟨i, rfl⟩
      · exact hx0D
      · exact hx'D i
  have hBR : C.R ⊔ Algebra.adjoin (groundValuationRing k w) (insert ζ (adjoinedCoordinates x0' x' : Set Ω)) ≤ C'.R := by rw [h1]; exact le_centerSubalgebra _
  rw [h1] at hf
  obtain ⟨g, hg, h, hh, hh1, rfl⟩ := mem_centerSubalgebra.1 hf
  exact ValuationChart.HasMonomialDenominator.div ((hD g).1 (hle hg)) ((hD h).1 (hle hh)) (C'.isMonomial_of_valuation_eq_one (hBR hh) hh1)

theorem derivation_const_mul_div_eq {L : IntermediateField k Ω} (D : Derivation k L Ω) {c : k} (hc : c ≠ 0) {g : L} (hg : g ≠ 0) :
    D (algebraMap k L c * g) / ((algebraMap k L c * g : L) : Ω) = D g / (g : Ω) := by
  have hc' : algebraMap k L c ≠ 0 := (_root_.map_ne_zero _).2 hc
  rw [Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.ProductCharts.logDeriv_mul D hc' hg, Derivation.map_algebraMap, zero_div, zero_add]

theorem laurentMonomial_sum {ι κ : Type} [Fintype ι] [Fintype κ] {u : ι → Ω} (hu : ∀ i, u i ≠ 0) (f : κ → ι → ℤ) :
    laurentMonomial u (∑ l, f l) = ∏ l, laurentMonomial u (f l) := by
  classical
  suffices h : ∀ s : Finset κ, laurentMonomial u (∑ l ∈ s, f l) = ∏ l ∈ s, laurentMonomial u (f l) from h _
  intro s
  induction s using Finset.induction_on with
  | empty => simp [laurentMonomial_zero]
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.prod_insert hj, laurentMonomial_add hu, ih]

theorem prod_zpow_const_mul_laurentMonomial {ι κ : Type} [Fintype ι] [Fintype κ] {u : ι → Ω} (hu : ∀ i, u i ≠ 0) (c : κ → k)
    (m : κ → ι → ℤ) (b : κ → ℤ) :
    ∏ l, (algebraMap k Ω (c l) * laurentMonomial u (m l)) ^ b l = algebraMap k Ω (∏ l, c l ^ b l) * laurentMonomial u (∑ l, b l • m l) := by
  rw [laurentMonomial_sum hu]
  simp only [mul_zpow, Finset.prod_mul_distrib, map_prod, map_zpow₀, laurentMonomial_zsmul]

theorem eq_zero_of_laurentMonomial_prependFrame_eq_algebraMap {K : IntermediateField k Ω} (C : ValuationChart w K) {a : Ω} (ha : a ≠ 0) (htr : Transcendental K a)
    (m : Option (Fin C.r) → ℤ) {c : k} (hc : c ≠ 0) (h : laurentMonomial (prependFrame C a) m = algebraMap k Ω c) : m = 0 := by
  have hsplit : laurentMonomial (prependFrame C a) m = a ^ m none * laurentMonomial C.x (fun i => m (some i)) := by
    simp [laurentMonomial, Fintype.prod_option, prependFrame]
  have hx0 : laurentMonomial C.x (fun i => m (some i)) ≠ 0 := laurentMonomial_ne_zero C.valIndep.1 _
  have hm0 : m none = 0 := by
    by_contra hne
    have hk : a ^ m none ∈ K := by
      have : a ^ m none = algebraMap k Ω c / laurentMonomial C.x (fun i => m (some i)) := by
        rw [← h, hsplit, mul_div_cancel_right₀ _ hx0]
      rw [this]
      exact div_mem (IntermediateField.algebraMap_mem K c) (prod_mem fun i _ => zpow_mem (C.mem_field_of_mem_ring (C.x_mem i).1) _)
    have hk' : a ^ (m none).natAbs ∈ K := by
      rcases Int.natAbs_eq (m none) with e | e
      · rw [← zpow_natCast, ← e]; exact hk
      · rw [← zpow_natCast, show ((m none).natAbs : ℤ) = -m none by omega, zpow_neg]; exact inv_mem hk
    exact htr (IsAlgebraic.of_pow (Int.natAbs_pos.2 hne) (isAlgebraic_algebraMap (⟨_, hk'⟩ : K)))
  have hx : laurentMonomial C.x (fun i => m (some i)) = algebraMap k Ω c := by rw [← h, hsplit, hm0, zpow_zero, one_mul]
  have h2 := C.valIndep.2 (fun i => m (some i)) c hc (by
    rw [Valuation.comap_apply, ← hx]; simp [laurentMonomial, map_prod, map_zpow₀])
  funext o
  rcases o with _ | i
  · exact hm0
  · exact congrFun h2 i

theorem isUnit_det_exponentMatrix (hw : (∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) ∨ Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued (w.comap (algebraMap k Ω)))
    (hA : AbhyankarInequality k Ω w) (hR : RatRankResTrdegOfGaussExtension k Ω w) (hT : ChartExtendsTranscendentalResidue k Ω w)
    {K : IntermediateField k Ω} (C : ValuationChart w K) {a : Ω} (hG : IsGaussVariable w K a)
    (hold : ∃ n : ℕ, 0 < n ∧ ∃ h ∈ K, w a ^ n = w h)
    {e : ℕ} {ν : Fin C.r → ℤ} {γ π' ϖ : k} {x0' : Ω} {x' : Fin C.r → Ω} {ζ : Ω}
    (he : 0 < e) (hγ : γ ≠ 0) (hζ : ζ = a ^ e / (algebraMap k Ω γ * laurentMonomial C.x ν)) (hζ1 : w ζ = 1)
    (hπ' : π' ≠ 0) (hπ'1 : w (algebraMap k Ω π') < 1) (hprod : x0' * ∏ i, x' i = algebraMap k Ω π')
    (hx0' : w x0' < 1) (hϖ1 : w (algebraMap k Ω ϖ) < 1)
    (hx' : ∀ i, w (x' i) < 1 ∧ ∃ (γ' : k) (a' : Fin C.r → ℤ) (n : ℤ), γ' ≠ 0 ∧
        x' i = algebraMap k Ω γ' * laurentMonomial C.x a' * a ^ n)
    (hVI' : ValuesMulIndependent k w x')
    (hdec : ∀ (a' : Fin C.r → ℤ) (n : ℤ), ∃ (γ' : k) (α : Fin C.r → ℤ) (β : ℤ), γ' ≠ 0 ∧
        laurentMonomial C.x a' * a ^ n = algebraMap k Ω γ' * laurentMonomial x' α * ζ ^ β ∧
        ((∃ c : k, c ≠ 0 ∧ w (laurentMonomial C.x a' * a ^ n) = w (algebraMap k Ω c)) → α = 0 ∧ n = e * β))
    (hΛ : ∀ m ∈ prescribedMonomials C, ∃ (γ' : k) (α : Fin C.r → ℤ) (β : ℤ), γ' ≠ 0 ∧
        algebraMap k Ω m.1 * laurentMonomial C.x m.2.1 * a ^ m.2.2 = algebraMap k Ω γ' * laurentMonomial x' α * ζ ^ β ∧
        ∃ g ∈ Desingularization.SemistableReduction.TerminalPresentations.ChartDescent.modelSubalgebra (k := k) w x0' x', algebraMap k Ω γ' * laurentMonomial x' α = algebraMap k Ω ϖ * g) (hResiduesAlgIndep : ResiduesAlgebraicIndependent k w (Fin.snoc (α := fun _ => Ω) C.W ζ))
    (γ0 : Option (Fin C.r) → k) (α0 : Option (Fin C.r) → Fin C.r → ℤ) (β0 : Option (Fin C.r) → ℤ)
    (hγ0 : ∀ o, γ0 o ≠ 0) (h0 : ∀ o, prependFrame C a o = algebraMap k Ω (γ0 o) * laurentMonomial x' (α0 o) * ζ ^ β0 o) :
    IsUnit (Matrix.of fun o o' : Option (Fin C.r) => Option.elim o' (β0 o) (α0 o)).det := by
  classical
  have ha : a ≠ 0 := hG.1
  have htr : Transcendental K a := (hR K a C.essFiniteType hG).1
  have hu : ∀ o, prependFrame C a o ≠ 0 := prependFrame_ne_zero C ha
  have hcol : ∀ o' : Option (Fin C.r), ∃ (c : k) (m : Option (Fin C.r) → ℤ), c ≠ 0 ∧
      Option.elim o' ζ x' = algebraMap k Ω c * laurentMonomial (prependFrame C a) m := by
    rintro (_ | i)
    · refine ⟨γ⁻¹, fun o => Option.elim o (e : ℤ) (fun j => -ν j), inv_ne_zero hγ, ?_⟩
      change ζ = _
      rw [hζ]
      simp [laurentMonomial, Fintype.prod_option, prependFrame, map_inv₀, zpow_neg, div_eq_mul_inv, Finset.prod_inv_distrib]
      ring
    · obtain ⟨-, γ', a', n, hγ', hx⟩ := hx' i
      refine ⟨γ', fun o => Option.elim o n a', hγ', ?_⟩
      change x' i = _
      rw [hx]
      simp [laurentMonomial, Fintype.prod_option, prependFrame]
      ring
  choose cv Cm hcv hv using hcol
  set B : Matrix (Option (Fin C.r)) (Option (Fin C.r)) ℤ :=
    Matrix.of fun o o' : Option (Fin C.r) => Option.elim o' (β0 o) (α0 o) with hB
  have hrowB : ∀ o, prependFrame C a o =
      algebraMap k Ω (γ0 o * ∏ o', cv o' ^ B o o') * laurentMonomial (prependFrame C a) (∑ o', B o o' • Cm o') := by
    intro o
    have e1 : laurentMonomial x' (α0 o) * ζ ^ β0 o = ∏ o', (Option.elim o' ζ x') ^ B o o' := by
      simp [hB, Fintype.prod_option, laurentMonomial]; ring
    rw [h0 o, mul_assoc, e1]
    simp_rw [hv]
    rw [prod_zpow_const_mul_laurentMonomial hu, map_mul, mul_assoc]
  have hS : ∀ o, ∑ o', B o o' • Cm o' = Pi.single o 1 := by
    intro o
    have hK : γ0 o * ∏ o', cv o' ^ B o o' ≠ 0 :=
      mul_ne_zero (hγ0 o) (Finset.prod_ne_zero_iff.2 fun o' _ => zpow_ne_zero _ (hcv o'))
    have := eq_zero_of_laurentMonomial_prependFrame_eq_algebraMap C ha htr (∑ o', B o o' • Cm o' + -Pi.single o 1) (inv_ne_zero hK) (by
      rw [laurentMonomial_add hu, laurentMonomial_neg, laurentMonomial_single, map_inv₀, hrowB o, mul_inv, mul_left_comm,
        mul_inv_cancel₀ (laurentMonomial_ne_zero hu _), mul_one])
    exact add_neg_eq_zero.1 this
  have hmul : B * Matrix.of (fun o' o'' => Cm o' o'') = 1 := by
    ext o o''
    have := congrFun (hS o) o''
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.of_apply]
    rw [this]
    simp [Pi.single_apply, eq_comm]
  have hd := congrArg Matrix.det hmul
  rw [Matrix.det_mul, Matrix.det_one] at hd
  exact IsUnit.of_mul_eq_one _ hd

theorem exists_equiv_valuation_det_eq_one (hw : (∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) ∨ Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued (w.comap (algebraMap k Ω)))
    (hA : AbhyankarInequality k Ω w) (hR : RatRankResTrdegOfGaussExtension k Ω w) (hT : ChartExtendsTranscendentalResidue k Ω w)
    {K : IntermediateField k Ω} (C : ValuationChart w K) {a : Ω} (hG : IsGaussVariable w K a)
    (hold : ∃ n : ℕ, 0 < n ∧ ∃ h ∈ K, w a ^ n = w h)
    {e : ℕ} {ν : Fin C.r → ℤ} {γ π' ϖ : k} {x0' : Ω} {x' : Fin C.r → Ω} {ζ : Ω}
    (he : 0 < e) (hγ : γ ≠ 0) (hζ : ζ = a ^ e / (algebraMap k Ω γ * laurentMonomial C.x ν)) (hζ1 : w ζ = 1)
    (hπ' : π' ≠ 0) (hπ'1 : w (algebraMap k Ω π') < 1) (hprod : x0' * ∏ i, x' i = algebraMap k Ω π')
    (hx0' : w x0' < 1) (hϖ1 : w (algebraMap k Ω ϖ) < 1)
    (hx' : ∀ i, w (x' i) < 1 ∧ ∃ (γ' : k) (a' : Fin C.r → ℤ) (n : ℤ), γ' ≠ 0 ∧
        x' i = algebraMap k Ω γ' * laurentMonomial C.x a' * a ^ n)
    (hVI' : ValuesMulIndependent k w x')
    (hdec : ∀ (a' : Fin C.r → ℤ) (n : ℤ), ∃ (γ' : k) (α : Fin C.r → ℤ) (β : ℤ), γ' ≠ 0 ∧
        laurentMonomial C.x a' * a ^ n = algebraMap k Ω γ' * laurentMonomial x' α * ζ ^ β ∧
        ((∃ c : k, c ≠ 0 ∧ w (laurentMonomial C.x a' * a ^ n) = w (algebraMap k Ω c)) → α = 0 ∧ n = e * β))
    (hΛ : ∀ m ∈ prescribedMonomials C, ∃ (γ' : k) (α : Fin C.r → ℤ) (β : ℤ), γ' ≠ 0 ∧
        algebraMap k Ω m.1 * laurentMonomial C.x m.2.1 * a ^ m.2.2 = algebraMap k Ω γ' * laurentMonomial x' α * ζ ^ β ∧
        ∃ g ∈ Desingularization.SemistableReduction.TerminalPresentations.ChartDescent.modelSubalgebra (k := k) w x0' x', algebraMap k Ω γ' * laurentMonomial x' α = algebraMap k Ω ϖ * g)
    (C' : ValuationChart w (K ⊔ k⟮a⟯)) (h2 : C'.HasParameters x' C.y) (h3 : C'.HasResidueCoordinates (Fin.snoc (α := fun _ => Ω) C.W ζ)) :
    ∃ e : Option C.CoordinateIndex ≃ C'.CoordinateIndex, ∀ d, C'.IsDualDerivationBasis d → ∀ τ : Option C.CoordinateIndex → (K ⊔ k⟮a⟯ : IntermediateField k Ω),
      (∀ o, (τ o : Ω) = Option.elim o a C.coord) →
      w (Matrix.det (Matrix.of fun i j => d (e j) (τ i) / Option.elim i a C.logScale)) = 1 := by
  classical
  have hrow : ∀ o : Option (Fin C.r), ∃ (γ0 : k) (α0 : Fin C.r → ℤ) (β0 : ℤ), γ0 ≠ 0 ∧
      prependFrame C a o = algebraMap k Ω γ0 * laurentMonomial x' α0 * ζ ^ β0 := by
    rintro (_ | i)
    · obtain ⟨γ', α, β, hγ', h, -⟩ := hdec 0 1
      exact ⟨γ', α, β, hγ', by simpa [prependFrame, laurentMonomial] using h⟩
    · obtain ⟨γ', α, β, hγ', h, -⟩ := hdec (Pi.single i 1) 0
      exact ⟨γ', α, β, hγ', by simpa [prependFrame, laurentMonomial_single] using h⟩
  choose γ0 α0 β0 hγ0 h0 using hrow
  have hResiduesAlgIndep := residuesAlgebraicIndependent_snoc_residueCoord C hG he hγ hζ hζ1
  obtain ⟨hr, hc, hxC', hyC'⟩ := h2
  obtain ⟨hs, hWC'⟩ := h3
  let ψ : Option (Fin C.r) ≃ Fin C.r ⊕ Fin 1 :=
    (Equiv.optionEquivSumPUnit.{0, 0} _).trans (Equiv.sumCongr (Equiv.refl _) (Equiv.ofUnique _ _))
  let F : (Fin C.r ⊕ Fin 1) ⊕ (Fin C.c ⊕ Fin C.s) ≃ Fin C.r ⊕ (Fin C.c ⊕ Fin (C.s + 1)) :=
    (Equiv.sumAssoc _ _ _).trans (Equiv.sumCongr (Equiv.refl _)
      (((Equiv.sumComm _ _).trans (Equiv.sumAssoc _ _ _)).trans (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv)))
  let E : Option (Fin C.r) ⊕ (Fin C.c ⊕ Fin C.s) ≃ C'.CoordinateIndex :=
    ((Equiv.sumCongr ψ (Equiv.refl _)).trans F).trans
      (Equiv.sumCongr (finCongr hr.symm) (Equiv.sumCongr (finCongr hc.symm) (finCongr hs.symm)))
  have hl : Fin.natAdd C.s (0 : Fin 1) = Fin.last C.s := Fin.ext (by simp)
  have hcl : ∀ l : Fin C.s, (Fin.castAdd 1 l : Fin (C.s + 1)) = Fin.castSucc l := fun l => rfl
  refine ⟨(optionSumEquiv C.r C.c C.s).symm.trans E, fun d hd τ hτ => ?_⟩
  rw [← Matrix.det_submatrix_equiv_self (optionSumEquiv C.r C.c C.s)]
  let σL : Option (Fin C.r) ⊕ (Fin C.c ⊕ Fin C.s) → (K ⊔ k⟮a⟯ : IntermediateField k Ω) := fun l => ⟨C'.coord (E l), C'.mem_field_of_mem_ring (C'.coord_mem _)⟩
  let g : Option (Fin C.r) → (K ⊔ k⟮a⟯ : IntermediateField k Ω) := fun o' => σL (Sum.inl o')
  let N : Option (Fin C.r) ⊕ (Fin C.c ⊕ Fin C.s) → Ω := Sum.elim (fun o' => Option.elim o' ζ x') (fun _ => 1)
  let B : Matrix (Option (Fin C.r)) (Option (Fin C.r)) ℤ := Matrix.of fun o o' => Option.elim o' (β0 o) (α0 o)
  let A : Matrix (Option (Fin C.r) ⊕ (Fin C.c ⊕ Fin C.s)) (Option (Fin C.r) ⊕ (Fin C.c ⊕ Fin C.s)) ℤ :=
    Matrix.fromBlocks B 0 0 1
  have hA : IsUnit A.det := by
    rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
    exact isUnit_det_exponentMatrix hw hA hR hT C hG hold he hγ hζ hζ1 hπ' hπ'1 hprod hx0' hϖ1 hx' hVI' hdec hΛ hResiduesAlgIndep γ0 α0 β0 hγ0 h0
  have hg : ∀ o', (g o' : Ω) = Option.elim o' ζ x' := by
    rintro (_ | i)
    · simp [g, σL, E, F, ψ, ValuationChart.coord, hWC', hl]
    · simp [g, σL, E, F, ψ, ValuationChart.coord, hxC']
  have hne : ∀ o' : Option (Fin C.r), Option.elim o' ζ x' ≠ 0 := by
    rintro (_ | i)
    · intro h0; change ζ = 0 at h0; rw [h0, map_zero] at hζ1; exact zero_ne_one hζ1
    · exact hVI'.1 i
  have hg0 : ∀ o', g o' ≠ 0 := fun o' h => hne o' (by rw [← hg o', h]; rfl)
  have hN : ∀ l, w (C'.logScale (E l) / N l) = 1 := by
    rintro ((_ | i) | m)
    · simp [E, F, ψ, ValuationChart.logScale, N, hζ1]
    · simp [E, F, ψ, ValuationChart.logScale, N, hxC', div_self (hVI'.1 i)]
    · simp [E, F, ValuationChart.logScale, N]
  have key : ∀ o, τ (optionSumEquiv C.r C.c C.s (Sum.inl o)) =
      algebraMap k (K ⊔ k⟮a⟯ : IntermediateField k Ω) (γ0 o) * ∏ o', g o' ^ (B o o') := by
    intro o
    apply Subtype.ext
    rw [hτ]
    have e1 : Option.elim (optionSumEquiv C.r C.c C.s (Sum.inl o)) a C.coord = prependFrame C a o := by cases o <;> rfl
    rw [e1, h0 o]
    change _ = (K ⊔ k⟮a⟯ : IntermediateField k Ω).val (algebraMap k (K ⊔ k⟮a⟯ : IntermediateField k Ω) (γ0 o) * ∏ o', g o' ^ (B o o'))
    rw [map_mul, map_prod, AlgHom.commutes]
    simp only [map_zpow₀]
    change _ = algebraMap k Ω (γ0 o) * ∏ o', (g o' : Ω) ^ _
    simp only [hg, Fintype.prod_option, B, Matrix.of_apply, Option.elim, laurentMonomial]
    ring
  have hD : ∀ (D : Derivation k (K ⊔ k⟮a⟯ : IntermediateField k Ω) Ω) i,
      D (τ (optionSumEquiv C.r C.c C.s i)) / Option.elim (optionSumEquiv C.r C.c C.s i) a C.logScale = ∑ l, (A i l : Ω) * (D (σL l) / N l) := by
    intro D i
    rw [Fintype.sum_sum_type]
    rcases i with o | m
    · have hν : Option.elim (optionSumEquiv C.r C.c C.s (Sum.inl o)) a C.logScale = ((τ (optionSumEquiv C.r C.c C.s (Sum.inl o)) : _) : Ω) := by
        rw [hτ]; cases o <;> rfl
      rw [hν, key, derivation_const_mul_div_eq D (hγ0 o) (Finset.prod_ne_zero_iff.2 fun o' _ => zpow_ne_zero _ (hg0 o')),
        logDeriv_prod_zpow D g hg0]
      simp only [A, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, Int.cast_zero,
        zero_mul, Finset.sum_const_zero, add_zero]
      refine Finset.sum_congr rfl fun o' _ => ?_
      rw [show N (Sum.inl o') = (g o' : Ω) from (hg o').symm]
    · have hτm : τ (optionSumEquiv C.r C.c C.s (Sum.inr m)) = σL (Sum.inr m) := by
        apply Subtype.ext
        rw [hτ]
        rcases m with j | l
        · simp [σL, E, F, ValuationChart.coord, hyC', optionSumEquiv]
        · simp [σL, E, F, ValuationChart.coord, hWC', hcl, optionSumEquiv]
      have hνm : Option.elim (optionSumEquiv C.r C.c C.s (Sum.inr m)) a C.logScale = 1 := rfl
      rw [hτm, hνm]
      simp only [A, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Int.cast_zero,
        zero_mul, Finset.sum_const_zero, zero_add, Matrix.one_apply, N, Sum.elim_inr, div_one]
      rw [Finset.sum_eq_single m (fun m' _ h => by simp [Ne.symm h]) (by simp)]
      simp
  have := valuation_det_dual_eq_one_of_isUnit_det C' E A hA N σL (fun l => rfl) hN (fun i => τ (optionSumEquiv C.r C.c C.s i))
    (fun i => Option.elim (optionSumEquiv C.r C.c C.s i) a C.logScale) hD d hd
  convert this using 3
  ext i j
  simp

theorem exists_isProductChart_of_decomposition (hw : (∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) ∨ Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued (w.comap (algebraMap k Ω)))
    (hA : AbhyankarInequality k Ω w) (hR : RatRankResTrdegOfGaussExtension k Ω w) (hT : ChartExtendsTranscendentalResidue k Ω w)
    {K : IntermediateField k Ω} (C : ValuationChart w K) {a : Ω} (hG : IsGaussVariable w K a)
    (hold : ∃ n : ℕ, 0 < n ∧ ∃ h ∈ K, w a ^ n = w h)
    {e : ℕ} {ν : Fin C.r → ℤ} {γ π' ϖ : k} {x0' : Ω} {x' : Fin C.r → Ω} {ζ : Ω}
    (he : 0 < e) (hγ : γ ≠ 0) (hζ : ζ = a ^ e / (algebraMap k Ω γ * laurentMonomial C.x ν)) (hζ1 : w ζ = 1)
    (hπ' : π' ≠ 0) (hπ'1 : w (algebraMap k Ω π') < 1) (hprod : x0' * ∏ i, x' i = algebraMap k Ω π')
    (hx0' : w x0' < 1) (hϖ1 : w (algebraMap k Ω ϖ) < 1)
    (hx' : ∀ i, w (x' i) < 1 ∧ ∃ (γ' : k) (a' : Fin C.r → ℤ) (n : ℤ), γ' ≠ 0 ∧
        x' i = algebraMap k Ω γ' * laurentMonomial C.x a' * a ^ n)
    (hVI' : ValuesMulIndependent k w x')
    (hdec : ∀ (a' : Fin C.r → ℤ) (n : ℤ), ∃ (γ' : k) (α : Fin C.r → ℤ) (β : ℤ), γ' ≠ 0 ∧
        laurentMonomial C.x a' * a ^ n = algebraMap k Ω γ' * laurentMonomial x' α * ζ ^ β ∧
        ((∃ c : k, c ≠ 0 ∧ w (laurentMonomial C.x a' * a ^ n) = w (algebraMap k Ω c)) → α = 0 ∧ n = e * β))
    (hΛ : ∀ m ∈ prescribedMonomials C, ∃ (γ' : k) (α : Fin C.r → ℤ) (β : ℤ), γ' ≠ 0 ∧
        algebraMap k Ω m.1 * laurentMonomial C.x m.2.1 * a ^ m.2.2 = algebraMap k Ω γ' * laurentMonomial x' α * ζ ^ β ∧
        ∃ g ∈ Desingularization.SemistableReduction.TerminalPresentations.ChartDescent.modelSubalgebra (k := k) w x0' x', algebraMap k Ω γ' * laurentMonomial x' α = algebraMap k Ω ϖ * g) :
    ∃ C' : ValuationChart w (K ⊔ k⟮a⟯), IsProductChart C a C' := by
  obtain ⟨C', h1, h2, h3, -⟩ := exists_valuationChart_sup_adjoin_of_decomposition hw hA hR hT C hG hold he hγ hζ hζ1 hπ' hπ'1 hprod hx0' hϖ1 hx' hVI' hdec hΛ
  have hζR : ζ ∈ C'.R := by
    rw [h1]; exact le_centerSubalgebra _ ((le_sup_right : Algebra.adjoin (groundValuationRing k w) _ ≤ _) (Algebra.subset_adjoin (Set.mem_insert _ _)))
  have haM : C'.IsMonomial a := by
    obtain ⟨γ', α, β, hγ', h, -⟩ := hdec 0 1
    exact isMonomial_of_eq_const_mul_laurentMonomial h2 hζR hζ1 hγ' (by simpa [laurentMonomial] using h)
  have hxM : ∀ i, C'.IsMonomial (C.x i) := by
    intro i
    obtain ⟨γ', α, β, hγ', h, -⟩ := hdec (Pi.single i 1) 0
    exact isMonomial_of_eq_const_mul_laurentMonomial h2 hζR hζ1 hγ' (by simpa [laurentMonomial_single] using h)
  have hx'M : ∀ i, C'.IsMonomial (x' i) := fun i =>
    isMonomial_of_eq_const_mul_laurentMonomial h2 hζR hζ1 one_ne_zero (α := Pi.single i 1) (β := 0) (by simp [laurentMonomial_single])
  refine ⟨C', ?_, haM, hxM,
    hasMonomialDenominator_sup_adjoin_of_hasMonomialDenominatorsOver hw hA hR hT C hG hold he hγ hζ hζ1 hπ' hπ'1 hprod hx0' hϖ1 hx' hVI' hdec hΛ C' h1 h2 haM hxM hx'M,
    exists_equiv_valuation_det_eq_one hw hA hR hT C hG hold he hγ hζ hζ1 hπ' hπ'1 hprod hx0' hϖ1 hx' hVI' hdec hΛ C' h2 h3⟩
  rw [h1]; exact le_sup_left.trans (le_centerSubalgebra _)

theorem exists_isProductChart_of_pow_value_mem [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [IsAlgClosed Ω]
    (hw : (∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) ∨ Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued (w.comap (algebraMap k Ω)))
    (hA : AbhyankarInequality k Ω w) (hR : RatRankResTrdegOfGaussExtension k Ω w) (hP : PerronMultiplicative k Ω w) (hS : ChartExtendsSameResidue k Ω w)
    (hT : ChartExtendsTranscendentalResidue k Ω w) (K : IntermediateField k Ω) (C : ValuationChart w K) (a : Ω) (hG : IsGaussVariable w K a)
    (hold : ∃ n : ℕ, 0 < n ∧ ∃ h ∈ K, w a ^ n = w h) :
    ∃ C' : ValuationChart w (K ⊔ k⟮a⟯), IsProductChart C a C' := by
  have ha : a ≠ 0 := hG.1
  have hxF : ∀ i, C.x i ∈ (K ⊔ k⟮a⟯ : IntermediateField k Ω) := fun i =>
    (le_sup_left : K ≤ K ⊔ k⟮a⟯) (C.mem_field_of_mem_ring (C.x_mem _).1)
  have haF : a ∈ (K ⊔ k⟮a⟯ : IntermediateField k Ω) :=
    (le_sup_right : k⟮a⟯ ≤ K ⊔ k⟮a⟯) (mem_adjoin_simple_self k a)
  obtain ⟨e, ν, γ, π', ϖ, x0', x', ζ, he, hγ, hζ, hζ1, hπ', hπ'1, hprod, hx0', -, hϖ1, hx', hVI', hdec, hΛ⟩ :=
    Desingularization.SemistableReduction.TerminalPresentations.LocalUniformization.LaurentMonomialValuation.exists_coordinates_eq_smul_mem_modelSubalgebra (isAlgClosedNontrivialCountableValued_of_chart C hw) hP C.valIndep ha (K ⊔ k⟮a⟯) hxF haF
      (le_numBoundaryCoord_of_valuesMulIndependent hw hA hR C hG hold) (prescribedMonomials C) (prescribedMonomials_ne_zero_and_lt_one C)
  exact exists_isProductChart_of_decomposition hw hA hR hT C hG hold he hγ hζ hζ1 hπ' hπ'1 hprod hx0' hϖ1 hx' hVI' hdec hΛ

end Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.ProductChartsFromDecompositions
