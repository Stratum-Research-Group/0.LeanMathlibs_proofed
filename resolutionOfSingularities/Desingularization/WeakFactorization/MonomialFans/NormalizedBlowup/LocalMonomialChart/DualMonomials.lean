import Desingularization.WeakFactorization.MonomialFans.NormalizedBlowup.NewtonExponents
import Desingularization.WeakFactorization.MonomialFans.NormalizedBlowup.PositiveWeights
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalProperties
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.DvrNonunitRadicalSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.GoodLocusPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.SncOfEtaleLogChartSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.StratumOrdersSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ToricResolutionSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.MonomialFans.NormalizedBlowup
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution Desingularization.SemistableReduction.BirationalAlgebra.LogCharts Desingularization.WeakFactorization Desingularization.WeakFactorization

universe u

section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {K : Type u} [Field K] [Algebra k K]
  {X : _root_.Desingularization.LogRegularModels.Model k K} {D : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {m : ℕ} {ξ : Fin m → Subalgebra k K} {KK : _root_.Desingularization.LogRegularModels.IdealSheaf k K}

def LocalMonomialChart.toChartExponents {R : Subalgebra k K} (L : LocalMonomialChart X D ξ R) : (Fin m → ℤ) →+ (Fin L.chart.r → ℤ) where
  toFun c := fun l => c (L.index l)
  map_zero' := rfl
  map_add' _ _ := rfl

open Classical in
noncomputable def LocalMonomialChart.ofChartExponents {R : Subalgebra k K} (L : LocalMonomialChart X D ξ R) (a : Fin L.chart.r → ℤ) : Fin m → ℤ :=
  fun i => if h : ∃ l, L.index l = i then a h.choose else 0

variable {R : Subalgebra k K} (L : LocalMonomialChart X D ξ R)

theorem LocalMonomialChart.toChartExponents_apply (c : Fin m → ℤ) (l : Fin L.chart.r) : L.toChartExponents c l = c (L.index l) := rfl

theorem LocalMonomialChart.monomial_eq (c : Fin m → ℤ) : L.monomial c = Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial L.chart.e (L.toChartExponents c) := rfl

theorem LocalMonomialChart.toChartExponents_ofChartExponents (a : Fin L.chart.r → ℤ) : L.toChartExponents (L.ofChartExponents a) = a := by
  funext l
  rw [LocalMonomialChart.toChartExponents_apply]
  have h : ∃ l', L.index l' = L.index l := ⟨l, rfl⟩
  unfold LocalMonomialChart.ofChartExponents
  rw [dif_pos h]
  exact congrArg a (L.inj h.choose_spec)

theorem LocalMonomialChart.ofChartExponents_supportedIn (a : Fin L.chart.r → ℤ) : SupportedIn (componentIndices ξ R) (L.ofChartExponents a) := by
  intro i hi
  unfold LocalMonomialChart.ofChartExponents
  rw [dif_neg]
  rintro ⟨l, rfl⟩
  exact hi (L.index_mem_componentIndices l)

theorem LocalMonomialChart.toChartExponents_injective {c d : Fin m → ℤ} (hc : SupportedIn (componentIndices ξ R) c) (hd : SupportedIn (componentIndices ξ R) d)
    (h : L.toChartExponents c = L.toChartExponents d) : c = d := by
  funext i
  by_cases hi : i ∈ componentIndices ξ R
  · obtain ⟨l, rfl⟩ := L.index_surjective i hi
    have := congrFun h l
    rwa [LocalMonomialChart.toChartExponents_apply, LocalMonomialChart.toChartExponents_apply] at this
  · rw [hc i hi, hd i hi]

theorem LocalMonomialChart.ofChartExponents_toChartExponents {c : Fin m → ℤ} (hc : SupportedIn (componentIndices ξ R) c) : L.ofChartExponents (L.toChartExponents c) = c := by
  exact L.toChartExponents_injective (L.ofChartExponents_supportedIn _) hc (L.toChartExponents_ofChartExponents _)

private theorem mem_closure_unitVectors_of_nonneg' {S : Finset (Fin m)} {v : Fin m → ℤ} (hv : SupportedIn S v)
    (hnn : ∀ i, 0 ≤ v i) : v ∈ AddSubmonoid.closure (unitVectors S : Set (Fin m → ℤ)) := by
  classical
  have hv' : v = ∑ i ∈ S, (v i).toNat • (Pi.single i 1 : Fin m → ℤ) := by
    funext j
    rw [Finset.sum_apply]
    simp only [ Pi.smul_apply, Pi.single_apply, smul_ite, smul_zero, nsmul_eq_mul, mul_one,
      Finset.sum_ite_eq]
    split_ifs with h
    · exact (Int.toNat_of_nonneg (hnn j)).symm
    · exact hv j h
  rw [hv']
  refine AddSubmonoid.sum_mem _ (fun i hi => AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure ?_) _)
  simp only [unitVectors, Finset.coe_image, Set.mem_image, Finset.mem_coe]
  exact ⟨i, hi, rfl⟩

theorem LocalMonomialChart.mem_vertexMonoid_iff (Γ : Finset (Fin m → ℤ)) (hΓ : ∀ γ ∈ Γ, SupportedIn (componentIndices ξ R) γ) {g : Fin m → ℤ}
    (hg : SupportedIn (componentIndices ξ R) g) {c : Fin m → ℤ} (hc : SupportedIn (componentIndices ξ R) c) :
    c ∈ vertexMonoid (componentIndices ξ R) Γ g ↔ L.toChartExponents c ∈ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.saturationAddDifferences L.chart.Q (L.toChartExponents '' (Γ : Set (Fin m → ℤ))) (L.toChartExponents g) := by
  classical
  let Pm : (Fin L.chart.r → ℤ) →+ (Fin m → ℤ) :=
    { toFun := L.ofChartExponents
      map_zero' := by
        funext i
        unfold LocalMonomialChart.ofChartExponents
        split_ifs <;> rfl
      map_add' := fun a b => by
        funext i
        simp only [Pi.add_apply]
        unfold LocalMonomialChart.ofChartExponents
        split_ifs <;> simp }
  have hPT : ∀ x, SupportedIn (componentIndices ξ R) x → Pm (L.toChartExponents x) = x :=
    fun x hx => L.ofChartExponents_toChartExponents hx
  constructor
  · rintro ⟨n, hn, hmem⟩
    refine ⟨n, hn, ?_⟩
    have key : AddSubmonoid.closure ((unitVectors (componentIndices ξ R) : Set (Fin m → ℤ)) ∪
        (fun γ => γ - g) '' (Γ : Set (Fin m → ℤ))) ≤
        (AddSubmonoid.closure ((L.chart.Q : Set (Fin L.chart.r → ℤ)) ∪
          (fun x => x - L.toChartExponents g) '' (L.toChartExponents '' (Γ : Set (Fin m → ℤ))))).comap
          L.toChartExponents := by
      rw [AddSubmonoid.closure_le]
      rintro x (hx | ⟨γ, hγ, rfl⟩)
      · simp only [unitVectors, Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx
        obtain ⟨i, -, rfl⟩ := hx
        rw [SetLike.mem_coe, AddSubmonoid.mem_comap]
        refine AddSubmonoid.subset_closure (Or.inl ?_)
        rw [SetLike.mem_coe, L.mem_chartMonoid_iff]
        intro l
        rw [LocalMonomialChart.toChartExponents_apply, Pi.single_apply]
        split_ifs <;> norm_num
      · rw [SetLike.mem_coe, AddSubmonoid.mem_comap]
        refine AddSubmonoid.subset_closure (Or.inr ⟨L.toChartExponents γ, ⟨γ, hγ, rfl⟩, ?_⟩)
        simp only [map_sub]
    have := key hmem
    rwa [AddSubmonoid.mem_comap, map_nsmul] at this
  · rintro ⟨n, hn, hmem⟩
    refine ⟨n, hn, ?_⟩
    have key : AddSubmonoid.closure ((L.chart.Q : Set (Fin L.chart.r → ℤ)) ∪
        (fun x => x - L.toChartExponents g) '' (L.toChartExponents '' (Γ : Set (Fin m → ℤ)))) ≤
        (AddSubmonoid.closure ((unitVectors (componentIndices ξ R) : Set (Fin m → ℤ)) ∪
          (fun γ => γ - g) '' (Γ : Set (Fin m → ℤ)))).comap Pm := by
      rw [AddSubmonoid.closure_le]
      rintro x (hx | ⟨_, ⟨γ, hγ, rfl⟩, rfl⟩)
      · rw [SetLike.mem_coe, L.mem_chartMonoid_iff] at hx
        rw [SetLike.mem_coe, AddSubmonoid.mem_comap]
        refine AddSubmonoid.closure_mono Set.subset_union_left
          (mem_closure_unitVectors_of_nonneg' (L.ofChartExponents_supportedIn x) (fun i => ?_))
        show 0 ≤ L.ofChartExponents x i
        unfold LocalMonomialChart.ofChartExponents
        split_ifs
        · exact hx _
        · exact le_rfl
      · rw [SetLike.mem_coe, AddSubmonoid.mem_comap]
        refine AddSubmonoid.subset_closure (Or.inr ⟨γ, hγ, ?_⟩)
        have hs : SupportedIn (componentIndices ξ R) (γ - g) := fun i hi => by
          simp [hΓ γ (Finset.mem_coe.mp hγ) i hi, hg i hi]
        show γ - g = Pm (L.toChartExponents γ - L.toChartExponents g)
        rw [← map_sub, hPT _ hs]
    have := key hmem
    rwa [AddSubmonoid.mem_comap, map_nsmul, hPT c hc] at this

private theorem isUnitIn_div' {R₀ : Subalgebra k K} {u w : K} (hu : _root_.Desingularization.LogRegularModels.IsUnitIn R₀ u)
    (hw : _root_.Desingularization.LogRegularModels.IsUnitIn R₀ w) : _root_.Desingularization.LogRegularModels.IsUnitIn R₀ (u / w) := by
  obtain ⟨hu1, hu2, hu3⟩ := hu
  obtain ⟨hw1, hw2, hw3⟩ := hw
  refine ⟨?_, div_ne_zero hu2 hw2, ?_⟩
  · rw [div_eq_mul_inv]
    exact R₀.mul_mem hu1 hw3
  · rw [inv_div, div_eq_mul_inv]
    exact R₀.mul_mem hw1 hu3

private theorem isUnitIn_mul' {R₀ : Subalgebra k K} {u w : K} (hu : _root_.Desingularization.LogRegularModels.IsUnitIn R₀ u)
    (hw : _root_.Desingularization.LogRegularModels.IsUnitIn R₀ w) : _root_.Desingularization.LogRegularModels.IsUnitIn R₀ (u * w) := by
  obtain ⟨hu1, hu2, hu3⟩ := hu
  obtain ⟨hw1, hw2, hw3⟩ := hw
  refine ⟨R₀.mul_mem hu1 hw1, mul_ne_zero hu2 hw2, ?_⟩
  rw [mul_inv]
  exact R₀.mul_mem hu3 hw3

theorem LocalMonomialChart.monomial_mem_dualMonomials (hX : _root_.Desingularization.WeakFactorization.ToroidalFans.SncSimplicial X D ξ) (hR : R ∈ X) {σ : Finset (Fin m → ℤ)}
    (hσ : ∀ v ∈ σ, SupportedIn (componentIndices ξ R) v) {c : Fin m → ℤ} (hc : SupportedIn (componentIndices ξ R) c) (h : ∀ v ∈ σ, 0 ≤ intPairing c v) :
    L.monomial c ∈ Desingularization.WeakFactorization.ToroidalFans.dualConeMonomials D ξ R σ := by
  classical
  unfold Desingularization.WeakFactorization.ToroidalFans.dualConeMonomials
  rw [Set.mem_ofPred_eq]
  refine ⟨L.monomial (fun i => max (c i) 0), L.monomial_mem_monomials hX hR (fun i _ => le_max_right _ _),
    L.monomial (fun i => max (-c i) 0), L.monomial_mem_monomials hX hR (fun i _ => le_max_right _ _), ?_, ?_⟩
  · rw [← L.monomial_sub]
    congr 1
    funext i
    simp only [Pi.sub_apply]
    rcases le_total 0 (c i) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]
      ring
    · rw [max_eq_right h, max_eq_left (by linarith)]
      ring
  · intro v hv
    refine le_of_le_of_eq (h v hv) ?_
    unfold intPairing
    refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases hi : i ∈ componentIndices ξ R
    · rw [L.order_monomial hi, L.order_monomial hi]
      rcases le_total 0 (c i) with h | h
      · rw [max_eq_left h, max_eq_right (by linarith)]
        ring
      · rw [max_eq_right h, max_eq_left (by linarith)]
        ring
    · rw [hσ v hv i hi]
      ring

theorem LocalMonomialChart.dualMonomials_form (hX : _root_.Desingularization.WeakFactorization.ToroidalFans.SncSimplicial X D ξ) (hR : R ∈ X) {σ : Finset (Fin m → ℤ)}
    (hσ : ∀ v ∈ σ, SupportedIn (componentIndices ξ R) v) {q : K} (hq : q ∈ Desingularization.WeakFactorization.ToroidalFans.dualConeMonomials D ξ R σ) :
    ∃ c, SupportedIn (componentIndices ξ R) c ∧ (∀ v ∈ σ, 0 ≤ intPairing c v) ∧ _root_.Desingularization.LogRegularModels.IsUnitIn R (q / L.monomial c) := by
  classical
  unfold Desingularization.WeakFactorization.ToroidalFans.dualConeMonomials at hq
  rw [Set.mem_ofPred_eq] at hq
  obtain ⟨a, ha, b, hb, rfl, hab⟩ := hq
  obtain ⟨hua, -⟩ := L.monomial_form hX hR ha
  obtain ⟨hub, -⟩ := L.monomial_form hX hR hb
  refine ⟨exponentVector D ξ (componentIndices ξ R) a - exponentVector D ξ (componentIndices ξ R) b, ?_, ?_, ?_⟩
  · intro i hi
    have h1 : exponentVector D ξ (componentIndices ξ R) a i = 0 := exponentVector_supportedIn i hi
    have h2 : exponentVector D ξ (componentIndices ξ R) b i = 0 := exponentVector_supportedIn i hi
    simp only [Pi.sub_apply, h1, h2, sub_zero]
  · intro v hv
    refine le_of_le_of_eq (hab v hv) ?_
    unfold intPairing
    refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases hi : i ∈ componentIndices ξ R
    · simp only [Pi.sub_apply, exponentVector_of_mem hi]
      ring
    · rw [hσ v hv i hi]
      simp
  · rw [L.monomial_sub, div_div_div_comm]
    exact isUnitIn_div' hua hub

theorem exists_common_denominator (A R : Subalgebra k K) (T : Set K) (F : Finset K)
    (h : ∀ x ∈ F, ∃ b ∈ A, _root_.Desingularization.LogRegularModels.IsUnitIn R b ∧ b * x ∈ _root_.Desingularization.LogRegularModels.spanIn A T) : ∃ b ∈ A, _root_.Desingularization.LogRegularModels.IsUnitIn R b ∧ ∀ x ∈ F, b * x ∈ _root_.Desingularization.LogRegularModels.spanIn A T := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    refine ⟨1, A.one_mem, ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩, fun x hx => ?_⟩
    simp at hx
  | @insert x F hx ih =>
    obtain ⟨b₀, hb₀A, hb₀R, hb₀x⟩ := h x (Finset.mem_insert_self x F)
    obtain ⟨b₁, hb₁A, hb₁R, hb₁F⟩ := ih (fun y hy => h y (Finset.mem_insert_of_mem hy))
    refine ⟨b₀ * b₁, A.mul_mem hb₀A hb₁A, isUnitIn_mul' hb₀R hb₁R, ?_⟩
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · have := Submodule.smul_mem (Submodule.span A T) (⟨b₁, hb₁A⟩ : A) hb₀x
      rw [show b₀ * b₁ * y = b₁ * (b₀ * y) by ring]
      exact this
    · have := Submodule.smul_mem (Submodule.span A T) (⟨b₀, hb₀A⟩ : A) (hb₁F y hy)
      rw [show b₀ * b₁ * y = b₀ * (b₁ * y) by ring]
      exact this

theorem LocalMonomialChart.exists_generating_chart (hX : _root_.Desingularization.WeakFactorization.ToroidalFans.SncSimplicial X D ξ) (hKK : _root_.Desingularization.LogRegularModels.IsCoherentIdeal X KK) (hR : R ∈ X) {Γ : Set (Fin m → ℤ)} (hΓf : Γ.Finite)
    (hΓ : ∀ γ ∈ Γ, ∀ i, 0 ≤ γ i) (hK : KK R = _root_.Desingularization.LogRegularModels.spanIn R (L.monomial '' Γ)) :
    ∃ (A : Subalgebra k K) (a₀ : Fin L.chart.r → ℤ), Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.IsEtaleLogChart (_root_.Desingularization.LogRegularModels.pullback X D) A L.chart.e L.chart.Q L.chart.y L.chart.W a₀ ∧
      _root_.Desingularization.LogRegularModels.spec A ⊆ X ∧ R ∈ _root_.Desingularization.LogRegularModels.spec A ∧ Desingularization.SemistableReduction.BirationalAlgebra.IsGeneratedOn A KK (L.monomial '' Γ) := by
  classical
  obtain ⟨hXn, hDc, -, -, -, -⟩ := id hX
  have hV := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties k
  have hGC := Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogChartProperties.existsLogChartNearPoint k
  obtain ⟨A₀, hA₀, hRA₀, hA₀X⟩ := hV.pt hXn hR
  obtain ⟨SD, hSDf, hSDA, -, hSD⟩ := hDc A₀ hA₀ hA₀X
  obtain ⟨SK, hSKf, hSKA, -, hSK⟩ := hKK A₀ hA₀ hA₀X
  have hloc : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalizationOf A₀ R :=
    (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.mem_spec_iff.mp hRA₀).2
  obtain ⟨b₁, hb₁A, hb₁R, hb₁⟩ := exists_common_denominator A₀ R (L.monomial '' Γ) hSKf.toFinset (fun x hx => by
    have hxK : x ∈ KK R := by
      rw [hSK R hRA₀]
      exact Desingularization.SemistableReduction.BirationalAlgebra.IdealSheaves.subset_spanIn _ _ (hSKf.mem_toFinset.mp hx)
    rw [hK] at hxK
    exact (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.mem_spanIn_iff_exists_isUnitIn_mul hloc).mp hxK)
  obtain ⟨b₂, hb₂A, hb₂R, hb₂⟩ := exists_common_denominator A₀ R SK (hΓf.image L.monomial).toFinset (fun x hx => by
    have hxK : x ∈ KK R := by
      rw [hK]
      exact Desingularization.SemistableReduction.BirationalAlgebra.IdealSheaves.subset_spanIn _ _ ((hΓf.image _).mem_toFinset.mp hx)
    rw [hSK R hRA₀] at hxK
    exact (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.mem_spanIn_iff_exists_isUnitIn_mul hloc).mp hxK)
  have hbA : b₁ * b₂ ∈ A₀ := A₀.mul_mem hb₁A hb₂A
  have hbR : _root_.Desingularization.LogRegularModels.IsUnitIn R (b₁ * b₂) := isUnitIn_mul' hb₁R hb₂R
  obtain ⟨hA₁, hspec₁⟩ := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isChart_away_and_spec_away_eq k hA₀ hbA hbR.2.1
  have hmem₁ : ∀ {R' : Subalgebra k K}, R' ∈ _root_.Desingularization.LogRegularModels.spec (Desingularization.SemistableReduction.BirationalAlgebra.away A₀ (b₁ * b₂)) ↔
      R' ∈ _root_.Desingularization.LogRegularModels.spec A₀ ∧ _root_.Desingularization.LogRegularModels.IsUnitIn R' (b₁ * b₂) := by
    intro R'
    rw [hspec₁]
    rfl
  have hRA₁ := hmem₁.mpr ⟨hRA₀, hbR⟩
  have hA₀A₁ : (A₀ : Set K) ⊆ Desingularization.SemistableReduction.BirationalAlgebra.away A₀ (b₁ * b₂) :=
    fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hπgen : Desingularization.SemistableReduction.BirationalAlgebra.IsGeneratedOn
      (Desingularization.SemistableReduction.BirationalAlgebra.away A₀ (b₁ * b₂)) (_root_.Desingularization.LogRegularModels.pullback X D) SD := by
    refine ⟨hSDA.trans hA₀A₁, fun R' hR' => ?_⟩
    have h0 := (hmem₁.mp hR').1
    rw [pullback_eq_of_snc hX (hA₀X h0)]
    exact hSD R' h0
  obtain ⟨s, hsA, hsR, a₀, hch⟩ := hGC K (_root_.Desingularization.LogRegularModels.pullback X D)
    (Desingularization.SemistableReduction.BirationalAlgebra.away A₀ (b₁ * b₂)) R hA₁ hRA₁ ⟨SD, hSDf, hπgen⟩ L.chart
  obtain ⟨-, hspec₂⟩ := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isChart_away_and_spec_away_eq k hA₁ hsA hsR.2.1
  have hmem₂ : ∀ {R' : Subalgebra k K}, R' ∈ _root_.Desingularization.LogRegularModels.spec
      (Desingularization.SemistableReduction.BirationalAlgebra.away (Desingularization.SemistableReduction.BirationalAlgebra.away A₀ (b₁ * b₂)) s) ↔
      R' ∈ _root_.Desingularization.LogRegularModels.spec (Desingularization.SemistableReduction.BirationalAlgebra.away A₀ (b₁ * b₂)) ∧
        _root_.Desingularization.LogRegularModels.IsUnitIn R' s := by
    intro R'
    rw [hspec₂]
    rfl
  refine ⟨_, a₀, hch, fun R' hR' => hA₀X (hmem₁.mp (hmem₂.mp hR').1).1, hmem₂.mpr ⟨hRA₁, hsR⟩, ?_, ?_⟩
  · rintro _ ⟨γ, hγ, rfl⟩
    rw [LocalMonomialChart.monomial_eq]
    apply Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialIdeals.laurentMonomial_mem hch
    rw [L.mem_chartMonoid_iff]
    intro l
    rw [LocalMonomialChart.toChartExponents_apply]
    exact hΓ γ hγ _
  · intro R' hR'
    obtain ⟨hR'₀, hbR'⟩ := hmem₁.mp (hmem₂.mp hR').1
    rw [hSK R' hR'₀]
    have hA₀R' : A₀ ≤ R' := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.le_of_mem_spec hR'₀
    have hb₁R' : _root_.Desingularization.LogRegularModels.IsUnitIn R' b₁ :=
      Desingularization.SemistableReduction.BirationalAlgebra.Localizations.IsUnitIn.of_mul_left hbR' (hA₀R' hb₁A) (hA₀R' hb₂A)
    have hb₂R' : _root_.Desingularization.LogRegularModels.IsUnitIn R' b₂ := by
      rw [mul_comm] at hbR'
      exact Desingularization.SemistableReduction.BirationalAlgebra.Localizations.IsUnitIn.of_mul_left hbR' (hA₀R' hb₂A) (hA₀R' hb₁A)
    apply Set.Subset.antisymm
    · apply Desingularization.SemistableReduction.BirationalAlgebra.IdealSheaves.spanIn_subset_spanIn_of_subset
      intro x hx
      have h1 := Desingularization.SemistableReduction.BirationalAlgebra.IdealSheaves.spanIn_subset_spanIn_of_le hA₀R' _
        (hb₁ x (hSKf.mem_toFinset.mpr hx))
      have h2 := Desingularization.SemistableReduction.BirationalAlgebra.IdealSheaves.mul_mem_spanIn hb₁R'.2.2 h1
      rwa [← mul_assoc, inv_mul_cancel₀ hb₁R'.2.1, one_mul] at h2
    · apply Desingularization.SemistableReduction.BirationalAlgebra.IdealSheaves.spanIn_subset_spanIn_of_subset
      intro x hx
      have h1 := Desingularization.SemistableReduction.BirationalAlgebra.IdealSheaves.spanIn_subset_spanIn_of_le hA₀R' _
        (hb₂ x ((hΓf.image _).mem_toFinset.mpr hx))
      have h2 := Desingularization.SemistableReduction.BirationalAlgebra.IdealSheaves.mul_mem_spanIn hb₂R'.2.2 h1
      rwa [← mul_assoc, inv_mul_cancel₀ hb₂R'.2.1, one_mul] at h2

theorem LocalMonomialChart.exists_blowup_chart (hX : _root_.Desingularization.WeakFactorization.ToroidalFans.SncSimplicial X D ξ) (hKK : _root_.Desingularization.LogRegularModels.IsCoherentIdeal X KK) (hR : R ∈ X) {Γ : Finset (Fin m → ℤ)}
    (hΓ : ∀ γ ∈ Γ, ∀ i, 0 ≤ γ i) {A : Subalgebra k K} {a₀ : Fin L.chart.r → ℤ}
    (hch : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.IsEtaleLogChart (_root_.Desingularization.LogRegularModels.pullback X D) A L.chart.e L.chart.Q L.chart.y L.chart.W a₀) (hAX : _root_.Desingularization.LogRegularModels.spec A ⊆ X)
    (hgen : Desingularization.SemistableReduction.BirationalAlgebra.IsGeneratedOn A KK (L.monomial '' (Γ : Set (Fin m → ℤ)))) {g : Fin m → ℤ} (hg : g ∈ Γ) :
    ∃ M : AddSubmonoid (Fin L.chart.r → ℤ), (M : Set (Fin L.chart.r → ℤ)) = Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.saturationAddDifferences L.chart.Q (L.toChartExponents '' (Γ : Set (Fin m → ℤ))) (L.toChartExponents g) ∧
      L.chart.Q ≤ M ∧ _root_.Desingularization.LogRegularModels.spec (Algebra.adjoin k ((A : Set K) ∪ {f | ∃ a ∈ M, f = Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial L.chart.e a})) ⊆ _root_.Desingularization.LogRegularModels.normalizedBlowup X KK ∧
      Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.IsEtaleLogChart (_root_.Desingularization.LogRegularModels.pullback X D) (Algebra.adjoin k ((A : Set K) ∪ {f | ∃ a ∈ M, f = Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial L.chart.e a})) L.chart.e M L.chart.y L.chart.W a₀ := by
  classical
  have hB := Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties k
  have hI := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.idealSheafAxioms k
  have hN := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription k
  have hCS := Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogChartProperties.logChartSaturatedExtension k
  have hSat := Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.normalizedBlowupChartEqAdjoinSaturation_of_saturated k hCS
  have himg : L.monomial '' (Γ : Set (Fin m → ℤ)) =
      Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial L.chart.e '' (L.toChartExponents '' (Γ : Set (Fin m → ℤ))) := by
    rw [Set.image_image]
    rfl
  have hΓQ : L.toChartExponents '' (Γ : Set (Fin m → ℤ)) ⊆ L.chart.Q := by
    rintro _ ⟨γ, hγ, rfl⟩
    rw [SetLike.mem_coe, L.mem_chartMonoid_iff]
    intro l
    rw [LocalMonomialChart.toChartExponents_apply]
    exact hΓ γ hγ _
  have hfin : (L.toChartExponents '' (Γ : Set (Fin m → ℤ))).Finite := Γ.finite_toSet.image _
  have hj : L.toChartExponents g ∈ L.toChartExponents '' (Γ : Set (Fin m → ℤ)) := ⟨g, hg, rfl⟩
  rw [himg] at hgen
  obtain ⟨M, hM, hQM, hspec, -, hch'⟩ :=
    Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.StarCharts.exists_isEtaleLogChart_normalizedBlowupChart
      (X := X) (π₀ := D) (V := X) hB hI hN hSat hCS (goodSet_self_of_snc hX) hch hAX hgen hfin hΓQ hj
  obtain ⟨M', hM', -, hEq⟩ := hSat K (_root_.Desingularization.LogRegularModels.pullback X D) A L.chart.r L.chart.c L.chart.d L.chart.e
    L.chart.Q L.chart.y L.chart.W a₀ _ _ hch hfin hΓQ hj
  have hMM : M' = M := SetLike.coe_injective (hM'.trans hM.symm)
  subst hMM
  refine ⟨M', hM', hQM, ?_, ?_⟩
  · rw [← hEq]
    exact hspec
  · rw [← hEq]
    exact hch'

theorem mem_normalizedBlowup_of_chart (hX : _root_.Desingularization.WeakFactorization.ToroidalFans.SncSimplicial X D ξ) (hKK : _root_.Desingularization.LogRegularModels.IsCoherentIdeal X KK) (hM : ∀ R ∈ X, _root_.Desingularization.LogRegularModels.IsMonomialIdeal D KK R) (hR : R ∈ X)
    {g : Fin m → ℤ} {r u : Fin m → Fin m → ℤ} (hg : g ∈ newtonExponents X D ξ KK (componentIndices ξ R))
    (hF : IsUnimodularVertex (componentIndices ξ R) (newtonExponents X D ξ KK (componentIndices ξ R)) g r u) {R'' : Subalgebra k K}
    (h : R'' ∈ _root_.Desingularization.LogRegularModels.spec (Algebra.adjoin k ((R : Set K) ∪ Desingularization.WeakFactorization.ToroidalFans.dualConeMonomials D ξ R ((componentIndices ξ R).image r))))
    (hd : _root_.Desingularization.LogRegularModels.Dominates R'' R) : R'' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup X KK := by
  classical
  obtain ⟨L⟩ := nonempty_localMonomialChart hX hR
  have hΓs : ∀ γ ∈ newtonExponents X D ξ KK (componentIndices ξ R), SupportedIn (componentIndices ξ R) γ ∧ ∀ i, 0 ≤ γ i :=
    fun γ hγ => newtonExponents_nonneg hX hR hγ
  have hK := ideal_eq_span_newtonMonomials hX hKK hM hR L
  obtain ⟨A, a₀, hch, hAX, hRA, hgen⟩ :=
    L.exists_generating_chart hX hKK hR (Finset.finite_toSet _) (fun γ hγ => (hΓs γ hγ).2) hK
  obtain ⟨M, hMeq, -, hspec, -⟩ := L.exists_blowup_chart hX hKK hR (fun γ hγ => (hΓs γ hγ).2) hch hAX hgen hg
  refine hspec ?_
  obtain ⟨hR''loc, hR''C⟩ := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.mem_spec_iff.mp h
  have hCR'' := hR''C.1
  have hRR'' : R ≤ R'' := fun x hx => hCR'' (Algebra.subset_adjoin (Or.inl hx))
  have hRloc := (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.mem_spec_iff.mp hRA).2
  have hAB : A ≤ Algebra.adjoin k ((A : Set K) ∪
      {f | ∃ a ∈ M, f = Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial L.chart.e a}) :=
    fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hσ : ∀ v ∈ (componentIndices ξ R).image r, SupportedIn (componentIndices ξ R) v := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
    exact hF.ray_supportedIn i hi
  have hmonB : ∀ c, SupportedIn (componentIndices ξ R) c → (∀ v ∈ (componentIndices ξ R).image r, 0 ≤ intPairing c v) →
      L.monomial c ∈ Algebra.adjoin k ((A : Set K) ∪
        {f | ∃ a ∈ M, f = Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial L.chart.e a}) := by
    intro c hc hcv
    have hcV := (hF.mem_vertexMonoid_iff c hc).mpr (fun i hi => hcv _ (Finset.mem_image_of_mem _ hi))
    have hTc := (L.mem_vertexMonoid_iff _ (fun γ hγ => (hΓs γ hγ).1) (hΓs g hg).1 hc).mp hcV
    rw [← hMeq] at hTc
    exact Algebra.subset_adjoin (Or.inr ⟨_, hTc, L.monomial_eq c⟩)
  have hBR'' : Algebra.adjoin k ((A : Set K) ∪
      {f | ∃ a ∈ M, f = Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial L.chart.e a}) ≤ R'' := by
    rw [Algebra.adjoin_le_iff]
    rintro x (hx | ⟨a, ha, rfl⟩)
    · exact hRR'' (hRloc.1 hx)
    · have hsupp := L.ofChartExponents_supportedIn a
      have hTa : L.toChartExponents (L.ofChartExponents a) = a := L.toChartExponents_ofChartExponents a
      have haV := (L.mem_vertexMonoid_iff _ (fun γ hγ => (hΓs γ hγ).1) (hΓs g hg).1 hsupp).mpr
        (by rw [hTa, ← hMeq]; exact ha)
      have hdual := L.monomial_mem_dualMonomials hX hR hσ hsupp (fun v hv => by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
        exact (hF.mem_vertexMonoid_iff _ hsupp).mp haV i hi)
      rw [← hTa, ← L.monomial_eq]
      exact hCR'' (Algebra.subset_adjoin (Or.inr hdual))
  have hfrac : ∀ x ∈ Algebra.adjoin k ((R : Set K) ∪ Desingularization.WeakFactorization.ToroidalFans.dualConeMonomials D ξ R ((componentIndices ξ R).image r)),
      ∃ a ∈ Algebra.adjoin k ((A : Set K) ∪
        {f | ∃ a ∈ M, f = Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial L.chart.e a}),
      ∃ b ∈ Algebra.adjoin k ((A : Set K) ∪
        {f | ∃ a ∈ M, f = Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial L.chart.e a}),
      _root_.Desingularization.LogRegularModels.IsUnitIn R'' b ∧ x = a / b := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | hx
      · obtain ⟨a, ha, b, hb, hbu, rfl⟩ := hRloc.2 x hx
        exact ⟨a, hAB ha, b, hAB hb,
          Desingularization.SemistableReduction.BirationalAlgebra.Localizations.IsUnitIn.mono hRR'' hbu, rfl⟩
      · obtain ⟨c, hc, hcv, hu⟩ := L.dualMonomials_form hX hR hσ hx
        obtain ⟨a, ha, b, hb, hbu, hab⟩ := hRloc.2 _ hu.1
        refine ⟨a * L.monomial c, Subalgebra.mul_mem _ (hAB ha) (hmonB c hc hcv), b, hAB hb,
          Desingularization.SemistableReduction.BirationalAlgebra.Localizations.IsUnitIn.mono hRR'' hbu, ?_⟩
        rw [mul_div_right_comm, ← hab, div_mul_cancel₀ _ (L.monomial_ne_zero c)]
    | algebraMap t =>
      exact ⟨algebraMap k K t, Subalgebra.algebraMap_mem _ t, 1, Subalgebra.one_mem _,
        Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isUnitIn_one _, (div_one _).symm⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha, b, hb, hbu, rfl⟩ := hx
      obtain ⟨a', ha', b', hb', hbu', rfl⟩ := hy
      refine ⟨a * b' + b * a', Subalgebra.add_mem _ (Subalgebra.mul_mem _ ha hb') (Subalgebra.mul_mem _ hb ha'), b * b',
        Subalgebra.mul_mem _ hb hb', isUnitIn_mul' hbu hbu', ?_⟩
      rw [div_add_div _ _ hbu.2.1 hbu'.2.1]
    | mul x y _ _ hx hy =>
      obtain ⟨a, ha, b, hb, hbu, rfl⟩ := hx
      obtain ⟨a', ha', b', hb', hbu', rfl⟩ := hy
      exact ⟨a * a', Subalgebra.mul_mem _ ha ha', b * b', Subalgebra.mul_mem _ hb hb', isUnitIn_mul' hbu hbu', div_mul_div_comm _ _ _ _⟩
  refine Desingularization.SemistableReduction.BirationalAlgebra.Localizations.mem_spec_iff.mpr ⟨hR''loc, hBR'', fun x hx => ?_⟩
  obtain ⟨c₁, hc₁, c₂, hc₂, hu₂, rfl⟩ := hR''C.2 x hx
  obtain ⟨a₁, ha₁, b₁, hb₁, hu₁, rfl⟩ := hfrac c₁ hc₁
  obtain ⟨a₂, ha₂, b₂, hb₂, hu₂', rfl⟩ := hfrac c₂ hc₂
  have hu₃ : _root_.Desingularization.LogRegularModels.IsUnitIn R'' a₂ := by
    have := isUnitIn_mul' hu₂ hu₂'
    rwa [div_mul_cancel₀ _ hu₂'.2.1] at this
  exact ⟨a₁ * b₂, Subalgebra.mul_mem _ ha₁ hb₂, b₁ * a₂, Subalgebra.mul_mem _ hb₁ ha₂, isUnitIn_mul' hu₁ hu₃, div_div_div_eq _ _ _ _⟩

end
end Desingularization.WeakFactorization.MonomialFans.NormalizedBlowup
