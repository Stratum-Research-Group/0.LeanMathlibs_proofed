import Desingularization.WeakFactorization.Principalization.OrderReduction.CenterBlowup.GenericPoints.PowersOfNonUnits
import Desingularization.WeakFactorization.MonomialTowers.InvariantRounds.InducedPresentations
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RealValuationCenterSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.DvrNonunitRadicalSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.GoodLocusPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.SncOfEtaleLogChartSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.StratumOrdersSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.Principalization.OrderReduction.CenterBlowup.GenericPoints
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization.MonomialTowers Desingularization.WeakFactorization.MonomialTowers.InvariantRounds Desingularization.SemistableReduction.BirationalAlgebra
open Desingularization.WeakFactorization.MonomialTowers.InvariantRounds.ResidualRound (span_subset_span_of_subset_span exists_least_exponent_of_principal exponent_le_of_monomial_div_mem)

universe u

variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]
variable {K : Type u} [Field K] [Algebra k K]

theorem residualExponents_subset {π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (P : LogMonomialPresentation π II R) :
    residualExponents P ⊆ P.initialSize ∪ ⋃ j, P.size j := by
  intro b hb
  simp only [residualExponents, Set.mem_union, Set.mem_iUnion] at hb ⊢
  rcases hb with hb | ⟨j, -, hb⟩
  · exact Or.inl hb
  · exact Or.inr ⟨j, hb⟩

theorem exists_index_lt {π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {z : Subalgebra k K} (hJ : II z ≠ monomialHull π II z) (P : LogMonomialPresentation π II z)
    {μ : Fin P.coordinates.r → ℕ} (hμle : ∀ b ∈ P.initialSize ∪ ⋃ j, P.size j, μ ≤ b) (hMμ : monomialHull π II z = _root_.Desingularization.LogRegularModels.spanIn z {monomial P.coordinates μ})
    {bs : Fin P.coordinates.r → ℕ} (hbs : bs ∈ residualExponents P) : ∃ l, μ l < bs l := by
  by_contra hne
  push Not at hne
  have hEq : bs = μ := by
    funext l
    exact le_antisymm (hne l) (hμle bs (residualExponents_subset P hbs) l)
  rw [hEq] at hbs
  simp only [residualExponents, Set.mem_union, Set.mem_iUnion] at hbs
  rcases hbs with hμ0 | ⟨j, hj, hμj⟩
  · apply hJ
    apply Set.Subset.antisymm (subset_monomialHull π II z)
    rw [hMμ, P.presentation_eq]
    apply span_subset_span_of_subset_span
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact ResidualRound.subset_span _ (Or.inl ⟨μ, hμ0, rfl⟩)
  · apply hj
    show _root_.Desingularization.LogRegularModels.spanIn z (monomial P.coordinates '' P.size j) = monomialHull π II z
    rw [hMμ]
    apply Set.Subset.antisymm
    · apply span_subset_span_of_subset_span
      rintro x ⟨b, hb, rfl⟩
      have hle : μ ≤ b := hμle b (Or.inr (Set.mem_iUnion.2 ⟨j, hb⟩))
      rw [monomial_split P.coordinates hle, mul_comm]
      exact mul_mem_spanIn (monomial_mem P.coordinates P.snc _) (ResidualRound.subset_span _ (Set.mem_singleton _))
    · apply span_subset_span_of_subset_span
      intro x hx
      rw [Set.mem_singleton_iff] at hx
      subst hx
      exact ResidualRound.subset_span _ ⟨μ, hμj, rfl⟩

private theorem coord_e_mem_nonUnits_aux {R : Subalgebra k K} {πR : Set K}
    (C : _root_.Desingularization.LogRegularModels.LogCoordinates R πR) (hs : SncCoordinates C) (i : Fin C.r) :
    ((C.e i : Kˣ) : K) ∈ _root_.Desingularization.LogRegularModels.nonUnits R := by
  rw [C.maxl]
  apply ResidualRound.subset_span
  refine Or.inl ⟨Pi.single i 1, (hs _).2 (fun j => ?_), ?_, ?_⟩
  · by_cases h : j = i
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]
  · intro h
    have := congrFun h i
    simp at this
  · rw [Fintype.prod_eq_single i (fun j hj => by simp [Pi.single_eq_of_ne hj])]
    simp

private theorem coord_y_mem_nonUnits_aux {R : Subalgebra k K} {πR : Set K}
    (C : _root_.Desingularization.LogRegularModels.LogCoordinates R πR) (t : Fin C.c) :
    C.y t ∈ _root_.Desingularization.LogRegularModels.nonUnits R := by
  rw [C.maxl]
  exact ResidualRound.subset_span _ (Or.inr ⟨t, rfl⟩)

private theorem le_of_mem_spec_aux {A R : Subalgebra k K} (h : R ∈ _root_.Desingularization.LogRegularModels.spec A) : A ≤ R := by
  obtain ⟨p, -, rfl⟩ := h
  intro x hx
  simp only [_root_.Desingularization.LogRegularModels.localizationAt]
  exact Algebra.subset_adjoin (Set.mem_union_left _ hx)

theorem coordinates_of_mem_genericPoints (hLN : PresentationsExtendToChart k) (hNI : ResidualExponentsIntrinsic k) {X : _root_.Desingularization.LogRegularModels.Model k K} {π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {ρ₀ : ℕ}
    (h3 : ResidualPrincipalInput X π II ρ₀) {z : Subalgebra k K} (hz : z ∈ nonMonomialLocusGenericPoints X π II ρ₀) (P : LogMonomialPresentation π II z) : GenericCoordinates P := by
  classical
  have hS := subalgebraSpectrumProperties k
  obtain ⟨⟨hSnc, hCoh, -, hPrinc, -⟩, -, hHL⟩ := h3
  obtain ⟨hzX, hzLoc, hzGen⟩ := hz
  obtain ⟨hzne, hzord⟩ := hzLoc
  obtain ⟨μ, hμE, hμle, hMμ⟩ := exists_minimal_exponent hSnc hzX (hPrinc z hzX) P
  obtain ⟨β, hβ, hβle⟩ := hHL z hzX ⟨hzne, hzord⟩ P
  obtain ⟨l, hl⟩ := exists_index_lt hzne P hμle hMμ hβ
  obtain ⟨A, hA, hzA, hAX, hind⟩ := hLN K X π II z P hSnc hCoh hzX
  let B : Finset (Fin P.coordinates.c) :=
    Finset.univ.filter (fun t => ∃ j ∈ hullIndices P, P.unit j = t)
  obtain ⟨ξ, hξz, hcl, heU, hyU, -⟩ :=
    _root_.Desingularization.SemistableReduction.SingularLocusIdeals.SncLogCoordProperties.exists_face_point_trdeg_eq
      (LogCharts.LogChartProperties.dimensionFormulaAtPoint k) P.coordinates ⟨A, hA, hzA⟩ P.snc {l} B
  have hzξ : z ≤ ξ := le_of_mem_spec_aux hξz
  have hξA : ξ ∈ _root_.Desingularization.LogRegularModels.spec A := hS.trans hzA hξz
  have hξX : ξ ∈ X := hAX hξA
  have hξloc : IsLocalSubalgebra ξ := (hS.spec_iff.mp hξz).1
  have hcl_mem : ∀ x ∈ _root_.Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal ξ z,
      x ∈ _root_.Desingularization.LogRegularModels.nonUnits ξ := fun x hx => hx.2 hzξ
  have hel : ((P.coordinates.e l : Kˣ) : K) ∈ _root_.Desingularization.LogRegularModels.nonUnits ξ :=
    hcl_mem _ (by rw [hcl]; exact ResidualRound.subset_span _ (Or.inl ⟨l, by simp, rfl⟩))
  have hyB : ∀ t ∈ B, P.coordinates.y t ∈ _root_.Desingularization.LogRegularModels.nonUnits ξ := fun t ht =>
    hcl_mem _ (by rw [hcl]; exact ResidualRound.subset_span _ (Or.inr ⟨t, ht, rfl⟩))
  have hel_mem : ((P.coordinates.e l : Kˣ) : K) ∈ ξ := hel.1
  have hel0 : ((P.coordinates.e l : Kˣ) : K) ≠ 0 := Units.ne_zero _
  obtain ⟨P'', σ, τ, hσ, hτ, he, heUi, hyτ, hyUi, hsize, hinit⟩ := hind ξ hξA
  have hσl : ∀ i'', σ i'' = l := by
    intro i''
    by_contra h
    have hu := heU (σ i'') (by simpa using h)
    exact ((heUi (σ i'')).mp hu) i'' rfl
  obtain ⟨i0, hi0⟩ : ∃ i0, σ i0 = l := by
    by_contra h
    push Not at h
    exact hel.2 ((heUi l).mpr h)
  have huniq : ∀ i'', i'' = i0 := fun i'' => hσ ((hσl i'').trans hi0.symm)
  have hmon : ∀ b : Fin P.coordinates.r → ℕ,
      monomial P''.coordinates (b ∘ σ) = ((P.coordinates.e l : Kˣ) : K) ^ b l :=
    fun b => monomial_restrict_single P.coordinates P''.coordinates σ l i0 huniq hi0 he b
  have hyτ_non : ∀ j'', P.coordinates.y (P.unit (τ j'')) ∈ _root_.Desingularization.LogRegularModels.nonUnits ξ := fun j'' =>
    ⟨hzξ (coord_y_mem_nonUnits_aux P.coordinates _).1, fun hu => (hyUi (τ j'')).mp hu j'' rfl⟩
  have hunit_nonhull : ∀ j, _root_.Desingularization.LogRegularModels.IsUnitIn ξ (P.coordinates.y (P.unit j)) → j ∉ hullIndices P := by
    intro j hu hj
    have hB : P.unit j ∈ B := by
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨j, hj, rfl⟩
    exact (hyB _ hB).2 hu
  have hres_gt : ∀ b ∈ residualExponents P, μ l < b l := fun b hb => lt_of_lt_of_le hl (hβle b hb l)
  have hE''_sub : ∀ a ∈ P''.initialSize ∪ ⋃ j'', P''.size j'',
      ∃ b ∈ P.initialSize ∪ ⋃ j, P.size j, a = b ∘ σ := by
    rintro a (ha | ha)
    · rw [hinit] at ha
      obtain ⟨b, hb, rfl⟩ := ha
      refine ⟨b, ?_, rfl⟩
      rcases hb with hb | hb
      · exact Or.inl hb
      · simp only [Set.mem_iUnion] at hb
        obtain ⟨j, -, hb⟩ := hb
        exact Or.inr (Set.mem_iUnion.2 ⟨j, hb⟩)
    · rw [Set.mem_iUnion] at ha
      obtain ⟨j'', ha⟩ := ha
      rw [hsize] at ha
      obtain ⟨b, hb, rfl⟩ := ha
      exact ⟨b, Or.inr (Set.mem_iUnion.2 ⟨τ j'', hb⟩), rfl⟩
  have hE''_mem : ∀ b ∈ P.initialSize ∪ ⋃ j, P.size j,
      b ∘ σ ∈ P''.initialSize ∪ ⋃ j'', P''.size j'' := by
    rintro b (hb | hb)
    · left
      rw [hinit]
      exact ⟨b, Or.inl hb, rfl⟩
    · rw [Set.mem_iUnion] at hb
      obtain ⟨j, hb⟩ := hb
      by_cases hu : _root_.Desingularization.LogRegularModels.IsUnitIn ξ (P.coordinates.y (P.unit j))
      · left
        rw [hinit]
        exact ⟨b, Or.inr (Set.mem_iUnion.2 ⟨j, Set.mem_iUnion.2 ⟨hu, hb⟩⟩), rfl⟩
      · have h' : ¬ ∀ j'', τ j'' ≠ j := fun h => hu ((hyUi j).mpr h)
        push Not at h'
        obtain ⟨j'', hj''⟩ := h'
        right
        rw [Set.mem_iUnion]
        refine ⟨j'', ?_⟩
        rw [hsize]
        exact ⟨b, by rw [hj'']; exact hb, rfl⟩
  obtain ⟨μ'', hμ''E, hμ''le, hM''⟩ := exists_minimal_exponent hSnc hξX (hPrinc ξ hξX) P''
  obtain ⟨b₀, hb₀E, rfl⟩ := hE''_sub μ'' hμ''E
  have hb₀l : b₀ l = μ l := by
    apply le_antisymm
    · have h0 := (hμ''le _ (hE''_mem μ hμE)) i0
      simpa [Function.comp, hi0] using h0
    · exact hμle b₀ hb₀E l
  have hhullξ : monomialHull π II ξ = _root_.Desingularization.LogRegularModels.spanIn ξ {((P.coordinates.e l : Kˣ) : K) ^ μ l} := by
    rw [hM'', hmon, hb₀l]
  have hIIsub : II ξ ⊆ powMulNonUnits ξ ((P.coordinates.e l : Kˣ) : K) (μ l) := by
    rw [P''.presentation_eq]
    apply spanIn_subset_powMulNonUnits hS hξloc
    rintro x (⟨a, ha, rfl⟩ | hx)
    · rw [hinit] at ha
      obtain ⟨b, hb, rfl⟩ := ha
      simp only [hmon]
      apply pow_mem_powMulNonUnits hS hξloc hel
      apply hres_gt
      simp only [residualExponents, Set.mem_union, Set.mem_iUnion]
      rcases hb with hb | hb
      · exact Or.inl hb
      · simp only [Set.mem_iUnion] at hb
        obtain ⟨j, hu, hb⟩ := hb
        exact Or.inr ⟨j, hunit_nonhull j hu, hb⟩
    · rw [Set.mem_iUnion] at hx
      obtain ⟨j'', a, ha, rfl⟩ := hx
      rw [hsize] at ha
      obtain ⟨b, hb, rfl⟩ := ha
      simp only [hmon, hyτ j'']
      exact pow_mul_mem_powMulNonUnits hS hξloc hel_mem (hyτ_non j'')
        (hμle b (Or.inr (Set.mem_iUnion.2 ⟨τ j'', hb⟩)) l)
  have hξne : II ξ ≠ monomialHull π II ξ := by
    intro hEq
    have hmem : ((P.coordinates.e l : Kˣ) : K) ^ μ l ∈ II ξ := by
      rw [hEq, hhullξ]
      exact ResidualRound.subset_span _ (Set.mem_singleton _)
    exact pow_notMem_powMulNonUnits hel0 (μ l) (hIIsub hmem)
  have hτhull : ∀ j'', j'' ∈ hullIndices P'' → τ j'' ∈ hullIndices P := by
    intro j'' hj''
    by_contra hnot
    have hsub : _root_.Desingularization.LogRegularModels.spanIn ξ (monomial P''.coordinates '' P''.size j'') ⊆
        powMulNonUnits ξ ((P.coordinates.e l : Kˣ) : K) (μ l) := by
      apply spanIn_subset_powMulNonUnits hS hξloc
      rintro x ⟨a, ha, rfl⟩
      rw [hsize] at ha
      obtain ⟨b, hb, rfl⟩ := ha
      simp only [hmon]
      apply pow_mem_powMulNonUnits hS hξloc hel
      apply hres_gt
      simp only [residualExponents, Set.mem_union, Set.mem_iUnion]
      exact Or.inr ⟨τ j'', hnot, hb⟩
    have hj : _root_.Desingularization.LogRegularModels.spanIn ξ (monomial P''.coordinates '' P''.size j'') = monomialHull π II ξ := hj''
    have hmem : ((P.coordinates.e l : Kˣ) : K) ^ μ l ∈
        _root_.Desingularization.LogRegularModels.spanIn ξ (monomial P''.coordinates '' P''.size j'') := by
      rw [hj, hhullξ]
      exact ResidualRound.subset_span _ (Set.mem_singleton _)
    exact pow_notMem_powMulNonUnits hel0 (μ l) (hsub hmem)
  have hordz : Nat.card (hullIndices P) ≤ ρ₀ := by
    unfold OrderAtLeast at hzord
    push Not at hzord
    obtain ⟨P₀, hP₀⟩ := hzord
    have heq := (hNI K X π II z P P₀ hSnc hzX (hPrinc z hzX) hzne).1
    rw [heq]
    have hc : Nat.card (hullIndices P₀) = Fintype.card
        { j // _root_.Desingularization.LogRegularModels.spanIn z (monomial P₀.coordinates '' P₀.size j) = monomialHull π II z } := by
      rw [← Nat.card_eq_fintype_card]
      rfl
    omega
  have hξord : ¬ OrderAtLeast π II ξ (ρ₀ + 1) := by
    intro h
    have h1 := h P''
    have h2 : Fintype.card
        { j'' // _root_.Desingularization.LogRegularModels.spanIn ξ (monomial P''.coordinates '' P''.size j'') = monomialHull π II ξ } ≤
        Nat.card (hullIndices P) := by
      rw [← Nat.card_eq_fintype_card]
      exact Nat.card_le_card_of_injective (fun j'' => ⟨τ j''.1, hτhull j''.1 j''.2⟩)
        (fun a b hab => Subtype.ext (hτ (congrArg Subtype.val hab)))
    omega
  have hξeq : ξ = z := hzGen ξ hξX ⟨hξne, hξord⟩ hzξ
  subst hξeq
  constructor
  · have hall : ∀ i, i = l := by
      intro i
      by_contra h
      have hu := heU i (by simpa using h)
      exact (coord_e_mem_nonUnits_aux P.coordinates P.snc i).2 hu
    have hcard : Fintype.card (Fin P.coordinates.r) = 1 := Fintype.card_eq_one_iff.mpr ⟨l, hall⟩
    simpa using hcard
  · intro t
    by_contra h
    have ht : t ∉ B := by
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
      exact h
    exact (coord_y_mem_nonUnits_aux P.coordinates t).2 (hyU t ht)

theorem generic_point_characterization_of (hLN : PresentationsExtendToChart k) (hNI : ResidualExponentsIntrinsic k) : GenericPointCharacterization k := by
  intro K _ _ X π II ρ₀ h3
  refine ⟨fun z hz P => coordinates_of_mem_genericPoints hLN hNI h3 hz P, ?_⟩
  intro z hzX hloc hP
  obtain ⟨P, hP⟩ := hP
  exact mem_genericPoints_of_coordinates h3 hzX hloc P hP

end Desingularization.WeakFactorization.Principalization.OrderReduction.CenterBlowup.GenericPoints
