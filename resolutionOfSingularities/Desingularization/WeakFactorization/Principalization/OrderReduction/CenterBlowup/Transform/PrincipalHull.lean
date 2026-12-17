import Desingularization.WeakFactorization.Principalization.OrderReduction.CenterBlowup.Transform.TransformedPresentation
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BlowupDominationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.PrincipalBlowupDominationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RealValuationCenterSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.DvrNonunitRadicalSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.GoodLocusPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.SncOfEtaleLogChartSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.StratumOrdersSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.Principalization.OrderReduction.CenterBlowup.Transform
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization.MonomialTowers Desingularization.WeakFactorization.MonomialTowers.InvariantRounds Desingularization.SemistableReduction.BirationalAlgebra

universe u

variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {K : Type u} [Field K] [Algebra k K]

private theorem aux_subset_spanIn {R : Subalgebra k K} (S : Set K) : S ⊆ _root_.Desingularization.LogRegularModels.spanIn R S :=
  fun _ hx => Submodule.subset_span hx

private theorem aux_spanIn_subset {R : Subalgebra k K} {S T : Set K} (h : S ⊆ _root_.Desingularization.LogRegularModels.spanIn R T) :
    _root_.Desingularization.LogRegularModels.spanIn R S ⊆ _root_.Desingularization.LogRegularModels.spanIn R T :=
  SetLike.coe_subset_coe.2 (Submodule.span_le.2 h)

private theorem aux_spanIn_mono {R : Subalgebra k K} {S T : Set K} (h : S ⊆ T) :
    _root_.Desingularization.LogRegularModels.spanIn R S ⊆ _root_.Desingularization.LogRegularModels.spanIn R T :=
  SetLike.coe_subset_coe.2 (Submodule.span_mono h)

private theorem aux_mul_mem_spanIn {R : Subalgebra k K} {S : Set K} {r x : K} (hr : r ∈ R) (hx : x ∈ _root_.Desingularization.LogRegularModels.spanIn R S) :
    r * x ∈ _root_.Desingularization.LogRegularModels.spanIn R S := by
  show r * x ∈ ((Submodule.span (↥R) S : Submodule ↥R K) : Set K)
  have := Submodule.smul_mem (Submodule.span (↥R) S) (⟨r, hr⟩ : ↥R) hx
  simpa [Subalgebra.smul_def] using this

private theorem mem_monomialHull_iff {π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} {x : K} :
    x ∈ monomialHull π II R ↔ ∀ S, S ⊆ _root_.Desingularization.LogRegularModels.monomials π R → II R ⊆ _root_.Desingularization.LogRegularModels.spanIn R S → x ∈ _root_.Desingularization.LogRegularModels.spanIn R S := by
  simp only [monomialHull, Set.mem_iInter, Set.mem_ofPred_eq, and_imp]

private theorem aux_monomial_ne_zero {R : Subalgebra k K} {πR : Set K} (Cd : _root_.Desingularization.LogRegularModels.LogCoordinates R πR) (a : Fin Cd.r → ℕ) :
    monomial Cd a ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _ _ => pow_ne_zero _ (Units.ne_zero _)

theorem hull_principal_over_center (hMH : MonomialHullEq k) (hNI : ResidualExponentsIntrinsic k) (hP : PermissibleBlowup k) (hCC : CoordinateChart' k)
    {X : _root_.Desingularization.LogRegularModels.Model k K} {π II C : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {ρ₀ : ℕ} (h3 : ResidualPrincipalInput X π II ρ₀) (hG : GoodCenter X π II ρ₀ C)
    {R R' : Subalgebra k K} (hR : R ∈ X) (h1 : (1 : K) ∉ C R) (hR' : R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup X C) (hd : _root_.Desingularization.LogRegularModels.Dominates R' R) :
    Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (monomialHull (_root_.Desingularization.LogRegularModels.pullback X (Desingularization.SemistableReduction.BallPresentations.mulIdeal π C)) (_root_.Desingularization.LogRegularModels.pullback X II)) R' ∧
    (_root_.Desingularization.LogRegularModels.pullback X II R' ≠ monomialHull (_root_.Desingularization.LogRegularModels.pullback X (Desingularization.SemistableReduction.BallPresentations.mulIdeal π C)) (_root_.Desingularization.LogRegularModels.pullback X II) R' →
      OrderAtLeast (_root_.Desingularization.LogRegularModels.pullback X (Desingularization.SemistableReduction.BallPresentations.mulIdeal π C)) (_root_.Desingularization.LogRegularModels.pullback X II) R' ρ₀) ∧
    (InNonMonomialLocus (_root_.Desingularization.LogRegularModels.pullback X (Desingularization.SemistableReduction.BallPresentations.mulIdeal π C)) (_root_.Desingularization.LogRegularModels.pullback X II) ρ₀ R' →
      ∀ P' : LogMonomialPresentation (_root_.Desingularization.LogRegularModels.pullback X (Desingularization.SemistableReduction.BallPresentations.mulIdeal π C)) (_root_.Desingularization.LogRegularModels.pullback X II) R', ∃ b ∈ residualExponents P', ∀ b' ∈ residualExponents P', b ≤ b') := by
  classical
  obtain ⟨hS, -, hLog, -, -⟩ := h3.1
  obtain ⟨hPerm, -, -⟩ := id hG
  obtain ⟨P⟩ := hLog R hR
  obtain ⟨μ, i, hμ, hle, hH, ⟨j₀, hj₀⟩, hCR, hIIC, hρ, hres⟩ := good_center_facts hMH h3 hG hR h1 P
  set T : Finset (Fin P.coordinates.c) := (Finset.univ.filter (fun j => j ∈ hullIndices P)).image P.unit with hTdef
  have hmemT : ∀ j, P.unit j ∈ T ↔ j ∈ hullIndices P := by
    intro j
    simp only [hTdef, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨j', hj', e⟩ => P.unit_injective e ▸ hj', fun h => ⟨j, h, rfl⟩⟩
  have hCR' : C R = _root_.Desingularization.LogRegularModels.spanIn R ((fun i => ((P.coordinates.e i : Kˣ) : K)) '' ↑({i} : Finset (Fin P.coordinates.r)) ∪ P.coordinates.y '' ↑T) := by
    rw [hCR]
    congr 1
    ext x
    simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_image, Finset.coe_singleton, Set.mem_singleton_iff,
      Finset.mem_coe]
    constructor
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · exact Or.inl ⟨i, rfl, rfl⟩
      · exact Or.inr ⟨_, (hmemT j).2 hj, rfl⟩
    · rintro (⟨_, rfl, rfl⟩ | ⟨t, ht, rfl⟩)
      · exact Or.inl rfl
      · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ht
        exact Or.inr ⟨j, (hmemT j).1 ht, rfl⟩
  obtain ⟨Cd', g, i₀, ζ, fe, fy, ue, uy, hsnc, hgC, hζ, hg, hue, huy, hee, hyy, -, hfyl, -, -, -, -, hfyinj, -⟩ :=
    hCC K X π C R R' P.coordinates {i} T hS hPerm hR P.snc (Or.inl ⟨i, by simp⟩) hCR' hR' hd
  have hloc : IsLocalSubalgebra R' :=
    (_root_.Desingularization.WeakFactorization.MonomialTowers.TowerComposition.isLocal_and_dominates_of_mem_normalizedBlowup hR').1
  obtain ⟨hRR, hnuRR⟩ := id hd
  have hpull : ∀ J : _root_.Desingularization.LogRegularModels.IdealSheaf k K, _root_.Desingularization.LogRegularModels.pullback X J R' = _root_.Desingularization.LogRegularModels.spanIn R' (J R) :=
    fun J => Desingularization.SemistableReduction.SchemeModels.ValuationCenters.pull_eq_spanIn_of_dominates
      hS.is_variety hloc hR hd
  have hS' := (hP K X π C hS hPerm).1
  
  have hgU : _root_.Desingularization.WeakFactorization.MonomialTowers.IsUnitTimesMonomial Cd' g := by
    rw [hg]
    exact _root_.Desingularization.WeakFactorization.MonomialTowers.IsUnitTimesMonomial.mul Cd' (_root_.Desingularization.WeakFactorization.MonomialTowers.IsUnitTimesMonomial.of_isUnitIn Cd' hζ)
      (_root_.Desingularization.WeakFactorization.MonomialTowers.IsUnitTimesMonomial.coord Cd' i₀)
  have he : ∀ a, _root_.Desingularization.WeakFactorization.MonomialTowers.IsUnitTimesMonomial Cd' (monomial P.coordinates a) := by
    intro a
    show _root_.Desingularization.WeakFactorization.MonomialTowers.IsUnitTimesMonomial Cd' (∏ l, ((P.coordinates.e l : Kˣ) : K) ^ a l)
    apply _root_.Desingularization.WeakFactorization.MonomialTowers.IsUnitTimesMonomial.prod Cd' Finset.univ
    intro l _
    apply _root_.Desingularization.WeakFactorization.MonomialTowers.IsUnitTimesMonomial.pow Cd'
    rw [hee l]
    refine _root_.Desingularization.WeakFactorization.MonomialTowers.IsUnitTimesMonomial.mul Cd' (_root_.Desingularization.WeakFactorization.MonomialTowers.IsUnitTimesMonomial.mul Cd' ?_
      (_root_.Desingularization.WeakFactorization.MonomialTowers.IsUnitTimesMonomial.of_isUnitIn Cd' (hue l))) ?_
    · split_ifs
      · exact hgU
      · exact _root_.Desingularization.WeakFactorization.MonomialTowers.IsUnitTimesMonomial.one Cd'
    · rcases fe l with _ | i'
      · exact _root_.Desingularization.WeakFactorization.MonomialTowers.IsUnitTimesMonomial.one Cd'
      · exact _root_.Desingularization.WeakFactorization.MonomialTowers.IsUnitTimesMonomial.coord Cd' i'
  set G : Fin P.coefficient' → K := fun j => (if P.unit j ∈ T then g else 1) * uy (P.unit j) with hGdef
  have hGH : ∀ j ∈ hullIndices P, G j = g * uy (P.unit j) := by
    intro j hj
    simp only [hGdef, if_pos ((hmemT j).2 hj)]
  have hGnH : ∀ j ∉ hullIndices P, G j = uy (P.unit j) := by
    intro j hj
    simp only [hGdef, if_neg (mt (hmemT j).1 hj), one_mul]
  have hGunit : ∀ j ∉ hullIndices P, _root_.Desingularization.LogRegularModels.IsUnitIn R' (G j) := by
    intro j hj
    rw [hGnH j hj]
    exact huy _
  have hGm : ∀ j a, _root_.Desingularization.WeakFactorization.MonomialTowers.IsUnitTimesMonomial Cd' (monomial P.coordinates a * G j) := by
    intro j a
    refine _root_.Desingularization.WeakFactorization.MonomialTowers.IsUnitTimesMonomial.mul Cd' (he a) (_root_.Desingularization.WeakFactorization.MonomialTowers.IsUnitTimesMonomial.mul Cd' ?_
      (_root_.Desingularization.WeakFactorization.MonomialTowers.IsUnitTimesMonomial.of_isUnitIn Cd' (huy _)))
    split_ifs
    · exact hgU
    · exact _root_.Desingularization.WeakFactorization.MonomialTowers.IsUnitTimesMonomial.one Cd'
  have hIIeq : _root_.Desingularization.LogRegularModels.pullback X II R' = _root_.Desingularization.LogRegularModels.spanIn R' (monomial P.coordinates '' P.initialSize ∪
      ⋃ j, (fun a => monomial P.coordinates a * P.coordinates.y (P.unit j)) '' P.size j) := by
    rw [hpull II, P.presentation_eq, Desingularization.SemistableReduction.SchemeModels.Domination.spanIn_spanIn hRR]
  
  have hIIsub : _root_.Desingularization.LogRegularModels.pullback X II R' ⊆ _root_.Desingularization.LogRegularModels.spanIn R' {g * monomial P.coordinates μ} := by
    rw [hpull II]
    apply aux_spanIn_subset
    intro f hf
    have hsub2 : Desingularization.SemistableReduction.BallPresentations.mulIdeal C (monomialHull π II) R ⊆
        _root_.Desingularization.LogRegularModels.spanIn R' {g * monomial P.coordinates μ} := by
      show _root_.Desingularization.LogRegularModels.spanIn R {f | ∃ a ∈ C R, ∃ b ∈ monomialHull π II R, f = a * b} ⊆ _
      refine (Desingularization.SemistableReduction.SchemeModels.Domination.spanIn_mono hRR _).trans
        (aux_spanIn_subset ?_)
      rintro _ ⟨a, ha, b, hb, rfl⟩
      have ha' : a ∈ _root_.Desingularization.LogRegularModels.spanIn R' {g} := by
        rw [← hgC, hpull C]
        exact aux_subset_spanIn _ ha
      rw [hμ] at hb
      obtain ⟨r, hr, rfl⟩ := Desingularization.SemistableReduction.SingularLocusIdeals.SncLogCoordProperties.mem_spanIn_singleton_iff.1 ha'
      obtain ⟨s, hs, rfl⟩ := Desingularization.SemistableReduction.SingularLocusIdeals.SncLogCoordProperties.mem_spanIn_singleton_iff.1 hb
      exact Desingularization.SemistableReduction.SingularLocusIdeals.SncLogCoordProperties.mem_spanIn_singleton_iff.2 ⟨r * s, R'.mul_mem hr (hRR hs), by ring⟩
    exact hsub2 (hIIC hf)
  have hmon : g * monomial P.coordinates μ ∈
      _root_.Desingularization.LogRegularModels.monomials (_root_.Desingularization.LogRegularModels.pullback X (Desingularization.SemistableReduction.BallPresentations.mulIdeal π C)) R' :=
    mem_monomials_of_monomialUpToUnit hS' hR' Cd' hsnc (_root_.Desingularization.WeakFactorization.MonomialTowers.IsUnitTimesMonomial.mul Cd' hgU (he μ))
  have hhull_le : monomialHull (_root_.Desingularization.LogRegularModels.pullback X (Desingularization.SemistableReduction.BallPresentations.mulIdeal π C))
      (_root_.Desingularization.LogRegularModels.pullback X II) R' ⊆ _root_.Desingularization.LogRegularModels.spanIn R' {g * monomial P.coordinates μ} :=
    fun x hx => mem_monomialHull_iff.1 hx _ (Set.singleton_subset_iff.2 hmon) hIIsub
  have hII_hull : _root_.Desingularization.LogRegularModels.pullback X II R' ⊆ monomialHull (_root_.Desingularization.LogRegularModels.pullback X (Desingularization.SemistableReduction.BallPresentations.mulIdeal π C))
      (_root_.Desingularization.LogRegularModels.pullback X II) R' :=
    fun x hx => mem_monomialHull_iff.2 fun _ _ hS => hS hx
  have hhull_smul : ∀ r ∈ R', ∀ x ∈ monomialHull (_root_.Desingularization.LogRegularModels.pullback X (Desingularization.SemistableReduction.BallPresentations.mulIdeal π C))
      (_root_.Desingularization.LogRegularModels.pullback X II) R', r * x ∈ monomialHull (_root_.Desingularization.LogRegularModels.pullback X (Desingularization.SemistableReduction.BallPresentations.mulIdeal π C))
      (_root_.Desingularization.LogRegularModels.pullback X II) R' :=
    fun r hr x hx => mem_monomialHull_iff.2 fun S hS hIS => aux_mul_mem_spanIn hr (mem_monomialHull_iff.1 hx S hS hIS)
  have hAeq_of : g * monomial P.coordinates μ ∈ monomialHull (_root_.Desingularization.LogRegularModels.pullback X (Desingularization.SemistableReduction.BallPresentations.mulIdeal π C))
      (_root_.Desingularization.LogRegularModels.pullback X II) R' → monomialHull (_root_.Desingularization.LogRegularModels.pullback X (Desingularization.SemistableReduction.BallPresentations.mulIdeal π C))
      (_root_.Desingularization.LogRegularModels.pullback X II) R' = _root_.Desingularization.LogRegularModels.spanIn R' {g * monomial P.coordinates μ} := by
    intro hgx
    refine Set.Subset.antisymm hhull_le fun y hy => ?_
    obtain ⟨r, hr, rfl⟩ := Desingularization.SemistableReduction.SingularLocusIdeals.SncLogCoordProperties.mem_spanIn_singleton_iff.1 hy
    exact hhull_smul r hr _ hgx
  by_cases hgen : ∀ j, ∃ t', fy (P.unit j) = some (Sum.inr t')
  · 
    choose t ht using hgen
    have hy : ∀ j, P.coordinates.y (P.unit j) = G j * Cd'.y (t j) := by
      intro j
      have h := hyy (P.unit j)
      rw [ht j] at h
      rw [h]
    have htinj : Function.Injective t := by
      intro j₁ j₂ h
      apply P.unit_injective
      apply hfyinj
      · rw [ht j₁, ht j₂, h]
      · rw [ht j₁]
        simp
    let P'' := transformedPresentation P (_root_.Desingularization.LogRegularModels.pullback X (Desingularization.SemistableReduction.BallPresentations.mulIdeal π C)) (_root_.Desingularization.LogRegularModels.pullback X II) Cd' hsnc G t htinj hy he hGm hIIeq
    have hMH'' : monomialHull (_root_.Desingularization.LogRegularModels.pullback X (Desingularization.SemistableReduction.BallPresentations.mulIdeal π C)) (_root_.Desingularization.LogRegularModels.pullback X II) R' = _root_.Desingularization.LogRegularModels.spanIn R' (monomial Cd' ''
        ((fun a => exponentOf Cd' (monomial P.coordinates a)) '' P.initialSize ∪
          ⋃ j, (fun a => exponentOf Cd' (monomial P.coordinates a * G j)) '' P.size j)) :=
      hMH K (_root_.Desingularization.LogRegularModels.normalizedBlowup X C) (_root_.Desingularization.LogRegularModels.pullback X (Desingularization.SemistableReduction.BallPresentations.mulIdeal π C)) (_root_.Desingularization.LogRegularModels.pullback X II) R' P'' hS' hR'
    
    have hgx_in : ∀ j ∈ hullIndices P, ∃ c ∈ R', g * monomial P.coordinates μ =
        c * monomial Cd' (exponentOf Cd' (monomial P.coordinates μ * G j)) := by
      intro j hj
      obtain ⟨w, hw, hwe⟩ := monomial_exponentOf Cd' (hGm j μ)
      refine ⟨w⁻¹ * (uy (P.unit j))⁻¹, R'.mul_mem hw.2.2 (huy _).2.2, ?_⟩
      rw [hwe, hGH j hj]
      have h1 := hw.2.1
      have h2 := (huy (P.unit j)).2.1
      field_simp
    have hgx : g * monomial P.coordinates μ ∈ monomialHull (_root_.Desingularization.LogRegularModels.pullback X (Desingularization.SemistableReduction.BallPresentations.mulIdeal π C)) (_root_.Desingularization.LogRegularModels.pullback X II) R' := by
      obtain ⟨c, hc, hce⟩ := hgx_in j₀ hj₀
      rw [hce, hMH'']
      refine aux_mul_mem_spanIn hc (aux_subset_spanIn _ ⟨_, Or.inr (Set.mem_iUnion.2 ⟨j₀, μ, (hH j₀).1 hj₀, rfl⟩), rfl⟩)
    have hAeq := hAeq_of hgx
    have hA : Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (monomialHull (_root_.Desingularization.LogRegularModels.pullback X (Desingularization.SemistableReduction.BallPresentations.mulIdeal π C)) (_root_.Desingularization.LogRegularModels.pullback X II)) R' :=
      ⟨_, hAeq⟩
    have hsubH : hullIndices P ⊆ hullIndices P'' := by
      intro j hj
      show _root_.Desingularization.LogRegularModels.spanIn R' (monomial Cd' '' ((fun a => exponentOf Cd' (monomial P.coordinates a * G j)) '' P.size j)) =
        monomialHull (_root_.Desingularization.LogRegularModels.pullback X (Desingularization.SemistableReduction.BallPresentations.mulIdeal π C)) (_root_.Desingularization.LogRegularModels.pullback X II) R'
      refine Set.Subset.antisymm ?_ ?_
      · rw [hMH'']
        exact aux_spanIn_mono (Set.image_mono (Set.subset_union_of_subset_right (Set.subset_iUnion
          (fun j => (fun a => exponentOf Cd' (monomial P.coordinates a * G j)) '' P.size j) j) _))
      · rw [hAeq]
        refine aux_spanIn_subset (Set.singleton_subset_iff.2 ?_)
        obtain ⟨c, hc, hce⟩ := hgx_in j hj
        rw [hce]
        exact aux_mul_mem_spanIn hc (aux_subset_spanIn _ ⟨_, ⟨μ, (hH j).1 hj, rfl⟩, rfl⟩)
    refine ⟨hA, ?_, ?_⟩
    · intro hne
      unfold OrderAtLeast
      intro P'
      rw [← card_active_eq P', ← (hNI K (_root_.Desingularization.LogRegularModels.normalizedBlowup X C) (_root_.Desingularization.LogRegularModels.pullback X (Desingularization.SemistableReduction.BallPresentations.mulIdeal π C)) (_root_.Desingularization.LogRegularModels.pullback X II) R' P'' P' hS' hR' hA hne).1]
      exact hρ.trans (Nat.card_mono (Set.toFinite _) hsubH)
    · intro hNL P'
      obtain ⟨hne, hnot⟩ := hNL
      have hle1 : Nat.card (hullIndices P'') ≤ ρ₀ := by
        by_contra hcon
        apply hnot
        unfold OrderAtLeast
        intro P1
        rw [← card_active_eq P1, ← (hNI K (_root_.Desingularization.LogRegularModels.normalizedBlowup X C) (_root_.Desingularization.LogRegularModels.pullback X (Desingularization.SemistableReduction.BallPresentations.mulIdeal π C)) (_root_.Desingularization.LogRegularModels.pullback X II) R' P'' P1 hS' hR' hA hne).1]
        omega
      have hHeq : hullIndices P = hullIndices P'' := by
        refine Set.eq_of_subset_of_ncard_le hsubH ?_ (Set.toFinite _)
        have h := hle1.trans hρ
        rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq] at h
        exact h
      obtain ⟨b, hb, hbmin⟩ := hres
      
      have hsrc : ∀ e ∈ residualExponents P'', ∃ a ∈ residualExponents P, ∃ v, _root_.Desingularization.LogRegularModels.IsUnitIn R' v ∧
          e = exponentOf Cd' (monomial P.coordinates a * v) := by
        intro e he'
        rcases he' with ⟨a, ha, rfl⟩ | he'
        · exact ⟨a, Or.inl ha, 1, ⟨R'.one_mem, one_ne_zero, by simp⟩, by rw [mul_one]⟩
        · simp only [Set.mem_iUnion] at he'
          obtain ⟨j, hj, a, ha, rfl⟩ := he'
          have hjP : j ∉ hullIndices P := by rw [hHeq]; exact hj
          exact ⟨a, Or.inr (Set.mem_iUnion.2 ⟨j, Set.mem_iUnion.2 ⟨hjP, ha⟩⟩), G j, hGunit j hjP, rfl⟩
      have hsrc' : ∀ a ∈ residualExponents P, ∃ v, _root_.Desingularization.LogRegularModels.IsUnitIn R' v ∧
          exponentOf Cd' (monomial P.coordinates a * v) ∈ residualExponents P'' := by
        intro a ha
        rcases ha with ha | ha
        · exact ⟨1, ⟨R'.one_mem, one_ne_zero, by simp⟩, Or.inl ⟨a, ha, by rw [mul_one]⟩⟩
        · simp only [Set.mem_iUnion] at ha
          obtain ⟨j, hj, ha⟩ := ha
          have hj'' : j ∉ hullIndices P'' := by rw [← hHeq]; exact hj
          exact ⟨G j, hGunit j hj, Or.inr (Set.mem_iUnion.2 ⟨j, Set.mem_iUnion.2 ⟨hj'', a, ha, rfl⟩⟩)⟩
      have hU : ∀ a v, _root_.Desingularization.LogRegularModels.IsUnitIn R' v → _root_.Desingularization.WeakFactorization.MonomialTowers.IsUnitTimesMonomial Cd' (monomial P.coordinates a * v) :=
        fun a v hv => _root_.Desingularization.WeakFactorization.MonomialTowers.IsUnitTimesMonomial.mul Cd' (he a) (_root_.Desingularization.WeakFactorization.MonomialTowers.IsUnitTimesMonomial.of_isUnitIn Cd' hv)
      obtain ⟨vb, hvb, hbmem⟩ := hsrc' b hb
      have hmin'' : ∀ e ∈ residualExponents P'', exponentOf Cd' (monomial P.coordinates b * vb) ≤ e := by
        intro e he'
        obtain ⟨a, ha, v, hv, rfl⟩ := hsrc e he'
        obtain ⟨w, hw, hwe⟩ := monomial_exponentOf Cd' (hU a v hv)
        obtain ⟨wb, hwb, hwbe⟩ := monomial_exponentOf Cd' (hU b vb hvb)
        have hdiv := monomial_mul_mem_spanIn_of_le hRR P.coordinates P.snc (hbmin a ha) hvb hv.1
        obtain ⟨r, hr, hre⟩ := Desingularization.SemistableReduction.SingularLocusIdeals.SncLogCoordProperties.mem_spanIn_singleton_iff.1 hdiv
        have hmem : monomial Cd' (exponentOf Cd' (monomial P.coordinates a * v)) ∈
            _root_.Desingularization.LogRegularModels.spanIn R' (monomial Cd' '' {exponentOf Cd' (monomial P.coordinates b * vb)} ∪ Set.range Cd'.y) := by
          refine aux_spanIn_mono Set.subset_union_left ?_
          rw [Set.image_singleton]
          refine Desingularization.SemistableReduction.SingularLocusIdeals.SncLogCoordProperties.mem_spanIn_singleton_iff.2 ⟨w * r * wb⁻¹, R'.mul_mem (R'.mul_mem hw.1 hr) hwb.2.2, ?_⟩
          rw [hwe, hre, hwbe]
          have h1 := hwb.2.1
          field_simp
        obtain ⟨_, h, hle'⟩ := Desingularization.WeakFactorization.Principalization.IntrinsicExponents.exists_exponent_le_of_mem_model
          hS' hR' Cd' hsnc _ _ hmem
        rw [Set.mem_singleton_iff] at h
        exact h ▸ hle'
      have hspan'' := spanIn_monomials_eq_least Cd' hsnc hbmem hmin''
      have hspan' := (hNI K (_root_.Desingularization.LogRegularModels.normalizedBlowup X C) (_root_.Desingularization.LogRegularModels.pullback X (Desingularization.SemistableReduction.BallPresentations.mulIdeal π C)) (_root_.Desingularization.LogRegularModels.pullback X II) R' P'' P' hS' hR' hA hne).2
      obtain ⟨_, ⟨c, hc, rfl⟩, -, hcspan⟩ :=
        Desingularization.SemistableReduction.BirationalAlgebra.Localizations.exists_generator_mem_of_spanIn_eq_singleton k
          hloc (aux_monomial_ne_zero Cd' _) (hspan'.symm.trans hspan'')
      refine ⟨c, hc, fun c' hc' => ?_⟩
      have hmem : monomial P'.coordinates c' ∈ _root_.Desingularization.LogRegularModels.spanIn R' (monomial P'.coordinates '' {c} ∪ Set.range P'.coordinates.y) := by
        refine aux_spanIn_mono Set.subset_union_left ?_
        rw [Set.image_singleton, ← hcspan]
        exact aux_subset_spanIn _ ⟨c', hc', rfl⟩
      obtain ⟨_, h, hle'⟩ := Desingularization.WeakFactorization.Principalization.IntrinsicExponents.exists_exponent_le_of_mem_model
        hS' hR' P'.coordinates P'.snc _ _ hmem
      rw [Set.mem_singleton_iff] at h
      exact h ▸ hle'
  · 
    push Not at hgen
    obtain ⟨j, hj⟩ := hgen
    have hnone : fy (P.unit j) = none := by
      rcases hfy : fy (P.unit j) with _ | (i' | t')
      · rfl
      · exact absurd hfy (hfyl _ i')
      · exact absurd hfy (hj t')
    have hyj := hyy (P.unit j)
    rw [hnone, mul_one] at hyj
    by_cases hjH : j ∈ hullIndices P
    · rw [if_pos ((hmemT j).2 hjH)] at hyj
      have hmemII : monomial P.coordinates μ * P.coordinates.y (P.unit j) ∈ II R := by
        rw [P.presentation_eq]
        exact aux_subset_spanIn _ (Or.inr (Set.mem_iUnion.2 ⟨j, μ, (hH j).1 hjH, rfl⟩))
      have hgx_II : g * monomial P.coordinates μ ∈ _root_.Desingularization.LogRegularModels.pullback X II R' := by
        have e : g * monomial P.coordinates μ =
            (uy (P.unit j))⁻¹ * (monomial P.coordinates μ * P.coordinates.y (P.unit j)) := by
          rw [hyj]
          have h2 := (huy (P.unit j)).2.1
          field_simp
        rw [e, hpull II]
        exact aux_mul_mem_spanIn (huy _).2.2 (aux_subset_spanIn _ hmemII)
      have hIIeqhull : _root_.Desingularization.LogRegularModels.pullback X II R' = monomialHull (_root_.Desingularization.LogRegularModels.pullback X (Desingularization.SemistableReduction.BallPresentations.mulIdeal π C)) (_root_.Desingularization.LogRegularModels.pullback X II) R' := by
        refine Set.Subset.antisymm hII_hull fun x hx => ?_
        obtain ⟨r, hr, rfl⟩ := Desingularization.SemistableReduction.SingularLocusIdeals.SncLogCoordProperties.mem_spanIn_singleton_iff.1 (hhull_le hx)
        rw [hpull II] at hgx_II ⊢
        exact aux_mul_mem_spanIn hr hgx_II
      exact ⟨⟨_, hAeq_of (hII_hull hgx_II)⟩, fun h => absurd hIIeqhull h, fun h => absurd hIIeqhull h.1⟩
    · exfalso
      rw [if_neg (mt (hmemT j).1 hjH), one_mul] at hyj
      have hnu := hnuRR (Desingularization.SemistableReduction.SingularLocusIdeals.SncLogCoordProperties.y_mem_nonunits P.coordinates (P.unit j))
      exact hnu.2 (hyj ▸ huy _)

end Desingularization.WeakFactorization.Principalization.OrderReduction.CenterBlowup.Transform
