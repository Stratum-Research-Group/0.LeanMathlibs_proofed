import Desingularization.WeakFactorization.MonomialTowers.MonomialIdealPairs.PointsAndSubspaces
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSpanAndRadical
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
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.MonomialTowers.MonomialIdealPairs
open Desingularization.SemistableReduction.BallPresentations

universe u

section
open IsLocalRing Desingularization.SemistableReduction.SingularLocusIdeals.SncLogCoordProperties
variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] {n : ℕ} {z : Fin n → R}

theorem isRegularLocalRing_quotient_span_subset (hspan : Ideal.span (Set.range z) = maximalIdeal R) (hdim : ringKrullDim R = n)
    (S : Finset (Fin n)) : IsRegularLocalRing (R ⧸ Ideal.span (z '' (S : Set (Fin n)))) := by
  classical
  set I : Ideal R := Ideal.span (z '' (S : Set (Fin n))) with hI
  have hzm : ∀ i, z i ∈ maximalIdeal R := fun i => hspan ▸ Ideal.subset_span ⟨i, rfl⟩
  have hIm : I ≤ maximalIdeal R := Ideal.span_le.2 (by rintro _ ⟨i, -, rfl⟩; exact hzm i)
  have hIne : I ≠ ⊤ := fun h => (maximalIdeal.isMaximal R).ne_top (top_le_iff.1 (h ▸ hIm))
  haveI : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.2 hIne
  haveI : IsLocalRing (R ⧸ I) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  have hmax : maximalIdeal (R ⧸ I) =
      Ideal.span ((Ideal.Quotient.mk I ∘ z) '' ((Finset.univ \ S : Finset (Fin n)) : Set (Fin n))) := by
    rw [← map_maximalIdeal_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective, ← hspan,
      Ideal.map_span]
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      by_cases hi : i ∈ S
      · have : z i ∈ I := Ideal.subset_span ⟨i, hi, rfl⟩
        rw [SetLike.mem_coe, Ideal.Quotient.eq_zero_iff_mem.2 this]
        exact Ideal.zero_mem _
      · exact Ideal.subset_span ⟨i, by simpa using hi, rfl⟩
    · rw [Ideal.span_le]
      rintro _ ⟨i, -, rfl⟩
      exact Ideal.subset_span ⟨z i, ⟨i, rfl⟩, rfl⟩
  have h2 : ((maximalIdeal (R ⧸ I)).spanFinrank : ℕ∞) ≤ ((Finset.univ \ S).card : ℕ∞) := by
    rw [hmax]
    refine (Submodule.spanFinrank_span_le_encard _).trans ?_
    refine (Set.encard_image_le _ _).trans ?_
    exact (Set.encard_coe_eq_coe_finsetCard _).le
  have h3 : ringKrullDim R ≤ ringKrullDim (R ⧸ I) + (S.image z).card := by
    have := ringKrullDim_le_ringKrullDim_quotient_add_card (S.image z) (by
      rw [IsLocalRing.ringJacobson_eq_maximalIdeal]
      intro x hx
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx
      obtain ⟨i, -, rfl⟩ := hx
      exact hzm i)
    rw [Finset.coe_image] at this
    exact this
  have hcard : ((S.image z).card : ℕ∞) ≤ S.card := by exact_mod_cast Finset.card_image_le
  have hSn : S.card ≤ n := by simpa using Finset.card_le_univ S
  have hc : (Finset.univ \ S).card = n - S.card := by
    rw [Finset.card_univ_sdiff, Fintype.card_fin]
  rw [hdim] at h3
  rw [hc] at h2
  generalize hdA : ringKrullDim (R ⧸ I) = D at h3 ⊢
  induction D using WithBot.recBotCoe with
  | bot =>
    exfalso
    rw [WithBot.bot_add] at h3
    exact absurd h3 (by simp)
  | coe e =>
    have h3' : (n : ℕ∞) ≤ e + (S.image z).card := by exact_mod_cast h3
    have h4 : ((n - S.card : ℕ) : ℕ∞) ≤ e := by
      rw [ENat.natCast_sub]
      calc (n : ℕ∞) - S.card ≤ (n : ℕ∞) - (S.image z).card := tsub_le_tsub_left hcard _
        _ ≤ e := tsub_le_iff_right.2 h3'
    exact_mod_cast h2.trans h4

end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def intersectionCentre (ξ η : Subalgebra k K) : _root_.Desingularization.LogRegularModels.IdealSheaf k K := Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.addIdeal (Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal ξ) (Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal η)

private lemma spanIn_union_spanIn (R : Subalgebra k K) (S T : Set K) :
    _root_.Desingularization.LogRegularModels.spanIn R
      (_root_.Desingularization.LogRegularModels.spanIn R S ∪ _root_.Desingularization.LogRegularModels.spanIn R T) =
      _root_.Desingularization.LogRegularModels.spanIn R (S ∪ T) := by
  unfold _root_.Desingularization.LogRegularModels.spanIn
  rw [Submodule.span_union, Submodule.span_eq, Submodule.span_eq, ← Submodule.span_union]

private lemma spanIn_one_eq (R : Subalgebra k K) :
    _root_.Desingularization.LogRegularModels.spanIn R {1} = (R : Set K) := by
  ext x
  unfold _root_.Desingularization.LogRegularModels.spanIn
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    exact (show (a : K) * 1 ∈ R by rw [mul_one]; exact a.2)
  · intro hx
    exact ⟨⟨x, hx⟩, mul_one x⟩

theorem spanIn_subset {R : Subalgebra k K} {S : Set K} (h : S ⊆ R) : _root_.Desingularization.LogRegularModels.spanIn R S ⊆ R := by
  exact Desingularization.SemistableReduction.BirationalAlgebra.ChartGradings.spanIn_subset_of_subset h

theorem intersectionCentre_subset (ξ η R : Subalgebra k K) : intersectionCentre ξ η R ⊆ R := by
  apply spanIn_subset
  rintro x (hx | hx)
  · exact hx.1
  · exact hx.1

theorem one_mem_intersectionCentre_of_not_le {ξ η R : Subalgebra k K} (h : ¬ (R ≤ ξ ∧ R ≤ η)) : (1 : K) ∈ intersectionCentre ξ η R := by
  show (1 : K) ∈ (Submodule.span R (Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal ξ R ∪
    Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal η R) : Set K)
  apply Submodule.subset_span
  rcases not_and_or.1 h with h | h
  · exact Or.inl ⟨R.one_mem, fun h' => absurd h' h⟩
  · exact Or.inr ⟨R.one_mem, fun h' => absurd h' h⟩

theorem ne_top_of_isBoundaryComponent {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {ξ : Subalgebra k K} (hc : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsBoundaryComponent π ξ) : ξ ≠ ⊤ := by
  obtain ⟨-, g, hg, hgu, -⟩ := hc
  rintro rfl
  exact hgu ⟨hg.1, hg.2.1, Algebra.mem_top⟩

variable [Desingularization.PerfectBaseField k] (F : BirationalAlgebraFacts k)
include F

theorem intersectionCentre_eq_span_pair {X : _root_.Desingularization.LogRegularModels.Model k K} {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hX : SncSpace X π) {ξ η : Subalgebra k K} (hξ : ξ ∈ boundaryComponents X π)
    (hη : η ∈ boundaryComponents X π) (hne : ξ ≠ η) {R : Subalgebra k K} (hR : R ∈ X) (hRξ : R ≤ ξ) (hRη : R ≤ η)
    (Cd : _root_.Desingularization.LogRegularModels.LogCoordinates R (π R)) (hCd : SncCoordinates Cd) :
    ∃ i j, i ≠ j ∧ intersectionCentre ξ η R = _root_.Desingularization.LogRegularModels.spanIn R {((Cd.e i : Kˣ) : K), ((Cd.e j : Kˣ) : K)} := by
  have hvar : _root_.Desingularization.LogRegularModels.IsNormalVariety X := hX.1
  obtain ⟨i, hi, -, -⟩ := exists_log_coordinate_of_component F hX hR Cd hCd hξ hRξ
  obtain ⟨j, hj, -, -⟩ := exists_log_coordinate_of_component F hX hR Cd hCd hη hRη
  refine ⟨i, j, ?_, ?_⟩
  · rintro rfl
    apply hne
    exact eq_of_closureIdeal_eq F ((F.normal_variety.gen hvar hR).2 ⟨hξ.1, hRξ⟩)
      ((F.normal_variety.gen hvar hR).2 ⟨hη.1, hRη⟩) (hi.trans hj.symm)
  · show _root_.Desingularization.LogRegularModels.spanIn R
      (Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal ξ R ∪
        Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal η R) = _
    rw [hi, hj]
    unfold _root_.Desingularization.LogRegularModels.spanIn
    rw [Submodule.span_union, Submodule.span_eq, Submodule.span_eq, ← Submodule.span_union,
      Set.singleton_union]

private lemma exists_gen_closureIdeal {X : _root_.Desingularization.LogRegularModels.Model k K}
    (hvar : _root_.Desingularization.LogRegularModels.IsNormalVariety X) {ξ : Subalgebra k K} (hξX : ξ ∈ X) (hξtop : ξ ≠ ⊤)
    {A : Subalgebra k K} (hA : _root_.Desingularization.LogRegularModels.IsAffineChart A)
    (hAX : _root_.Desingularization.LogRegularModels.spec A ⊆ X) :
    ∃ S : Set K, S.Finite ∧ S ⊆ A ∧ (∃ f ∈ S, f ≠ 0) ∧ ∀ R ∈ _root_.Desingularization.LogRegularModels.spec A,
      Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal ξ R = _root_.Desingularization.LogRegularModels.spanIn R S := by
  classical
  have hB := F.subalgebra_spectrum
  by_cases hAξ : A ≤ ξ
  swap
  · refine ⟨{1}, Set.finite_singleton 1, by simpa using A.one_mem, ⟨1, rfl, one_ne_zero⟩, fun R hR => ?_⟩
    have hAR : A ≤ R := Desingularization.SemistableReduction.BirationalAlgebra.ChartGradings.le_of_mem_spec hR
    rw [spanIn_one_eq]
    ext x
    exact ⟨fun hx => hx.1, fun hx => ⟨hx, fun h => absurd (hAR.trans h) hAξ⟩⟩
  have hξA : ξ ∈ _root_.Desingularization.LogRegularModels.spec A := F.normal_variety.chart_mem hvar hAX hξX hAξ
  have hξloc := ((hB.spec_iff).1 hξA).1
  set P : Set K := (A : Set K) ∩ _root_.Desingularization.LogRegularModels.nonUnits ξ with hP
  have hnoeth : IsNoetherianRing A := (hB.chart hA).1
  obtain ⟨S, hSP, hSfin, hSspan⟩ := hB.fin_span hnoeth (Set.inter_subset_left : P ⊆ A)
  have hSA : S ⊆ A := hSP.trans Set.inter_subset_left
  
  have hPne : ∃ a ∈ P, a ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hξtop
    rw [eq_top_iff]
    intro x _
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hA.2.1 x
    have hbu : _root_.Desingularization.LogRegularModels.IsUnitIn ξ b := by
      by_contra hnu
      exact hb0 (hcon b ⟨hb, hAξ hb, hnu⟩)
    rw [div_eq_mul_inv]
    exact ξ.mul_mem (hAξ ha) hbu.2.2
  have hSne : ∃ f ∈ S, f ≠ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨a, haP, ha0⟩ := hPne
    have : a ∈ _root_.Desingularization.LogRegularModels.spanIn A S := by
      rw [hSspan]
      exact Desingularization.SemistableReduction.BirationalAlgebra.ChartGradings.subset_spanIn A P haP
    have hS0 : _root_.Desingularization.LogRegularModels.spanIn A S ⊆ {0} := by
      unfold _root_.Desingularization.LogRegularModels.spanIn
      intro y hy
      have : Submodule.span A S ≤ ⊥ := by
        rw [Submodule.span_le]
        intro s hs
        simp [hcon s hs]
      exact (Submodule.mem_bot A).1 (this hy)
    exact ha0 (hS0 this)
  refine ⟨S, hSfin, hSA, hSne, fun R hR => ?_⟩
  have hAR : A ≤ R := Desingularization.SemistableReduction.BirationalAlgebra.ChartGradings.le_of_mem_spec hR
  have hRloc := (hB.spec_iff).1 hR
  have hSR : _root_.Desingularization.LogRegularModels.spanIn R S = _root_.Desingularization.LogRegularModels.spanIn R P := by
    rw [← Desingularization.SemistableReduction.BirationalAlgebra.ChartGradings.spanIn_spanIn_of_le hAR S, hSspan,
      Desingularization.SemistableReduction.BirationalAlgebra.ChartGradings.spanIn_spanIn_of_le hAR P]
  rw [hSR]
  have hPR : P ⊆ R := fun x hx => hAR hx.1
  by_cases hRξ : R ≤ ξ
  · ext x
    constructor
    · rintro ⟨hxR, hxn⟩
      have hxn := hxn hRξ
      obtain ⟨a, ha, b, hb, hbu, rfl⟩ := hRloc.2.2 x hxR
      have hb0 : b ≠ 0 := hbu.2.1
      have haP : a ∈ P := by
        refine ⟨ha, hAξ ha, fun hau => hxn.2 ?_⟩
        refine ⟨hxn.1, ?_, ?_⟩
        · exact div_ne_zero hau.2.1 hb0
        · rw [inv_div, div_eq_mul_inv]
          exact ξ.mul_mem (hAξ hb) hau.2.2
      unfold _root_.Desingularization.LogRegularModels.spanIn
      rw [div_eq_mul_inv, mul_comm]
      have : b⁻¹ * a = ((⟨b⁻¹, hbu.2.2⟩ : R) • a) := rfl
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span haP)
    · intro hx
      refine ⟨Desingularization.SemistableReduction.BirationalAlgebra.ChartGradings.spanIn_subset_of_subset hPR hx, fun _ => ?_⟩
      rw [← hB.nonU_add hξloc]
      refine Desingularization.SemistableReduction.BirationalAlgebra.ChartGradings.spanIn_subset_spanIn_of_le hRξ ?_ hx
      intro y hy
      exact Desingularization.SemistableReduction.BirationalAlgebra.ChartGradings.subset_spanIn ξ _ hy.2
  · 
    have hex : ∃ a ∈ P, _root_.Desingularization.LogRegularModels.IsUnitIn R a := by
      by_contra hcon
      push Not at hcon
      apply hRξ
      intro x hxR
      obtain ⟨a, ha, b, hb, hbu, rfl⟩ := hRloc.2.2 x hxR
      have hbξ : _root_.Desingularization.LogRegularModels.IsUnitIn ξ b := by
        by_contra hnu
        exact hcon b ⟨hb, hAξ hb, hnu⟩ hbu
      rw [div_eq_mul_inv]
      exact ξ.mul_mem (hAξ ha) hbξ.2.2
    obtain ⟨a, haP, hau⟩ := hex
    have h1 : (1 : K) ∈ _root_.Desingularization.LogRegularModels.spanIn R P := by
      unfold _root_.Desingularization.LogRegularModels.spanIn
      have : (1 : K) = ((⟨a⁻¹, hau.2.2⟩ : R) • a) := by
        exact (inv_mul_cancel₀ hau.2.1).symm
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span haP)
    ext x
    constructor
    · rintro ⟨hxR, -⟩
      unfold _root_.Desingularization.LogRegularModels.spanIn at h1 ⊢
      have : x = ((⟨x, hxR⟩ : R) • (1 : K)) := (mul_one x).symm
      rw [this]
      exact Submodule.smul_mem _ _ h1
    · intro hx
      exact ⟨Desingularization.SemistableReduction.BirationalAlgebra.ChartGradings.spanIn_subset_of_subset hPR hx,
        fun h => absurd h hRξ⟩

theorem isCoherentIdeal_intersectionCentre {X : _root_.Desingularization.LogRegularModels.Model k K} {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hX : SncSpace X π) {ξ η : Subalgebra k K} (hξ : ξ ∈ boundaryComponents X π)
    (hη : η ∈ boundaryComponents X π) : _root_.Desingularization.LogRegularModels.IsCoherentIdeal X (intersectionCentre ξ η) := by
  intro A hA hAX
  have hvar : _root_.Desingularization.LogRegularModels.IsNormalVariety X := hX.1
  obtain ⟨S, hSf, hSA, hSne, hS⟩ := exists_gen_closureIdeal F hvar hξ.1 (ne_top_of_isBoundaryComponent hξ.2) hA hAX
  obtain ⟨T, hTf, hTA, -, hT⟩ := exists_gen_closureIdeal F hvar hη.1 (ne_top_of_isBoundaryComponent hη.2) hA hAX
  refine ⟨S ∪ T, hSf.union hTf, Set.union_subset hSA hTA, ?_, fun R hR => ?_⟩
  · obtain ⟨f, hf, hf0⟩ := hSne
    exact ⟨f, Or.inl hf, hf0⟩
  · show _root_.Desingularization.LogRegularModels.spanIn R
      (Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal ξ R ∪
        Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal η R) = _
    rw [hS R hR, hT R hR, spanIn_union_spanIn]

private lemma ringKrullDim_eq_of_snc {X : _root_.Desingularization.LogRegularModels.Model k K}
    (hvar : _root_.Desingularization.LogRegularModels.IsNormalVariety X) {R : Subalgebra k K} (hR : R ∈ X) {πR : Set K}
    (C0 : _root_.Desingularization.LogRegularModels.LogCoordinates R πR) (hC0 : SncCoordinates C0) [IsLocalRing R] :
    ringKrullDim R = ((C0.r + C0.c : ℕ) : WithBot ℕ∞) := by
  classical
  have hB := F.subalgebra_spectrum
  have hpt := isPoint_of_mem F.normal_variety hvar hR
  have hEFT := isEssentiallyFiniteType_of_mem F.normal_variety hvar hR
  obtain ⟨-, -, -, hmax, -⟩ := F.snc_log_coordinates.mem C0 hEFT hC0
  obtain ⟨ζ, hζ, hcl, -, -, htr⟩ := F.snc_log_coordinates.face C0 hEFT hC0 Finset.univ Finset.univ
  have hRζ : R ≤ ζ := Desingularization.SemistableReduction.BirationalAlgebra.ChartGradings.le_of_mem_spec hζ
  have hcl' : Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal ζ R =
      _root_.Desingularization.LogRegularModels.nonUnits R := by
    rw [hcl, hmax]
    simp only [Finset.coe_univ, Set.image_univ]
  have hζR : ζ ≤ R := by
    intro x hx
    obtain ⟨a, ha, b, hb, hbu, rfl⟩ := ((hB.spec_iff).1 hζ).2.2 x hx
    have hbR : _root_.Desingularization.LogRegularModels.IsUnitIn R b := by
      by_contra hnu
      have hbc : b ∈ Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal ζ R := by
        rw [hcl']
        exact ⟨hb, hnu⟩
      exact (hbc.2 hRζ).2 hbu
    rw [div_eq_mul_inv]
    exact R.mul_mem ha hbR.2.2
  have hζeq : ζ = R := le_antisymm hζR hRζ
  rw [hζeq] at htr
  let ρ : R →ₐ[k] IsLocalRing.ResidueField R :=
    { IsLocalRing.residue R with commutes' := fun r => rfl }
  have hρ : Desingularization.SemistableReduction.SingularLocusIdeals.IsResidueMap R ρ := by
    refine ⟨IsLocalRing.residue_surjective, fun f => ?_⟩
    show IsLocalRing.residue R f = 0 ↔ _
    rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, hB.isU_iff]
  have h1 := htr _ ρ hρ
  have hdimK := C0.dim
  obtain ⟨h, d, hh, hd, hsum⟩ := F.dimension_formula K R (C0.r + C0.c + C0.d) hpt hdimK
  rw [hh]
  rw [hdimK, hd, Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin] at h1
  have h2 : C0.r + C0.c + C0.d = (C0.r + C0.c) + d := by exact_mod_cast h1
  have h3 : h = C0.r + C0.c := by omega
  rw [h3]

private lemma regular_of_span_pair {X : _root_.Desingularization.LogRegularModels.Model k K}
    {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hX : SncSpace X π) {R : Subalgebra k K} (hR : R ∈ X)
    (C0 : _root_.Desingularization.LogRegularModels.LogCoordinates R (π R)) (hC0 : SncCoordinates C0) (i j : Fin C0.r)
    (C : _root_.Desingularization.LogRegularModels.IdealSheaf k K)
    (hC : C R = _root_.Desingularization.LogRegularModels.spanIn R {((C0.e i : Kˣ) : K), ((C0.e j : Kˣ) : K)}) :
    (idealAt R C).IsPrime ∧ IsRegularLocalRing (R ⧸ idealAt R C) := by
  classical
  have hB := F.subalgebra_spectrum
  have hvar : _root_.Desingularization.LogRegularModels.IsNormalVariety X := hX.1
  have hpt := isPoint_of_mem F.normal_variety hvar hR
  have hEFT := isEssentiallyFiniteType_of_mem F.normal_variety hvar hR
  obtain ⟨hloc, -, -, hnoeth, -⟩ := hB.pt hpt
  haveI : IsLocalRing R := hB.loc_iff.1 hloc
  haveI : IsNoetherianRing R := hnoeth
  obtain ⟨he, hy, -, hmax, -⟩ := F.snc_log_coordinates.mem C0 hEFT hC0
  have heR : ∀ i, ((C0.e i : Kˣ) : K) ∈ R := fun i => (he i).1
  have hyR : ∀ l, C0.y l ∈ R := fun l => (hy l).1
  have hTR : ({((C0.e i : Kˣ) : K), ((C0.e j : Kˣ) : K)} : Set K) ⊆ R := by
    intro x hx
    rcases hx with rfl | hx
    · exact heR i
    · rw [Set.mem_singleton_iff] at hx
      rw [hx]
      exact heR j
  have hmemI : ∀ x : R, x ∈ idealAt R C ↔ (x : K) ∈ C R := by
    intro x
    unfold idealAt
    rw [hC]
    constructor
    · intro hx
      have hle : Ideal.span {y : R | (y : K) ∈ _root_.Desingularization.LogRegularModels.spanIn R
          {((C0.e i : Kˣ) : K), ((C0.e j : Kˣ) : K)}} ≤ Desingularization.SemistableReduction.BirationalAlgebra.ChartGradings.idealSpan R {((C0.e i : Kˣ) : K), ((C0.e j : Kˣ) : K)} := by
        rw [Ideal.span_le]
        intro y hy
        exact (Desingularization.SemistableReduction.BirationalAlgebra.ChartGradings.mem_spanIn_iff_mem_idealSpan hTR).1 hy
      exact (Desingularization.SemistableReduction.BirationalAlgebra.ChartGradings.mem_spanIn_iff_mem_idealSpan hTR).2 (hle hx)
    · intro hx
      exact Ideal.subset_span hx
  
  obtain ⟨ζ, hζ, hcl, -, -, -⟩ := F.snc_log_coordinates.face C0 hEFT hC0 {i, j} ∅
  have hRζ : R ≤ ζ := Desingularization.SemistableReduction.BirationalAlgebra.ChartGradings.le_of_mem_spec hζ
  have hCζ : C R = Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal ζ R := by
    rw [hC, hcl]
    congr 1
    simp [Set.image_insert_eq]
  have hmemζ : ∀ x : R, x ∈ idealAt R C ↔ (x : K) ∈ _root_.Desingularization.LogRegularModels.nonUnits ζ := by
    intro x
    rw [hmemI, hCζ]
    exact ⟨fun h => h.2 hRζ, fun h => ⟨x.2, fun _ => h⟩⟩
  have hprime : (idealAt R C).IsPrime := by
    refine ⟨?_, ?_⟩
    · rw [Ne, Ideal.eq_top_iff_one, hmemζ]
      rintro ⟨-, hnu⟩
      rw [Subalgebra.coe_one] at hnu
      exact hnu ⟨ζ.one_mem, one_ne_zero, by rw [inv_one]; exact ζ.one_mem⟩
    · intro x y hxy
      rw [hmemζ] at hxy
      rw [hmemζ, hmemζ]
      by_contra hcon
      rw [not_or] at hcon
      obtain ⟨hx, hy⟩ := hcon
      have hxu : _root_.Desingularization.LogRegularModels.IsUnitIn ζ x := by
        by_contra h
        exact hx ⟨hRζ x.2, h⟩
      have hyu : _root_.Desingularization.LogRegularModels.IsUnitIn ζ y := by
        by_contra h
        exact hy ⟨hRζ y.2, h⟩
      apply hxy.2
      rw [Subalgebra.coe_mul]
      refine ⟨ζ.mul_mem hxu.1 hyu.1, mul_ne_zero hxu.2.1 hyu.2.1, ?_⟩
      rw [mul_inv]
      exact ζ.mul_mem hxu.2.2 hyu.2.2
  
  let z : Fin (C0.r + C0.c) → R := Fin.append (fun i => ⟨((C0.e i : Kˣ) : K), heR i⟩) (fun l => ⟨C0.y l, hyR l⟩)
  have hTall : (Set.range (fun i => ((C0.e i : Kˣ) : K)) ∪ Set.range C0.y) ⊆ R := by
    rintro x (⟨i, rfl⟩ | ⟨l, rfl⟩)
    · exact heR i
    · exact hyR l
  have hspan : Ideal.span (Set.range z) = IsLocalRing.maximalIdeal R := by
    have hset : Desingularization.SemistableReduction.BirationalAlgebra.ChartGradings.idealSpan R (Set.range (fun i => ((C0.e i : Kˣ) : K)) ∪ Set.range C0.y) = Ideal.span (Set.range z) := by
      unfold Desingularization.SemistableReduction.BirationalAlgebra.ChartGradings.idealSpan
      apply le_antisymm
      · rw [Ideal.span_le]
        rintro x (⟨i, hi⟩ | ⟨l, hl⟩)
        · exact Ideal.subset_span ⟨Fin.castAdd C0.c i, Subtype.ext (by simp [z, hi])⟩
        · exact Ideal.subset_span ⟨Fin.natAdd C0.r l, Subtype.ext (by simp [z, hl])⟩
      · rw [Ideal.span_le]
        rintro _ ⟨m, rfl⟩
        apply Ideal.subset_span
        induction m using Fin.addCases with
        | left i => exact Or.inl ⟨i, by simp [z]⟩
        | right l => exact Or.inr ⟨l, by simp [z]⟩
    ext x
    rw [← hset, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ← hB.isU_iff,
      ← Desingularization.SemistableReduction.BirationalAlgebra.ChartGradings.mem_spanIn_iff_mem_idealSpan hTall, ← hmax]
    exact ⟨fun h => h.2, fun h => ⟨x.2, h⟩⟩
  have hdim := ringKrullDim_eq_of_snc F hvar hR C0 hC0
  have hI : idealAt R C = Ideal.span (z '' ((({Fin.castAdd C0.c i, Fin.castAdd C0.c j} : Finset (Fin (C0.r + C0.c))) : Set (Fin (C0.r + C0.c))))) := by
    ext x
    rw [hmemI, hC, Desingularization.SemistableReduction.BirationalAlgebra.ChartGradings.mem_spanIn_iff_mem_idealSpan hTR]
    unfold Desingularization.SemistableReduction.BirationalAlgebra.ChartGradings.idealSpan
    congr! 2
    ext y
    simp only [Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff, Finset.coe_insert, Finset.coe_singleton,
      Set.image_insert_eq, Set.image_singleton]
    simp [z, Subtype.ext_iff]
  refine ⟨hprime, ?_⟩
  rw [hI]
  exact isRegularLocalRing_quotient_span_subset hspan hdim _

theorem permissible_intersectionCentre {X : _root_.Desingularization.LogRegularModels.Model k K} {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hX : SncSpace X π) {ξ η : Subalgebra k K} (hξ : ξ ∈ boundaryComponents X π)
    (hη : η ∈ boundaryComponents X π) (hne : ξ ≠ η) : IsPermissibleCenter X π (intersectionCentre ξ η) := by
  have hvar : _root_.Desingularization.LogRegularModels.IsNormalVariety X := hX.1
  refine ⟨⟨isCoherentIdeal_intersectionCentre F hX hξ hη, fun R hR => ⟨intersectionCentre_subset ξ η R, ?_⟩⟩, ?_⟩
  · by_cases h1 : (1 : K) ∈ intersectionCentre ξ η R
    · exact Or.inl h1
    · right
      have hle : R ≤ ξ ∧ R ≤ η := by
        by_contra h
        exact h1 (one_mem_intersectionCentre_of_not_le h)
      obtain ⟨C0, hC0⟩ := hX.4 R hR
      obtain ⟨i, j, -, hC⟩ := intersectionCentre_eq_span_pair F hX hξ hη hne hR hle.1 hle.2 C0 hC0
      exact regular_of_span_pair F hX hR C0 hC0 i j _ hC
  · intro R hR h1
    have hle : R ≤ ξ ∧ R ≤ η := by
      by_contra h
      exact h1 (one_mem_intersectionCentre_of_not_le h)
    obtain ⟨C0, hC0⟩ := hX.4 R hR
    obtain ⟨i, j, -, hC⟩ := intersectionCentre_eq_span_pair F hX hξ hη hne hR hle.1 hle.2 C0 hC0
    refine ⟨C0, hC0, {i, j}, ∅, ?_⟩
    rw [hC]
    congr 1
    simp [Set.image_insert_eq]

theorem intersectionCentre_off {X : _root_.Desingularization.LogRegularModels.Model k K} {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hX : SncSpace X π) {ξ η : Subalgebra k K} (hξ : ξ ∈ boundaryComponents X π) :
    Desingularization.LogResolution.RegularSystemMonomials.OneMemOfOneMem X π (intersectionCentre ξ η) := by
  intro R hR h1
  by_contra hC
  have hle : R ≤ ξ ∧ R ≤ η := by
    by_contra h
    exact hC (one_mem_intersectionCentre_of_not_le h)
  have hvar : _root_.Desingularization.LogRegularModels.IsNormalVariety X := hX.1
  have hcoh : _root_.Desingularization.LogRegularModels.IsCoherentIdeal X π := hX.2
  obtain ⟨A, hA, hRA, hAX⟩ := F.normal_variety.pt hvar hR
  have hAR : A ≤ R := Desingularization.SemistableReduction.BirationalAlgebra.ChartGradings.le_of_mem_spec hRA
  have hξA : ξ ∈ _root_.Desingularization.LogRegularModels.spec A :=
    F.normal_variety.chart_mem hvar hAX hξ.1 (hAR.trans hle.1)
  obtain ⟨S, -, -, -, hS⟩ := hcoh A hA hAX
  have h1ξ : (1 : K) ∈ π ξ := by
    rw [hS ξ hξA]
    rw [hS R hRA] at h1
    exact Desingularization.SemistableReduction.BirationalAlgebra.ChartGradings.spanIn_subset_spanIn_of_le hle.1
      (Desingularization.SemistableReduction.BirationalAlgebra.ChartGradings.subset_spanIn ξ S) h1
  obtain ⟨-, g, hg, hgu, -⟩ := hξ.2
  apply hgu
  obtain ⟨-, m, hm⟩ := hg.2.2 h1ξ
  rw [one_pow] at hm
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hm
  rw [Subalgebra.smul_def] at hc
  refine ⟨hg.1, hg.2.1, ?_⟩
  rw [inv_eq_of_mul_eq_one_left hc]
  exact c.2

theorem boundaryCentre_intersectionCentre {X : _root_.Desingularization.LogRegularModels.Model k K} {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hX : SncSpace X π) {ξ η : Subalgebra k K} (hξ : ξ ∈ boundaryComponents X π)
    (hη : η ∈ boundaryComponents X π) (hne : ξ ≠ η) {R : Subalgebra k K} (hR : R ∈ X) (h1 : (1 : K) ∉ intersectionCentre ξ η R) :
    BoundaryCenter π (intersectionCentre ξ η) R := by
  have hle : R ≤ ξ ∧ R ≤ η := by
    by_contra h
    exact h1 (one_mem_intersectionCentre_of_not_le h)
  intro C0 hC0
  exact intersectionCentre_eq_span_pair F hX hξ hη hne hR hle.1 hle.2 C0 hC0

end

end Desingularization.WeakFactorization.MonomialTowers.MonomialIdealPairs
