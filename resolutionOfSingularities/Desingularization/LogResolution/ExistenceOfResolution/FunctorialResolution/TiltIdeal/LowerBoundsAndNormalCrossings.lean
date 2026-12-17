import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdeal.BoundednessConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.GlobalIdeals
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.Support
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.TiltIdealSheaves
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.CoordinateNorms
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.UntiltNormOfMonomials
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdeal.LowerBoundsAndNormalCrossings
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NNReal

universe u

section

variable {p : ℕ} [hp : Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdeal.chartIdealUntiltNorm_nonneg {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {V : Scheme.{u}}
    (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j : χ.S →+* WittVector p O) (J : V.IdealSheafData) : 0 ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j J :=
  Real.sSup_nonneg (by rintro _ ⟨s, _, rfl⟩; exact NNReal.coe_nonneg _)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdeal.tiltBoundedIdeal {s : ℕ} (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (J : X.V.IdealSheafData) (D : ℕ) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p) :
    Ideal χ.S where
  carrier := {g | _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdeal.IsTiltBounded X J D χ g}
  zero_mem' := by
    intro O _ _ _ Vp _ _ j τb _ _
    rw [map_zero, map_zero, NNReal.coe_zero]
    exact pow_nonneg (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdeal.chartIdealUntiltNorm_nonneg Vp χ j J) D
  add_mem' := by
    intro a b ha hb O _ _ _ Vp h1 h2 j τb hj hc
    have hm := Vp.v.map_add (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb a) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb b)
    rw [map_add]
    calc (Vp.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb a + _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb b) : ℝ) ≤ max (Vp.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb a) : ℝ) (Vp.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb b) : ℝ) := by
          exact_mod_cast hm
      _ ≤ _ := max_le (ha O Vp h1 h2 j τb hj hc) (hb O Vp h1 h2 j τb hj hc)
  smul_mem' := by
    intro r a ha O _ _ _ Vp h1 h2 j τb hj hc
    rw [smul_eq_mul, map_mul, map_mul, NNReal.coe_mul]
    exact (mul_le_of_le_one_left (NNReal.coe_nonneg _) (by exact_mod_cast Vp.le_one _)).trans
      (ha O Vp h1 h2 j τb hj hc)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdeal.exists_monomial_pow_tiltBounded {s : ℕ} (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (J : X.V.IdealSheafData) (D : ℕ) (hJ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsBallStable X J)
    (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p) (L : Fin s → Finset (Fin χ.n)) (γ : Fin χ.n → ℕ) (h : χ.IsStrictWithColours X L γ) :
    ∃ N : ℕ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdeal.IsTiltBounded X J D χ ((∏ i, χ.C.coord i ^ χ.C.α i) ^ N) := by
  have hπ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.globalIdeal (X.π.comap χ.c) =
      Ideal.span {Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) (∏ i, χ.C.coord i ^ χ.C.α i)} := by
    apply SetLike.coe_injective
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.globalIdealOfSpec_eq]
    exact h.2.2.2.2.1
  have hsupp : ((J.comap χ.c).support : Set (Spec (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p})))) ⊆
      ((X.π.comap χ.c).support : Set _) := by
    rw [Scheme.IdealSheafData.support_comap, Scheme.IdealSheafData.support_comap]
    exact fun x hx => hJ.2.1 hx
  obtain ⟨M, hM⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.exists_pow_mem_globalIdeal (J.comap χ.c) (X.π.comap χ.c) _ hsupp hπ
  refine ⟨M * D, ?_⟩
  intro O _ _ _ Vp _ _ j τb hj hc
  have hd := hj.2
  have hN := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp _ hd
  have hmem : (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j ((∏ i, χ.C.coord i ^ χ.C.α i) ^ M)) : ℝ) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j J := by
    apply le_csSup
    · refine ⟨1, ?_⟩
      rintro _ ⟨s', _, rfl⟩
      exact_mod_cast hN.2.2.2.2.2.1 _
    · refine ⟨_, ?_, rfl⟩
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.mem_globalIdealOfSpec_iff, map_pow]
      exact hM
  have heq : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j ((∏ i, χ.C.coord i ^ χ.C.α i) ^ M)) =
      Vp.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb (∏ i, χ.C.coord i ^ χ.C.α i)) ^ M := by
    rw [map_pow, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.untiltNorm_pow Vp hd,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.untiltNorm_monomial_eq Vp hc hd χ.C.α χ.C.α_zero]
  rw [heq] at hmem
  rw [map_pow, map_pow, pow_mul, NNReal.coe_pow, NNReal.coe_pow]
  exact pow_le_pow_left₀ (by positivity) hmem D

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdeal.isNowhereDense_iUnion {Y : Type*} [TopologicalSpace Y] {s : ℕ} (B : Fin s → Set Y)
    (h : ∀ i, IsClosed (B i) ∧ IsNowhereDense (B i)) : IsNowhereDense (⋃ i, B i) := by
  have key : ∀ F : Finset (Fin s), IsClosed (⋃ i ∈ F, B i) ∧ IsNowhereDense (⋃ i ∈ F, B i) := by
    intro F
    induction F using Finset.induction_on with
    | empty => simp
    | insert a F ha ih =>
      rw [Finset.set_biUnion_insert]
      rw [isClosed_isNowhereDense_iff_compl] at ih ⊢
      have ha' := isClosed_isNowhereDense_iff_compl.1 (h a)
      rw [Set.compl_union]
      exact ⟨ha'.1.inter ih.1, ha'.2.inter_of_isOpen_left ih.2 ha'.1⟩
  have := (key Finset.univ).2
  simpa using this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdeal.tilt_ideal_of_lower_bound_and_snc (hlow : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdeal.TiltIdealBoundsUntiltNorm.{u} p) (hsnc : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdeal.TiltColorsAreSnc.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TiltIdealOnEveryStrictChart.{u} p := by
  classical
  intro s X J D hJ hat χ L γ hχ tb
  obtain ⟨H, hH⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.exists_finset_span_eq χ.S hχ.2.2.1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdeal.tiltBoundedIdeal X J D χ)
  obtain ⟨N, hN⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdeal.exists_monomial_pow_tiltBounded X J D hJ χ L γ hχ
  set T' : Finset χ.S := insert ((∏ i, χ.C.coord i ^ χ.C.α i) ^ N) H with hT'
  have hT'bd : ∀ t ∈ T', _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdeal.IsTiltBounded X J D χ t := by
    intro t ht
    rcases Finset.mem_insert.1 ht with rfl | ht
    · exact hN
    · have : t ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdeal.tiltBoundedIdeal X J D χ := hH ▸ Ideal.subset_span ht
      exact this
  have hsupp := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.support_tiltIdealSheaf_subset X χ L γ hχ tb T' N (Finset.mem_insert_self _ _)
  refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.tiltIdealSheaf tb T', ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.isIntegrallyClosed_tiltIdealSheaf tb T', hsupp, ?_⟩, ?_⟩
  · intro O _ _ _ Vp h1 h2 j τb hj hc
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.idealNormAt_tiltIdealSheaf]
    apply le_antisymm
    · obtain ⟨t, ht, he⟩ := Finset.exists_mem_eq_sup T' (Finset.insert_nonempty _ _)
        (fun t => Vp.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb t))
      rw [he]
      exact hT'bd t ht O Vp h1 h2 j τb hj hc
    · obtain ⟨g, hg, hlo⟩ := hlow s X J D hJ hat χ L γ hχ O Vp h1 h2 j τb hj hc
      refine hlo.trans ?_
      have hgH : g ∈ Ideal.span (H : Set χ.S) := by rw [hH]; exact hg
      have hmap : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb g ∈ Ideal.span ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb) '' (T' : Set χ.S)) := by
        have h3 := Ideal.mem_map_of_mem (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb) hgH
        rw [Ideal.map_span] at h3
        refine Ideal.span_mono (Set.image_mono ?_) h3
        intro x hx
        exact Finset.mem_insert_of_mem hx
      exact_mod_cast _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.valuation_le_sup_of_mem_span Vp.v Vp.le_one T' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb) hmap
  · obtain ⟨⟨hcl, hfin, hcomp, _⟩, hgood, _⟩ := hsnc s X χ L γ hχ tb
    exact ⟨⟨hcl, hfin, hcomp, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdeal.isNowhereDense_iUnion _ hcl).mono hsupp⟩, hgood, hsupp⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdeal.LowerBoundsAndNormalCrossings
