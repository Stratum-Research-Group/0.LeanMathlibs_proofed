import Foliation.Curves.Local.Derivations.TaylorMapKrullDivisibility
import Foliation.Curves.Local.Derivations.DerivationKernelSubfield

universe u

open MvPowerSeries

namespace Foliation.Curves.Local.Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K} {T : BlockTower Ω}

namespace TowerChart

variable {c : TowerChart F T}

theorem isBasisDerivation_basisDerivation (hL10 : ChartDerivationLatticeBasis K F) (hT : T.IsBlockTower F) (hc : c.IsTowerChart)
    (e : Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index) : c.IsBasisDerivation e (c.basisDerivation e) := by
  have hex : ∃ θ, c.IsBasisDerivation e θ := ((hL10 T hT c hc).1 e).exists
  unfold basisDerivation
  rw [dif_pos hex]
  exact hex.choose_spec

theorem R_top_subset_L_top (H : c.PowerSeriesEmbeddingHypotheses) : (c.stageRing T.numBlocks : Set Ω) ⊆ T.stageField F T.numBlocks := fun _ h =>
  (R_subset_normLeOneIn H.chartRingsRegularHenselisation H.isTower H.isChart le_rfl h).1

theorem derivationToFun_of_mem {L : IntermediateField k Ω} (θ : Derivation k L L) {a : Ω} (ha : a ∈ L) :
    derivationToFun θ a = ((θ ⟨a, ha⟩ : L) : Ω) := by
  unfold derivationToFun; rw [dif_pos ha]

theorem derivationToFun_add {L : IntermediateField k Ω} (θ : Derivation k L L) {a b : Ω} (ha : a ∈ L)
    (hb : b ∈ L) : derivationToFun θ (a + b) = derivationToFun θ a + derivationToFun θ b := by
  rw [derivationToFun_of_mem θ ha, derivationToFun_of_mem θ hb, derivationToFun_of_mem θ (L.add_mem ha hb)]
  have : (⟨a + b, L.add_mem ha hb⟩ : L) = ⟨a, ha⟩ + ⟨b, hb⟩ := rfl
  rw [this, map_add]; rfl

theorem derivationToFun_mul {L : IntermediateField k Ω} (θ : Derivation k L L) {a b : Ω} (ha : a ∈ L)
    (hb : b ∈ L) : derivationToFun θ (a * b) = a * derivationToFun θ b + b * derivationToFun θ a := by
  rw [derivationToFun_of_mem θ ha, derivationToFun_of_mem θ hb, derivationToFun_of_mem θ (L.mul_mem ha hb)]
  have : (⟨a * b, L.mul_mem ha hb⟩ : L) = ⟨a, ha⟩ * ⟨b, hb⟩ := rfl
  rw [this, Derivation.leibniz]; rfl

structure PowerSeriesEmbeddingDerivationHypotheses (c : TowerChart F T) : Prop extends c.PowerSeriesEmbeddingHypotheses where
  chartDerivationLatticeBasis : ChartDerivationLatticeBasis K F

variable (H : c.PowerSeriesEmbeddingDerivationHypotheses) (p : T.Index)

noncomputable def towerParamPartialDerivFun (c : TowerChart F T) (p : T.Index) : Ω → Ω := derivationToFun (c.basisDerivation (.inr (.inr p)))

include H

theorem towerParamPartialDerivFun_coord (e : Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index) :
    towerParamPartialDerivFun c p (c.coord e) = if (Sum.inr (Sum.inr p) : Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index) = e then 1 else 0 := by
  have hmem : c.coord e ∈ T.stageField F T.numBlocks := by
    rcases e with i | j | q
    · exact R_top_subset_L_top H.toPowerSeriesEmbeddingHypotheses (c.xp_mem_R i _)
    · exact R_top_subset_L_top H.toPowerSeriesEmbeddingHypotheses (c.kap_subset_R T.numBlocks (H.isChart.isBaseChart.residueField_fg.choose_spec ▸
        IntermediateField.subset_adjoin _ _ (Or.inl ⟨j, rfl⟩)))
    · exact R_top_subset_L_top H.toPowerSeriesEmbeddingHypotheses (c.u_mem_R q q.1.isLt)
  rw [towerParamPartialDerivFun, derivationToFun_of_mem _ hmem,
    TowerChart.isBasisDerivation_basisDerivation H.chartDerivationLatticeBasis H.isTower H.isChart _ e ⟨c.coord e, hmem⟩ rfl]
  by_cases h1 : (Sum.inr (Sum.inr p) : Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index) = e
  · subst h1; simp
  · simp [h1]

theorem towerParamPartialDerivFun_z (e : RegularParameterIndex F T) : towerParamPartialDerivFun c p (c.coords e) = if Sum.inr p = e then 1 else 0 := by
  rcases e with i | q
  · have := towerParamPartialDerivFun_coord H p (Sum.inl i)
    simp only [reduceCtorEq, if_false] at this ⊢
    exact this
  · have := towerParamPartialDerivFun_coord H p (Sum.inr (Sum.inr q))
    simp only [Sum.inr.injEq] at this ⊢
    exact this

theorem towerParamPartialDerivFun_of_mem_kap {a : Ω} (ha : a ∈ c.residueField) : towerParamPartialDerivFun c p a = 0 := by
  have hLJ : residueCoordAlgClosure F ≤ T.stageField F T.numBlocks := le_trans (residueCoordAlgClosure_le_frameFieldAlgClosure) (T.L_mono F (Nat.zero_le _))
  haveI := H.isStandardFramedSetup.1.1
  have hk : residueCoordAlgClosure F ≤ derivationKernelField (c.basisDerivation (.inr (.inr p))) := by
    refine relAlgClosure_le_derivationKernelField (D := c.basisDerivation (.inr (.inr p))) ?_ hLJ
    refine adjoin_le_derivationKernelField _ ?_
    rintro _ ⟨j, rfl⟩
    have hmem : F.residueCoord j ∈ T.stageField F T.numBlocks := hLJ (le_relAlgClosure _ (IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩))
    refine ⟨hmem, ?_⟩
    have := towerParamPartialDerivFun_coord H p (Sum.inr (Sum.inl j))
    simp only [Sum.inr.injEq, reduceCtorEq, if_false] at this
    rw [towerParamPartialDerivFun, derivationToFun_of_mem (c.basisDerivation (.inr (.inr p))) (show c.coord (Sum.inr (Sum.inl j)) ∈ T.stageField F T.numBlocks
      from hmem)] at this
    exact Subtype.ext this
  obtain ⟨hmem, h0⟩ := hk (H.isChart.isBaseChart.residueField_le ha)
  rw [towerParamPartialDerivFun, derivationToFun_of_mem _ hmem, h0]; rfl

theorem aeval_z_mem_L_top (Q : MvPolynomial (RegularParameterIndex F T) c.residueField) : MvPolynomial.aeval c.coords Q ∈ T.stageField F T.numBlocks :=
  R_top_subset_L_top H.toPowerSeriesEmbeddingHypotheses (H.toPowerSeriesEmbeddingHypotheses.coordPolySubalgebraOverBase_le_R (c.aeval_coords_mem_coordPolySubalgebraOverBase Q))

theorem towerParamPartialDerivFun_add {a b : Ω} (ha : a ∈ T.stageField F T.numBlocks) (hb : b ∈ T.stageField F T.numBlocks) :
    towerParamPartialDerivFun c p (a + b) = towerParamPartialDerivFun c p a + towerParamPartialDerivFun c p b := derivationToFun_add _ ha hb

theorem towerParamPartialDerivFun_mul {a b : Ω} (ha : a ∈ T.stageField F T.numBlocks) (hb : b ∈ T.stageField F T.numBlocks) :
    towerParamPartialDerivFun c p (a * b) = a * towerParamPartialDerivFun c p b + b * towerParamPartialDerivFun c p a := derivationToFun_mul _ ha hb

theorem towerParamPartialDerivFun_aeval (Q : MvPolynomial (RegularParameterIndex F T) c.residueField) :
    towerParamPartialDerivFun c p (MvPolynomial.aeval c.coords Q) =
                             MvPolynomial.aeval c.coords (MvPolynomial.pderiv (Sum.inr p) Q) := by
  classical
  induction Q using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.aeval_C, MvPolynomial.pderiv_C, map_zero]
    exact towerParamPartialDerivFun_of_mem_kap H p a.2
  | add Q1 Q2 h1 h2 =>
    rw [map_add, towerParamPartialDerivFun_add H p (aeval_z_mem_L_top H Q1) (aeval_z_mem_L_top H Q2), h1, h2,
      map_add, map_add]
  | mul_X Q e ih =>
    have hz : c.coords e ∈ T.stageField F T.numBlocks := R_top_subset_L_top H.toPowerSeriesEmbeddingHypotheses (z_mem_R e)
    rw [map_mul, MvPolynomial.aeval_X, towerParamPartialDerivFun_mul H p (aeval_z_mem_L_top H Q) hz, ih,
      towerParamPartialDerivFun_z H p, Derivation.leibniz, MvPolynomial.pderiv_X, smul_eq_mul, smul_eq_mul, map_add,
      map_mul, map_mul, MvPolynomial.aeval_X, Pi.single_apply]
    by_cases he : e = Sum.inr p
    · subst he; simp
    · have he' : ¬ Sum.inr p = e := fun h => he h.symm
      simp [he, he']

theorem towerParamPartialDerivFun_mem_R {g : Ω} (hg : g ∈ c.stageRing T.numBlocks) : towerParamPartialDerivFun c p g ∈ c.stageRing T.numBlocks := by
  have hmem := R_top_subset_L_top H.toPowerSeriesEmbeddingHypotheses hg
  rw [towerParamPartialDerivFun, derivationToFun_of_mem _ hmem]
  exact ((H.chartDerivationLatticeBasis T H.isTower c H.isChart).2.1 (.inr (.inr p))).1 ⟨g, hmem⟩ hg

noncomputable def towerParamPartialDeriv (g : c.stageRing T.numBlocks) : c.stageRing T.numBlocks := ⟨towerParamPartialDerivFun c p g, towerParamPartialDerivFun_mem_R H p g.2⟩

noncomputable def taylorPartialDerivDefect (g : c.stageRing T.numBlocks) : c.PowerSeriesRing :=
  chartRingToPowerSeries H.toPowerSeriesEmbeddingHypotheses (towerParamPartialDeriv H p g) - MvPowerSeries.pderiv (R := c.residueField) (Sum.inr p) (chartRingToPowerSeries H.toPowerSeriesEmbeddingHypotheses g)

theorem towerParamPartialDeriv_add (a b : c.stageRing T.numBlocks) : towerParamPartialDeriv H p (a + b) = towerParamPartialDeriv H p a + towerParamPartialDeriv H p b :=
  Subtype.ext (derivationToFun_add _ (R_top_subset_L_top H.toPowerSeriesEmbeddingHypotheses a.2) (R_top_subset_L_top H.toPowerSeriesEmbeddingHypotheses b.2))

theorem towerParamPartialDeriv_mul (a b : c.stageRing T.numBlocks) : towerParamPartialDeriv H p (a * b) = a * towerParamPartialDeriv H p b + b * towerParamPartialDeriv H p a :=
  Subtype.ext (derivationToFun_mul _ (R_top_subset_L_top H.toPowerSeriesEmbeddingHypotheses a.2) (R_top_subset_L_top H.toPowerSeriesEmbeddingHypotheses b.2))

theorem taylorPartialDerivDefect_add (a b : c.stageRing T.numBlocks) : taylorPartialDerivDefect H p (a + b) = taylorPartialDerivDefect H p a + taylorPartialDerivDefect H p b := by
  simp only [taylorPartialDerivDefect, towerParamPartialDeriv_add, map_add]; ring

theorem taylorPartialDerivDefect_mul (a b : c.stageRing T.numBlocks) :
    taylorPartialDerivDefect H p (a * b) = chartRingToPowerSeries H.toPowerSeriesEmbeddingHypotheses a * taylorPartialDerivDefect H p b + chartRingToPowerSeries H.toPowerSeriesEmbeddingHypotheses b * taylorPartialDerivDefect H p a := by
  simp only [taylorPartialDerivDefect, towerParamPartialDeriv_mul, map_add, map_mul, Derivation.leibniz, smul_eq_mul]; ring

theorem taylorPartialDerivDefect_polyEvalInChartRing (Q : MvPolynomial (RegularParameterIndex F T) c.residueField) : taylorPartialDerivDefect H p (polyEvalInChartRing H.toPowerSeriesEmbeddingHypotheses Q) = 0 := by
  have : towerParamPartialDeriv H p (polyEvalInChartRing H.toPowerSeriesEmbeddingHypotheses Q) = polyEvalInChartRing H.toPowerSeriesEmbeddingHypotheses (MvPolynomial.pderiv (Sum.inr p) Q) :=
    Subtype.ext (towerParamPartialDerivFun_aeval H p Q)
  rw [taylorPartialDerivDefect, this, chartRingToPowerSeries_polyEvalInChartRing, chartRingToPowerSeries_polyEvalInChartRing, MvPowerSeries.pderiv_coe, sub_self]

theorem taylorPartialDerivDefect_mem_span_X_pow (n : ℕ) : ∀ h ∈ regularParameterIdeal c ^ (n + 1),
    taylorPartialDerivDefect H p h ∈ Ideal.span (Set.range (X : RegularParameterIndex F T → c.PowerSeriesRing)) ^ n := by
  induction n with
  | zero => intro h _; simp
  | succ n ih =>
    intro h hh
    rw [pow_succ] at hh
    refine Submodule.mul_induction_on (C := fun h => taylorPartialDerivDefect H p h ∈
      Ideal.span (Set.range (X : RegularParameterIndex F T → c.PowerSeriesRing)) ^ (n + 1)) hh ?_ ?_
    · intro a ha b hb
      rw [taylorPartialDerivDefect_mul]
      refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ ?_) ?_
      · exact map_iota_regularParameterIdeal_pow_le H.toPowerSeriesEmbeddingHypotheses (n + 1) (Ideal.mem_map_of_mem _ ha)
      · rw [pow_succ']
        have := map_iota_regularParameterIdeal_pow_le H.toPowerSeriesEmbeddingHypotheses 1 (Ideal.mem_map_of_mem _ (by rwa [pow_one] : b ∈ regularParameterIdeal c ^ 1))
        rw [pow_one] at this
        exact Ideal.mul_mem_mul this (ih a ha)
    · intro x y hx hy
      rw [taylorPartialDerivDefect_add]; exact Ideal.add_mem _ hx hy

theorem iota_towerParamPartialDeriv (g : c.stageRing T.numBlocks) :
    chartRingToPowerSeries H.toPowerSeriesEmbeddingHypotheses (towerParamPartialDeriv H p g) = MvPowerSeries.pderiv (R := c.residueField) (Sum.inr p) (chartRingToPowerSeries H.toPowerSeriesEmbeddingHypotheses g) := by
  rw [← sub_eq_zero]
  change taylorPartialDerivDefect H p g = 0
  refine MvPowerSeries.ext fun m => ?_
  obtain ⟨Q, hQ⟩ := exists_sub_polyEvalInChartRing_mem_regularParameterIdeal_pow H.toPowerSeriesEmbeddingHypotheses (m.degree + 1 + 1) g
  have hg : g = (g - polyEvalInChartRing H.toPowerSeriesEmbeddingHypotheses Q) + polyEvalInChartRing H.toPowerSeriesEmbeddingHypotheses Q := by ring
  rw [hg, taylorPartialDerivDefect_add, taylorPartialDerivDefect_polyEvalInChartRing, add_zero, map_zero]
  exact mvPowerSeries_coeff_eq_zero_of_mem_span_X_pow _ (taylorPartialDerivDefect_mem_span_X_pow H p _ _ hQ) m (Nat.lt_succ_self _)

end TowerChart

end Foliation.Curves.Local.Derivations
