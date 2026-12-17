import Foliation.AllRanks.Resolution.LocalizedChartDatum
import Foliation.AllRanks.Resolution.InvariantOfSameActions

universe u

noncomputable section

namespace Foliation.AllRanks.Resolution

open Polynomial Resolution

namespace ChartDatum

variable {M : Type u} [CommRing M] (Δ : DerivationDatum M) (ci : BlowupChartData M Δ.rank) (Dt : Fin Δ.rank → IntDerivation ci.AdjoinRadicalAway)

lemma actionLocal_sum_smul {ι : Type*} (s : Finset ι) (c : ι → ci.AdjoinRadicalAway) (A : ι → Fin Δ.rank → ci.AdjoinRadicalAway) (g : ci.AdjoinRadicalAway) :
    ci.actionLocal Dt (∑ i ∈ s, c i • A i) g = ∑ i ∈ s, c i * ci.actionLocal Dt (A i) g := by
  unfold BlowupChartData.actionLocal
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun k _ => by ring))

lemma localizedDatum_act (η : Fin Δ.rank → ci.AdjoinRadicalAway) (g : ci.AdjoinRadicalAway) : (LocalizedChart.localizedDatum Δ ci Dt).action η g = ci.actionLocal Dt η g := rfl

lemma localizedDatum_brk (η ζ : Fin Δ.rank → ci.AdjoinRadicalAway) : (LocalizedChart.localizedDatum Δ ci Dt).bracket η ζ = ci.bracketLocal Δ rfl Dt η ζ := rfl

variable {Δ ci}
variable (D1 : DerivationDatum ci.chartRing)

def chartBasisField (h : D1.rank = ci.numContacts + ci.complementRank) (i : Fin D1.rank) : Fin Δ.rank → ci.AdjoinRadicalAway := ci.chartBasis (Fin.cast h i)

lemma actionLocal_chartBasisField_comm (hD : Δ.IsLieDatum) (hw : 1 ≤ ci.denominator) (hN : 1 ≤ ci.exponent)
    (hext : ∀ i f, Dt i (ci.toAdjoinRadicalAway f) = ci.toAdjoinRadicalAway (Δ.derivation i f)) (h : D1.rank = ci.numContacts + ci.complementRank)
    (hbr : ∀ i j, ci.bracketLocal Δ rfl Dt (ci.chartBasis (Fin.cast h i)) (ci.chartBasis (Fin.cast h j)) =
      ∑ l, ((D1.structConst i j l : ci.chartRing) : ci.AdjoinRadicalAway) • ci.chartBasis (Fin.cast h l))
    (i j : Fin D1.rank) (g : ci.AdjoinRadicalAway) :
    ci.actionLocal Dt (chartBasisField D1 h i) (ci.actionLocal Dt (chartBasisField D1 h j) g) - ci.actionLocal Dt (chartBasisField D1 h j) (ci.actionLocal Dt (chartBasisField D1 h i) g)
      = ∑ l, ((D1.structConst i j l : ci.chartRing) : ci.AdjoinRadicalAway) * ci.actionLocal Dt (chartBasisField D1 h l) g := by
  rw [← LocalizedChart.actionLocal_bracketLocal Δ ci Dt hD hw hN hext]
  unfold chartBasisField
  rw [hbr, actionLocal_sum_smul]

lemma anchor_of_isChartDatum (hC : ci.IsChartDatum Δ rfl Dt D1) (hD : Δ.IsLieDatum) (hw : 1 ≤ ci.denominator) (hN : 1 ≤ ci.exponent)
    (hext : ∀ i f, Dt i (ci.toAdjoinRadicalAway f) = ci.toAdjoinRadicalAway (Δ.derivation i f)) :
    ∀ a b f, D1.action (D1.bracket a b) f = D1.action a (D1.action b f) - D1.action b (D1.action a f) := by
  obtain ⟨h, hDD, hbr, -⟩ := hC
  apply act_brk_of_commutators D1
  intro i j f
  apply Subtype.ext
  simp only [AddSubgroupClass.coe_sub, AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, hDD]
  exact actionLocal_chartBasisField_comm Dt D1 hD hw hN hext h hbr i j f

lemma chartRing_fg : ci.chartRing.FG := by
  classical
  refine ⟨insert ci.radical (ci.idealGens.map (fun q => ci.toAdjoinRadicalAway q.1 * ci.radicalZpow (-(q.2 : ℤ)))).toFinset, ?_⟩
  unfold BlowupChartData.chartRing
  congr 1
  ext y
  simp only [Finset.coe_insert, List.coe_toFinset, List.mem_map, Set.mem_insert_iff,
    Set.mem_union, Set.mem_singleton_iff, Set.mem_setOf_eq]
  constructor
  · rintro (h | ⟨q, hq, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨q, hq, rfl⟩
  · rintro (h | ⟨q, hq, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨q, hq, rfl⟩

theorem isLieDatum_of_isChartDatum (hC : ci.IsChartDatum Δ rfl Dt D1) (hD : Δ.IsLieDatum) (hw : 1 ≤ ci.denominator) (hN : 1 ≤ ci.exponent)
    (hext : ∀ i f, Dt i (ci.toAdjoinRadicalAway f) = ci.toAdjoinRadicalAway (Δ.derivation i f)) : D1.IsLieDatum := by
  refine ⟨?_, ?_, anchor_of_isChartDatum Dt D1 hC hD hw hN hext⟩
  · have : IsNoetherianRing M := hD.1
    have : Algebra.FiniteType M ci.chartRing := (Subalgebra.fg_iff_finiteType _).mp chartRing_fg
    exact Algebra.FiniteType.isNoetherianRing M ci.chartRing
  · intro n hn
    have := (hD.2.1 n hn).map (algebraMap M ci.chartRing)
    simpa using this

def chartBasisDer (h : D1.rank = ci.numContacts + ci.complementRank) (i : Fin D1.rank) : IntDerivation ci.AdjoinRadicalAway := ∑ k, (chartBasisField D1 h i k) • Dt k

lemma chartBasisDer_apply (h : D1.rank = ci.numContacts + ci.complementRank) (i : Fin D1.rank) (g : ci.AdjoinRadicalAway) :
    chartBasisDer Dt D1 h i g = ci.actionLocal Dt (chartBasisField D1 h i) g := by
  unfold chartBasisDer BlowupChartData.actionLocal
  rw [LocalizedChart.der_sum_apply]
  simp only [LocalizedChart.der_smul_apply]

abbrev chartDatumLocalized (h : D1.rank = ci.numContacts + ci.complementRank) : DerivationDatum ci.AdjoinRadicalAway := D1.baseChange (algebraMap ci.chartRing ci.AdjoinRadicalAway) (chartBasisDer Dt D1 h)

lemma chartDatumLocalized_act (h : D1.rank = ci.numContacts + ci.complementRank) (η : Fin D1.rank → ci.AdjoinRadicalAway) (g : ci.AdjoinRadicalAway) :
    (chartDatumLocalized Dt D1 h).action η g = ci.actionLocal Dt (∑ i, η i • chartBasisField D1 h i) g := by
  rw [actionLocal_sum_smul]
  unfold chartDatumLocalized DerivationDatum.baseChange DerivationDatum.action
  simp only [chartBasisDer_apply]

theorem isLieDatum_chartDatumLocalized (hD : Δ.IsLieDatum) (hw : 1 ≤ ci.denominator) (hN : 1 ≤ ci.exponent)
    (hext : ∀ i f, Dt i (ci.toAdjoinRadicalAway f) = ci.toAdjoinRadicalAway (Δ.derivation i f)) (h : D1.rank = ci.numContacts + ci.complementRank)
    (hbr : ∀ i j, ci.bracketLocal Δ rfl Dt (ci.chartBasis (Fin.cast h i)) (ci.chartBasis (Fin.cast h j)) =
      ∑ l, ((D1.structConst i j l : ci.chartRing) : ci.AdjoinRadicalAway) • ci.chartBasis (Fin.cast h l)) : (chartDatumLocalized Dt D1 h).IsLieDatum := by
  refine ⟨LocalizedChart.isNoetherianRing_ls hD.1 ci, LocalizedChart.isUnit_natCast_ls hD.2.1 ci, ?_⟩
  apply act_brk_of_commutators
  intro i j g
  show chartBasisDer Dt D1 h i (chartBasisDer Dt D1 h j g) - chartBasisDer Dt D1 h j (chartBasisDer Dt D1 h i g) =
    ∑ k, ((D1.structConst i j k : ci.chartRing) : ci.AdjoinRadicalAway) * chartBasisDer Dt D1 h k g
  erw [chartBasisDer_apply Dt D1 h j, chartBasisDer_apply Dt D1 h i, chartBasisDer_apply Dt D1 h i, chartBasisDer_apply Dt D1 h j]
  simp only [chartBasisDer_apply]
  exact actionLocal_chartBasisField_comm Dt D1 hD hw hN hext h hbr i j g

lemma compat_chartBasisDer (h : D1.rank = ci.numContacts + ci.complementRank)
    (hDD : ∀ i f, ((D1.derivation i f : ci.chartRing) : ci.AdjoinRadicalAway) = ci.actionLocal Dt (ci.chartBasis (Fin.cast h i)) (f : ci.AdjoinRadicalAway)) :
    D1.CompatibleDerivations (algebraMap ci.chartRing ci.AdjoinRadicalAway) (chartBasisDer Dt D1 h) := by
  intro i f
  rw [chartBasisDer_apply]
  exact (hDD i f).symm

lemma mem_span_range_chartBasis (hdec : ∀ η : Fin Δ.rank → M, ∃! cd : (Fin ci.numContacts → M) × (Fin ci.complementRank → M),
      η = ∑ l, cd.1 l • ci.transversalField l + ∑ t, cd.2 t • ci.β t) (A : Fin Δ.rank → ci.AdjoinRadicalAway) :
    A ∈ Submodule.span ci.AdjoinRadicalAway (Set.range ci.chartBasis) := by
  have hY : ∀ l, ci.fieldToLocal (ci.transversalField l) ∈ Submodule.span ci.AdjoinRadicalAway (Set.range ci.chartBasis) := by
    intro l
    have hm : ci.chartBasis (Fin.castAdd ci.complementRank l) ∈ Submodule.span ci.AdjoinRadicalAway (Set.range ci.chartBasis) :=
      Submodule.subset_span ⟨_, rfl⟩
    have e : ci.fieldToLocal (ci.transversalField l) = ci.radicalInv ^ ci.scaledWeight l • ci.chartBasis (Fin.castAdd ci.complementRank l) := by
      funext i
      simp only [BlowupChartData.chartBasis, Fin.addCases_left, Pi.smul_apply, smul_eq_mul, BlowupChartData.fieldToLocal]
      rw [← mul_assoc, ← mul_pow, BlowupChartTransforms.radicalInv_mul_radical, one_pow, one_mul]
    rw [e]; exact Submodule.smul_mem _ _ hm
  have hβ : ∀ t, ci.fieldToLocal (ci.β t) ∈ Submodule.span ci.AdjoinRadicalAway (Set.range ci.chartBasis) := by
    intro t
    have hm : ci.chartBasis (Fin.natAdd ci.numContacts t) ∈ Submodule.span ci.AdjoinRadicalAway (Set.range ci.chartBasis) :=
      Submodule.subset_span ⟨_, rfl⟩
    simp only [BlowupChartData.chartBasis, Fin.addCases_right] at hm
    exact hm
  have hE : ∀ j, (Pi.single j (1 : ci.AdjoinRadicalAway) : Fin Δ.rank → ci.AdjoinRadicalAway) ∈ Submodule.span ci.AdjoinRadicalAway (Set.range ci.chartBasis) := by
    intro j
    rw [ChartOverLowerInvariant.single_one_eq_fieldToLocal_single]
    obtain ⟨⟨c, d⟩, hcd, -⟩ := hdec (Pi.single j 1)
    simp only at hcd
    rw [hcd, ChartOverLowerInvariant.fieldToLocal_add, ChartOverLowerInvariant.fieldToLocal_sum, ChartOverLowerInvariant.fieldToLocal_sum]
    refine add_mem (Submodule.sum_mem _ (fun l _ => ?_)) (Submodule.sum_mem _ (fun t _ => ?_))
    · rw [ChartOverLowerInvariant.fieldToLocal_smul]; exact Submodule.smul_mem _ _ (hY l)
    · rw [ChartOverLowerInvariant.fieldToLocal_smul]; exact Submodule.smul_mem _ _ (hβ t)
  rw [← Finset.univ_sum_single A]
  refine Submodule.sum_mem _ (fun j _ => ?_)
  have : (Pi.single j (A j) : Fin Δ.rank → ci.AdjoinRadicalAway) = A j • Pi.single j (1 : ci.AdjoinRadicalAway) := by
    funext x
    by_cases hx : x = j
    · subst hx; simp
    · simp [hx]
  rw [this]
  exact Submodule.smul_mem _ _ (hE j)

theorem sameActions_chartDatumLocalized (h : D1.rank = ci.numContacts + ci.complementRank)
    (hdec : ∀ η : Fin Δ.rank → M, ∃! cd : (Fin ci.numContacts → M) × (Fin ci.complementRank → M),
      η = ∑ l, cd.1 l • ci.transversalField l + ∑ t, cd.2 t • ci.β t) :
    SameActions (chartDatumLocalized Dt D1 h) (LocalizedChart.localizedDatum Δ ci Dt) := by
  constructor
  · intro η
    exact ⟨∑ i, η i • chartBasisField D1 h i, fun g => (chartDatumLocalized_act Dt D1 h η g).symm⟩
  · intro A
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ci.AdjoinRadicalAway).mp (mem_span_range_chartBasis hdec A)
    have e : ∑ i, c (Fin.cast h i) • chartBasisField D1 h i = A := by
      rw [← hc]; exact Fintype.sum_equiv (finCongr h) _ _ (fun i => rfl)
    exact ⟨fun i => c (Fin.cast h i), fun g => (chartDatumLocalized_act Dt D1 h _ g).trans (by rw [e]; rfl)⟩

lemma chartDatumLocalized_R (hw : 1 ≤ ci.denominator) (hRJ : ∀ f ∈ Δ.ideal, f ∈ ci.reesIdeal 1) (h : D1.rank = ci.numContacts + ci.complementRank)
    (hR : D1.ideal = ci.chartIdeal Δ) : (chartDatumLocalized Dt D1 h).ideal = (LocalizedChart.localizedDatum Δ ci Dt).ideal := by
  show D1.ideal.map (algebraMap ci.chartRing ci.AdjoinRadicalAway) = Δ.ideal.map ci.toAdjoinRadicalAway
  rw [hR]
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    unfold BlowupChartData.chartIdeal
    rw [Ideal.span_le]
    rintro m ⟨f, hf, hm⟩
    show algebraMap ci.chartRing ci.AdjoinRadicalAway m ∈ Δ.ideal.map ci.toAdjoinRadicalAway
    change (m : ci.AdjoinRadicalAway) ∈ _
    rw [hm]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hf)
  · rw [Ideal.map_le_iff_le_comap]
    intro f hf
    rw [Ideal.mem_comap]
    have : ci.toAdjoinRadicalAway f = algebraMap ci.chartRing ci.AdjoinRadicalAway (algebraMap M ci.chartRing f) := rfl
    rw [this]
    exact Ideal.mem_map_of_mem _ (ChartOverLowerInvariant.ideal_map_le_R1 ci Δ hw hRJ (Ideal.mem_map_of_mem _ hf))

end ChartDatum

end Foliation.AllRanks.Resolution

end
