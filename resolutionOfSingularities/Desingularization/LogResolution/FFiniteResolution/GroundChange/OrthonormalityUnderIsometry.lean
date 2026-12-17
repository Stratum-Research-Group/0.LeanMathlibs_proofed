import Desingularization.LogResolution.FFiniteResolution.GroundChange.RelationIdeal
import Desingularization.LogResolution.ContractionFlows.CoefficientMap
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.FFiniteRings.GroundFieldChange Desingularization.LogResolution.ArtinSchreierFlows.MonomialSubstitution

section
variable {E H : Type u} [NormedField E] [NormedField H]

private lemma sphericallyComplete_of_top (h : Desingularization.AbsorbingWords.SphericallyComplete (⊤ : Subfield E)) : Desingularization.AbsorbingWords.SphericallyComplete E := by
  intro S hne hpair
  let e : E → (⊤ : Subfield E) := fun a => ⟨a, trivial⟩
  let S' : Set ((⊤ : Subfield E) × ℝ) := {q | ((q.1 : E), q.2) ∈ S}
  have hne' : S'.Nonempty := by
    obtain ⟨⟨x, r⟩, hx⟩ := hne; exact ⟨(e x, r), hx⟩
  have hpair' : ∀ a ∈ S', ∀ b ∈ S',
      (Metric.closedBall a.1 a.2 ∩ Metric.closedBall b.1 b.2).Nonempty := by
    intro a ha b hb
    obtain ⟨z, hz1, hz2⟩ := hpair _ ha _ hb
    refine ⟨e z, ?_, ?_⟩
    · rw [Metric.mem_closedBall, Subtype.dist_eq]; exact hz1
    · rw [Metric.mem_closedBall, Subtype.dist_eq]; exact hz2
  obtain ⟨z, hz⟩ := h S' hne' hpair'
  refine ⟨(z : E), Set.mem_iInter₂.2 fun b hb => ?_⟩
  have hmem : (e b.1, b.2) ∈ S' := hb
  have h2 := Set.mem_iInter₂.1 hz _ hmem
  rw [Metric.mem_closedBall, Subtype.dist_eq] at h2
  exact h2

private lemma exists_semilinear_addMonoidHom_apply_eq_one [IsUltrametricDist H] (T : E →+* H) (hT : ∀ x, ‖T x‖ = ‖x‖)
    (hE : Desingularization.AbsorbingWords.SphericallyComplete E) (x : H) (hx : x ≠ 0) :
    ∃ Λ : H →+ E, (∀ a y, Λ (T a * y) = a * Λ y) ∧ (∀ y, ‖Λ y‖ ≤ ‖y‖ * ‖x‖⁻¹) ∧ Λ x = 1 := by
  classical
  obtain ⟨π, hπc, hπn⟩ := Desingularization.LogResolution.DeckTransformations.existsNormOneRetraction H T.fieldRange (sphericallyComplete_fieldRange T hT hE)
  have pre : ∀ z : T.fieldRange, ∃ b, T b = z := fun z => RingHom.mem_fieldRange.1 z.2
  choose pr hpr using pre
  have hinj : Function.Injective T := T.injective
  let Λ : H →+ E :=
    { toFun := fun y => pr (π (x⁻¹ * y))
      map_zero' := hinj (by rw [hpr, mul_zero, map_zero, map_zero]; rfl)
      map_add' := fun y y' => hinj (by
        rw [map_add, hpr, hpr, hpr, mul_add, map_add]; rfl) }
  have hΛ : ∀ y, T (Λ y) = π (x⁻¹ * y) := fun y => hpr _
  refine ⟨Λ, fun b y => hinj ?_, fun y => ?_, hinj ?_⟩
  · rw [hΛ (T b * y), T.map_mul, hΛ y]
    have hsm : x⁻¹ * (T b * y) = (⟨T b, b, rfl⟩ : T.fieldRange) • (x⁻¹ * y) := by
      rw [Algebra.smul_def]; show _ = T b * (x⁻¹ * y); ring
    rw [hsm, LinearMap.map_smul]
    rfl
  · rw [← hT, hΛ]
    calc ‖((π (x⁻¹ * y) : T.fieldRange) : H)‖ ≤ ‖x⁻¹ * y‖ := hπn _
      _ = ‖y‖ * ‖x‖⁻¹ := by rw [norm_mul, norm_inv, mul_comm]
  · rw [hΛ, map_one, inv_mul_cancel₀ hx]
    have h1 := hπc 1
    exact congrArg Subtype.val h1

variable {σ : Type}

private lemma hasBoundedCoeffs_of_isRestricted {f : MvPowerSeries σ E} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f := by
  classical
  refine ⟨1 + ∑ I ∈ (hf 1 one_pos).toFinset, ‖coeff I f‖, fun I => ?_⟩
  have h0 : 0 ≤ ∑ I ∈ (hf 1 one_pos).toFinset, ‖coeff I f‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  by_cases hI : 1 ≤ ‖coeff I f‖
  · have hm : I ∈ (hf 1 one_pos).toFinset := (Set.Finite.mem_toFinset _).2 hI
    have := Finset.single_le_sum (f := fun I => ‖coeff I f‖) (fun _ _ => norm_nonneg _) hm
    linarith
  · linarith [not_le.1 hI]

private lemma isRestricted_zero : Desingularization.NonarchimedeanAnalysis.IsRestricted (0 : MvPowerSeries σ E) := by
  intro ε hε
  convert Set.finite_empty using 1
  ext I; simp only [map_zero, norm_zero, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
  exact hε

private lemma isRestricted_one : Desingularization.NonarchimedeanAnalysis.IsRestricted (1 : MvPowerSeries σ E) := by
  classical
  intro ε hε
  refine (Set.finite_singleton (0 : σ →₀ ℕ)).subset fun I hI => ?_
  simp only [Set.mem_ofPred_eq, coeff_one] at hI
  by_contra h
  rw [if_neg (by simpa using h), norm_zero] at hI
  exact absurd hI (not_le.2 hε)

private lemma isRestricted_mapCoeff (Λ : H →+ E) {K : ℝ} (hK : 0 < K) (hΛ : ∀ y, ‖Λ y‖ ≤ ‖y‖ * K)
    {f : MvPowerSeries σ H} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) : Desingularization.NonarchimedeanAnalysis.IsRestricted (mapCoeff Λ f) := by
  intro ε hε
  refine (hf (ε / K) (div_pos hε hK)).subset fun I hI => ?_
  simp only [Set.mem_ofPred_eq, coeff_mapCoeff] at hI ⊢
  rw [div_le_iff₀ hK]
  exact hI.trans (hΛ _)

private lemma mapCoeff_C (Λ : H →+ E) (a : H) : mapCoeff Λ (C a : MvPowerSeries σ H) = C (Λ a) := by
  classical
  ext K
  rw [coeff_mapCoeff, coeff_C, coeff_C]
  split_ifs <;> simp

private lemma hasBoundedCoeffs_map (T : E →+* H) (hT : ∀ x, ‖T x‖ = ‖x‖) {f : MvPowerSeries σ E} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (map T f) := by
  obtain ⟨B, hB⟩ := hf; exact ⟨B, fun I => by rw [coeff_map, hT]; exact hB I⟩

private lemma map_id (f : MvPowerSeries σ E) : map (RingHom.id E) f = f := by
  ext I; rw [coeff_map]; rfl

end

theorem orthonormalXZeroEqOneOfIsometry (p : ℕ) : OrthonormalXZeroEqOneOfIsometry p := by
  intro E _ _ _ _ κ _ F hsph H _ _ _ T hT s c hc hE b r
  classical
  have hE' := sphericallyComplete_of_top hsph
  have hne : Nonempty {q : (Fin F.nf → MvPowerSeries (Fin F.m) H) × MvPowerSeries (Fin F.m) H //
      (∀ i, Desingularization.NonarchimedeanAnalysis.IsRestricted (q.1 i)) ∧ Desingularization.NonarchimedeanAnalysis.IsRestricted q.2} := ⟨⟨(0, 0), fun _ => isRestricted_zero, isRestricted_zero⟩⟩
  have hbddE : ∀ g : MvPowerSeries (Fin F.m) E, BddBelow (Set.range fun q :
      {q : (Fin F.nf → MvPowerSeries (Fin F.m) E) × MvPowerSeries (Fin F.m) E //
        (∀ i, Desingularization.NonarchimedeanAnalysis.IsRestricted (q.1 i)) ∧ Desingularization.NonarchimedeanAnalysis.IsRestricted q.2} =>
      Desingularization.NonarchimedeanAnalysis.supNorm (g + ∑ i, q.1.1 i * MvPowerSeries.map (RingHom.id E) (F.relationsAtZero i) + q.1.2 * (X ⟨0, F.m_pos⟩ - 1))) :=
    fun g => ⟨0, by rintro _ ⟨q, rfl⟩; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _⟩
  unfold FrobeniusFiniteFrame.residueNormModXZeroSubOne
  refine le_ciInf fun q => ?_
  obtain ⟨⟨qq, q0⟩, hqq, hq0⟩ := q
  by_cases hbr : b r = 0
  · rw [hbr, norm_zero]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _
  by_cases hF : ∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (F.relationsAtZero i)
  swap
  · exfalso
    push Not at hF
    obtain ⟨i, hi⟩ := hF
    have h1 := hE (fun _ => 1) r
    rw [norm_one] at h1
    have hle := ciInf_le (hbddE (∑ r', C 1 * c r'))
      ⟨(fun i' => if i' = i then 1 else 0, 0), fun i' => by dsimp only; split_ifs; exacts [isRestricted_one, isRestricted_zero],
        isRestricted_zero⟩
    have hsum : (∑ i', (if i' = i then (1 : MvPowerSeries (Fin F.m) E) else 0) *
        MvPowerSeries.map (RingHom.id E) (F.relationsAtZero i')) = F.relationsAtZero i := by
      simp only [ite_mul, one_mul, zero_mul, map_id, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    simp only [hsum, zero_mul, add_zero] at hle
    have hgb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (∑ r', C (1 : E) * c r') :=
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun r' _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (hasBoundedCoeffs_of_isRestricted (hc r').2)
    have hnb : ¬ BddAbove (Set.range fun I => ‖coeff I (∑ r', C (1 : E) * c r' + F.relationsAtZero i)‖) := by
      intro hb
      apply hi
      have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_iff_bddAbove _).2 hb) hgb
      simpa using this
    have h0 : Desingularization.NonarchimedeanAnalysis.supNorm (∑ r', C (1 : E) * c r' + F.relationsAtZero i) = 0 := Real.iSup_of_not_bddAbove hnb
    unfold FrobeniusFiniteFrame.residueNormModXZeroSubOne at h1
    linarith [h1.trans (hle.trans h0.le)]
  have hbpos : 0 < ‖b r‖ := norm_pos_iff.2 hbr
  obtain ⟨Λ, hΛ, hΛn, hΛx⟩ := exists_semilinear_addMonoidHom_apply_eq_one T hT hE' (b r) hbr
  have hKpos : 0 < ‖b r‖⁻¹ := inv_pos.2 hbpos
  have hX : (X ⟨0, F.m_pos⟩ - 1 : MvPowerSeries (Fin F.m) H) = MvPowerSeries.map T (X ⟨0, F.m_pos⟩ - 1) := by
    rw [map_sub, map_X, map_one]
  have hy : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (∑ r', C (b r') * MvPowerSeries.map T (c r') + ∑ i, qq i * MvPowerSeries.map T (F.relationsAtZero i) +
      q0 * (X ⟨0, F.m_pos⟩ - 1)) := by
    refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_add (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_add ?_ ?_) ?_
    · exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun r' _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (hasBoundedCoeffs_map T hT (hasBoundedCoeffs_of_isRestricted (hc r').2))
    · exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun i _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hasBoundedCoeffs_of_isRestricted (hqq i)) (hasBoundedCoeffs_map T hT (hF i))
    · exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hasBoundedCoeffs_of_isRestricted hq0) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X _) Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_one)
  have key : mapCoeff Λ (∑ r', C (b r') * MvPowerSeries.map T (c r') + ∑ i, qq i * MvPowerSeries.map T (F.relationsAtZero i) +
      q0 * (X ⟨0, F.m_pos⟩ - 1)) = ∑ r', C (Λ (b r')) * c r' +
      ∑ i, mapCoeff Λ (qq i) * MvPowerSeries.map (RingHom.id E) (F.relationsAtZero i) + mapCoeff Λ q0 * (X ⟨0, F.m_pos⟩ - 1) := by
    rw [mapCoeff_add, mapCoeff_add, mapCoeff_sum, mapCoeff_sum, hX, mapCoeff_mul_map T Λ hΛ]
    congr 2
    · refine Finset.sum_congr rfl fun r' _ => ?_
      rw [mapCoeff_mul_map T Λ hΛ, mapCoeff_C]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [mapCoeff_mul_map T Λ hΛ, map_id]
  have h1 := hE (fun r' => Λ (b r')) r
  simp only [hΛx, norm_one] at h1
  have hle := ciInf_le (hbddE (∑ r', C (Λ (b r')) * c r'))
    ⟨(fun i => mapCoeff Λ (qq i), mapCoeff Λ q0), fun i => isRestricted_mapCoeff Λ hKpos hΛn (hqq i), isRestricted_mapCoeff Λ hKpos hΛn hq0⟩
  unfold FrobeniusFiniteFrame.residueNormModXZeroSubOne at h1
  have h2 := h1.trans hle
  simp only at h2
  rw [← key] at h2
  have h3 : Desingularization.NonarchimedeanAnalysis.supNorm (mapCoeff Λ (∑ r', C (b r') * MvPowerSeries.map T (c r') + ∑ i, qq i * MvPowerSeries.map T (F.relationsAtZero i) +
      q0 * (X ⟨0, F.m_pos⟩ - 1))) ≤ Desingularization.NonarchimedeanAnalysis.supNorm (∑ r', C (b r') * MvPowerSeries.map T (c r') +
      ∑ i, qq i * MvPowerSeries.map T (F.relationsAtZero i) + q0 * (X ⟨0, F.m_pos⟩ - 1)) * ‖b r‖⁻¹ :=
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (mul_nonneg (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) hKpos.le) fun K => by
      rw [coeff_mapCoeff]
      exact (hΛn _).trans (mul_le_mul_of_nonneg_right (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hy K) hKpos.le)
  have h4 := h2.trans h3
  rw [← div_eq_mul_inv, one_le_div hbpos] at h4
  exact h4

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
