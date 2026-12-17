import Desingularization.SemistableReduction.LevelSubgroups.IntertwiningContractiveHoms
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.ContractiveEvaluation
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : FrameSetting k p η j)

lemma supN_le_one_of_isInt {c : U.O} (hc : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) : Desingularization.NonarchimedeanAnalysis.supNorm (c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ≤ 1 :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one hc

theorem exists_isBoundedCloseToInclusion_transport [CompleteSpace P] (hUU : Desingularization.SemistableReduction.UniversalPolydiscs.TaylorMapUniquenessDisplacement.{u} p) (h : P ≃ₐ[k] P) (H : U.OO ≃+* U.OO)
    (σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hiso : IsIsometryFixing (η.fieldRange : Set P) h) (hact : U.IsInducedAction h H σ)
    (x : U.AA →+* P) (hx : IsBoundedCloseToInclusion U.K' U.AA x) :
    ∃ x' : U.AA →+* P, IsBoundedCloseToInclusion U.K' U.AA x' ∧
      (∀ g, x' ⟨η g, U.hL g⟩ = h (x ⟨η g, U.hL g⟩)) ∧
      ∀ (y : U.AA) (s : ℕ) (c : Fin s → U.O) (m : Fin s → U.AA),
        (∀ i, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (c i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ∧ ‖(m i : P)‖ ≤ 1) →
        ‖H (U.jA y) - ∑ i, U.jO (c i) * U.jA (m i)‖ < 1 →
        ‖h (x y) - ∑ i, constantCoeff (c i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) * x' (m i)‖ < 1 := by
  obtain ⟨Φ, EV, hΦ1, -, hΦH, -, hEVA, hψ⟩ := exists_contractive_homs_intertwining U hUU h H σ hiso hact x hx
  obtain ⟨r, hr0, hr1, hr⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le (a := fun l : Fin j =>
    (Φ.comp U.jO) ⟨X l, (U.O_eq _).2 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X l)⟩) (fun l => norm_map_X_lt_one_of_map_algebraMap U.O_eq hψ.2 l)
  have hx'1 : ∀ y : U.AA, ‖Φ (U.jA y)‖ ≤ ‖(y : P)‖ := fun y => (hΦ1 _).trans (norm_affinoidEmbedding U y).le
  refine ⟨Φ.comp U.jA, ⟨hx'1, r, hr1, fun y hy => ?_⟩, fun g => ?_, ?_⟩
  · have hy' : y = inclAffine U ⟨y, hy⟩ := Subtype.ext rfl
    simp only [RingHom.comp_apply]
    rw [hy', affinoidEmbedding_inclAffine]
    have h1 := norm_map_sub_constantCoeff_le U.O_eq hψ hr0 hr (U.taylor ⟨y, hy⟩)
    rw [U.constantCoeff_taylor, supN_taylor] at h1
    exact h1
  · simp only [RingHom.comp_apply]
    rw [← hact.2.1 g, hΦH, hEVA]
  · intro y s c m hcm hlt
    have eq : h (x y) - ∑ i, constantCoeff (c i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) * (Φ.comp U.jA) (m i) =
        Φ (H (U.jA y) - ∑ i, U.jO (c i) * U.jA (m i)) +
          ∑ i, (Φ (U.jO (c i)) - constantCoeff (c i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) * Φ (U.jA (m i)) := by
      rw [map_sub, hΦH, hEVA, map_sum]
      simp only [map_mul, sub_mul, Finset.sum_sub_distrib, RingHom.comp_apply]
      ring
    rw [eq]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt
      (lt_of_le_of_lt (hΦ1 _) hlt) (lt_of_le_of_lt ?_ hr1))
    refine norm_sum_le_of_forall_le _ _ hr0 fun i _ => ?_
    rw [norm_mul]
    have h1 := norm_map_sub_constantCoeff_le U.O_eq hψ hr0 hr (c i)
    simp only [RingHom.comp_apply] at h1
    calc _ ≤ (r * Desingularization.NonarchimedeanAnalysis.supNorm (c i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) * 1 :=
          mul_le_mul h1 ((hx'1 _).trans (hcm i).2) (norm_nonneg _)
            (mul_nonneg hr0 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _))
      _ ≤ r * 1 * 1 := by
          gcongr
          exact supN_le_one_of_isInt U (hcm i).1
      _ = r := by ring

theorem norm_sub_sum_constantCoeff_lt_one_of_isInducedAction [CompleteSpace P] (hUU : Desingularization.SemistableReduction.UniversalPolydiscs.TaylorMapUniquenessDisplacement.{u} p) (h : P ≃ₐ[k] P) (H : U.OO ≃+* U.OO)
    (σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hiso : IsIsometryFixing (η.fieldRange : Set P) h) (hact : U.IsInducedAction h H σ) :
    ∀ (y : U.AA) (s : ℕ) (c : Fin s → U.O) (m : Fin s → U.AA),
      (∀ i, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (c i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ∧ ‖(m i : P)‖ ≤ 1) →
      ‖H (U.jA y) - ∑ i, U.jO (c i) * U.jA (m i)‖ < 1 →
      ‖h y - ∑ i, constantCoeff (c i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) * m i‖ < 1 := by
  have hx : IsBoundedCloseToInclusion U.K' U.AA U.AA.subtype :=
    ⟨fun y => le_rfl, 0, zero_lt_one, fun y _ => by simp⟩
  obtain ⟨Φ, EV, hΦ1, hEV1, hΦH, hEVO, hEVA, hψ⟩ := exists_contractive_homs_intertwining U hUU h H σ hiso hact _ hx
  have hEV0 : ∀ c : U.O, EV (U.jO c) = constantCoeff (c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
    have hEVc : IsContractive (O := U.O) (EV.comp U.jO) :=
      ⟨fun f => (hEV1 _).trans (norm_seriesEmbedding U f).le, fun b => by
        simp only [RingHom.comp_apply]
        rw [hEVO, Subalgebra.coe_algebraMap, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.algebraMap_mvPowerSeries_eq_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C]⟩
    intro c
    have := norm_map_sub_constantCoeff_le U.O_eq hEVc le_rfl (fun l => by
      simp only [RingHom.comp_apply]; rw [hEVO]; simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X, inclAffine]) c
    rw [zero_mul] at this
    exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
  have hσO : ∀ i, σ i ∈ U.O := fun i => (U.O_eq _).2 ⟨1, (hact.2.2.1.1 i).1⟩
  have hH : ∀ i, H (U.jO ⟨X i, (U.O_eq _).2 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X i)⟩) = U.jO ⟨σ i, hσO i⟩ := fun i =>
    hact.2.2.2.2 _ _ (by
      show σ i = subst σ (map (h : P →+* P) (X i))
      rw [map_X, subst_X (hasSubst_of_constantCoeff_zero hact.2.2.2.1)])
  have hz : ∀ i, (Φ.comp U.jO) ⟨σ i, hσO i⟩ = 0 := fun i => by
    simp only [RingHom.comp_apply]
    rw [← hH i, hΦH, hEV0]
    simp
  have hX0 := map_X_eq_zero_of_map_eq_zero U.O_eq hψ σ (fun i => (hact.2.2.1.1 i).1) hact.2.2.2.1 hact.2.2.1.2 hσO hz
  have hΦ0 : ∀ c : U.O, Φ (U.jO c) = constantCoeff (c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
    intro c
    have := norm_map_sub_constantCoeff_le U.O_eq hψ le_rfl (fun l => by rw [hX0 l, norm_zero]) c
    rw [zero_mul] at this
    exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
  have hEVη : ∀ g, EV (U.jA ⟨η g, U.hL g⟩) = η g := fun g => hEVA _
  have hΦη : ∀ g, Φ (U.jA ⟨η g, U.hL g⟩) = η g := fun g => by
    rw [← hact.2.1 g, hΦH, hEVη]
    exact hiso.2 _ ⟨g, rfl⟩
  have hΦEV : ∀ f, Φ f = EV f := by
    intro f
    by_contra hne
    have hpos : 0 < ‖Φ f - EV f‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    obtain ⟨s, c, g, hfs⟩ := U.dense f _ hpos
    set S := ∑ i, U.jO (c i) * U.jA ⟨η (g i), U.hL _⟩
    have hS : Φ S = EV S := by simp only [S, map_sum, map_mul, hΦ0, hEV0, hΦη, hEVη]
    have e1 : Φ f - EV f = Φ (f - S) + -EV (f - S) := by rw [map_sub, map_sub, hS]; ring
    have hle : ‖Φ f - EV f‖ ≤ ‖f - S‖ := by
      rw [e1]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans
        (max_le (hΦ1 _) (by rw [norm_neg]; exact hEV1 _))
    linarith
  intro y s c m hcm hlt
  have eq : h y - ∑ i, constantCoeff (c i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) * m i =
      Φ (H (U.jA y) - ∑ i, U.jO (c i) * U.jA (m i)) := by
    rw [map_sub, hΦH, hEVA, map_sum]
    simp only [map_mul, hΦEV, hEV0, hEVA]
    rfl
  rw [eq]
  exact lt_of_le_of_lt (hΦ1 _) hlt

end

end Desingularization.SemistableReduction.AnalyticFrames.ContractiveEvaluation
