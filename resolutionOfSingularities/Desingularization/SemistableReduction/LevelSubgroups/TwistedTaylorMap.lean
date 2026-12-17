import Desingularization.SemistableReduction.LevelSubgroups.TaylorSeriesEmbedding
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.JacobianBaseMatrix
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AnalyticFrames

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [hp : Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : FrameSetting k p η j)

noncomputable def mapCoeffs (h : P →+* P) (hh : ∀ x, ‖h x‖ = ‖x‖) : U.O →+* U.O :=
  RingHom.codRestrict ((MvPowerSeries.map h).comp U.O.toSubring.subtype) U.O fun f => by
    refine (U.O_eq _).2 ?_
    obtain ⟨C₀, hC⟩ := (U.O_eq _).1 f.2
    exact ⟨C₀, fun I => by simp only [RingHom.coe_comp, Function.comp_apply, coeff_map, hh]; exact hC I⟩

lemma coe_mapCoeffs (h : P →+* P) (hh : ∀ x, ‖h x‖ = ‖x‖) (f : U.O) :
    (mapCoeffs U h hh f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = map h (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := rfl

noncomputable def substBounded (σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hσ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism σ) (h0 : ∀ i, constantCoeff (σ i) = 0) :
    U.O →+* U.O :=
  RingHom.codRestrict ((MvPowerSeries.substAlgHom (R := P) (hasSubst_of_constantCoeff_zero h0)).toRingHom.comp
    U.O.toSubring.subtype) U.O fun f => by
    refine (U.O_eq _).2 ?_
    have hA : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 1 σ := fun m => ⟨(hσ.1 m).1, (hσ.1 m).2.le⟩
    have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hA zero_le_one le_rfl ((U.O_eq _).1 f.2)
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst h0] at this
    convert this using 1
    simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      coe_substAlgHom]
    rfl

lemma coe_substBounded (σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hσ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism σ) (h0 : ∀ i, constantCoeff (σ i) = 0) (f : U.O) :
    (substBounded U σ hσ h0 f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = subst σ (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
  simp [substBounded]

noncomputable def twistedTaylor (h : P →+* P) (hh : ∀ x, ‖h x‖ = ‖x‖) (σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hσ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism σ)
    (h0 : ∀ i, constantCoeff (σ i) = 0) : U.K' →+* U.O :=
  (substBounded U σ hσ h0).comp ((mapCoeffs U h hh).comp U.taylor)

variable {U}

lemma coe_twistedTaylor {h : P →+* P} {hh : ∀ x, ‖h x‖ = ‖x‖} {σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {hσ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism σ}
    {h0 : ∀ i, constantCoeff (σ i) = 0} (a : U.K') :
    (twistedTaylor U h hh σ hσ h0 a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = subst σ (map h (U.taylor a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) := by
  simp [twistedTaylor, coe_substBounded, coe_mapCoeffs]

lemma twistedTaylor_baseCoords {h : P →+* P} {hh : ∀ x, ‖h x‖ = ‖x‖} {σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {hσ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism σ}
    {h0 : ∀ i, constantCoeff (σ i) = 0} (i : Fin j) :
    (twistedTaylor U h hh σ hσ h0 (U.u i) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = C (h (U.u i)) + σ i := by
  rw [coe_twistedTaylor, U.taylor_baseCoords, map_add, map_C, map_X, subst_add (hasSubst_of_constantCoeff_zero h0), subst_C,
    subst_X (hasSubst_of_constantCoeff_zero h0)]

lemma twistedTaylor_of_mem_perfectField {h : P →+* P} {hh : ∀ x, ‖h x‖ = ‖x‖} {σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {hσ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism σ}
    {h0 : ∀ i, constantCoeff (σ i) = 0} (c : P) (hc : c ∈ U.P₀) :
    (twistedTaylor U h hh σ hσ h0 ⟨c, U.le₁ hc⟩ : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = C (h c) := by
  rw [coe_twistedTaylor, taylor_of_mem_perfectField U c hc, map_C, subst_C]

lemma apply_seriesEmbedding_taylor {h : P ≃ₐ[k] P} {H : U.OO ≃+* U.OO} {σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hact : U.IsInducedAction h H σ)
    (hh : ∀ x, ‖(h : P →+* P) x‖ = ‖x‖) (a : U.K') :
    H (U.jO (U.taylor a)) = U.jO (twistedTaylor U (h : P →+* P) hh σ hact.2.2.1 hact.2.2.2.1 a) :=
  hact.2.2.2.2 _ _ (coe_twistedTaylor a)

lemma supNorm_twistedTaylor {h : P ≃ₐ[k] P} {H : U.OO ≃+* U.OO} {σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hact : U.IsInducedAction h H σ)
    (hh : ∀ x, ‖(h : P →+* P) x‖ = ‖x‖) (a : U.K') :
    Desingularization.NonarchimedeanAnalysis.supNorm (twistedTaylor U (h : P →+* P) hh σ hact.2.2.1 hact.2.2.2.1 a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = ‖(a : P)‖ := by
  rw [← norm_seriesEmbedding, ← apply_seriesEmbedding_taylor hact hh, hact.1, norm_seriesEmbedding, supNorm_taylor]

end

end Desingularization.SemistableReduction.AnalyticFrames.JacobianBaseMatrix
