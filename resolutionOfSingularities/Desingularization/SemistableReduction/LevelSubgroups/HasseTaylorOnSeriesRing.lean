import Desingularization.SemistableReduction.LevelSubgroups.FlowOnAlgebra
universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.HasseTaylorFlow
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : FrameSetting k p η j) (B : FormalGaFlow U)

noncomputable def taylorSeries : U.K' →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := (U.O.val : U.O →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P).comp U.taylor

noncomputable def flowOfCoordinates (i : Fin j) : PowerSeries (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :=
  PowerSeries.map (taylorSeries U) (flowOnBaseField U B (U.u i))

lemma coeff_zero_flowOfCoordinates (i : Fin j) : PowerSeries.coeff 0 (flowOfCoordinates U B i) =
    MvPowerSeries.C ((U.u i : U.K') : P) + MvPowerSeries.X i := by
  rw [flowOfCoordinates, PowerSeries.coeff_map, coeff_zero_flowOnBaseField]; exact U.taylor_baseCoords i

lemma norm_baseCoords_le_one (i : Fin j) : ‖((U.u i : U.K') : P)‖ ≤ 1 :=
  (U.opb.2 0 (fun _ => ⟨0, (Fact.out : p.Prime).pos⟩)).2 i

lemma norm_coeff_flow_baseCoords_lt_one (i : Fin j) (n : ℕ) (hn : 0 < n) :
    ‖PowerSeries.coeff n (B.ψ (ofBaseFieldHom U (U.u i)))‖ < 1 := by
  by_cases h : ofBaseFieldHom U (U.u i) = 0
  · rw [h, map_zero, map_zero, norm_zero]; exact zero_lt_one
  · exact lt_of_lt_of_le ((B.base _ (U.u i).2 n hn).2 h) (norm_baseCoords_le_one U i)

lemma norm_coeff_flowOfCoordinates_le (i : Fin j) (n : ℕ) (I : Fin j →₀ ℕ) :
    ‖MvPowerSeries.coeff I (PowerSeries.coeff n (flowOfCoordinates U B i))‖ ≤
      ‖PowerSeries.coeff n (B.ψ (ofBaseFieldHom U (U.u i)))‖ := by
  rw [flowOfCoordinates, PowerSeries.coeff_map, ← coe_coeff_flowOnBaseField]
  exact U.norm_coeff_taylor_le _ I

lemma norm_coeff_flowOfCoordinates_le_one (i : Fin j) (n : ℕ) (I : Fin j →₀ ℕ) (_ : 0 < n) :
    ‖MvPowerSeries.coeff I (PowerSeries.coeff n (flowOfCoordinates U B i))‖ ≤ 1 :=
  (norm_coeff_flowOfCoordinates_le U B i n I).trans (((B.mem _ n).2).trans (norm_baseCoords_le_one U i))

lemma exists_lt_one_norm_coeff_flowOfCoordinates_le (N : ℕ) : ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ i n I, 0 < n → n ≤ N →
    ‖MvPowerSeries.coeff I (PowerSeries.coeff n (flowOfCoordinates U B i))‖ ≤ ρ := by
  classical
  let s : Finset (Fin j × ℕ) := Finset.univ ×ˢ Finset.Icc 1 N
  let F : Fin j × ℕ → NNReal := fun x => ‖PowerSeries.coeff x.2 (B.ψ (ofBaseFieldHom U (U.u x.1)))‖₊
  refine ⟨(s.sup F : NNReal), NNReal.coe_nonneg _, ?_, ?_⟩
  · have : s.sup F < 1 := by
      rw [Finset.sup_lt_iff (by simp)]
      intro x hx
      have hx2 : 0 < x.2 := by simp [s] at hx; omega
      have := norm_coeff_flow_baseCoords_lt_one U B x.1 x.2 hx2
      rw [← NNReal.coe_lt_coe]; simpa [F] using this
    exact_mod_cast this
  · intro i n I hn hN
    refine (norm_coeff_flowOfCoordinates_le U B i n I).trans ?_
    have hmem : (i, n) ∈ s := by simp [s]; omega
    have := Finset.le_sup (f := F) hmem
    rw [← NNReal.coe_le_coe] at this
    simpa [F] using this

noncomputable def hasseTaylorAtCenter : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →+* PowerSeries (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :=
  hasseTaylor (flowOfCoordinates U B) (fun i => ((U.u i : U.K') : P)) (coeff_zero_flowOfCoordinates U B)

lemma norm_coeff_hasseTaylorAtCenter_le (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) {C : ℝ} (hC : 0 ≤ C) (hf : ∀ d, ‖MvPowerSeries.coeff d f‖ ≤ C)
    (n : ℕ) (I : Fin j →₀ ℕ) : ‖MvPowerSeries.coeff I (PowerSeries.coeff n (hasseTaylorAtCenter U B f))‖ ≤ C :=
  (norm_coeff_hasseTaylor_le (flowOfCoordinates U B) _ (coeff_zero_flowOfCoordinates U B) (norm_coeff_flowOfCoordinates_le_one U B) zero_le_one le_rfl (N := 0)
    (fun _ _ _ h1 h2 => absurd h2 (by omega)) hC hf n I).1

lemma exists_norm_coeff_hasseTaylorAtCenter_lt_one (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) (n : ℕ) (hn : 0 < n) :
    ∃ ρ : ℝ, ρ < 1 ∧ ∀ I, ‖MvPowerSeries.coeff I (PowerSeries.coeff n (hasseTaylorAtCenter U B f))‖ ≤ ρ := by
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := exists_lt_one_norm_coeff_flowOfCoordinates_le U B n
  refine ⟨1 * ρ, by linarith, fun I => ?_⟩
  exact (norm_coeff_hasseTaylor_le (flowOfCoordinates U B) _ (coeff_zero_flowOfCoordinates U B) (norm_coeff_flowOfCoordinates_le_one U B) hρ0 hρ1.le hρ zero_le_one hf n I).2 hn le_rfl

lemma isBdd_coeff_hasseTaylorAtCenter (f : U.O) (n : ℕ) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (PowerSeries.coeff n (hasseTaylorAtCenter U B (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))) := by
  obtain ⟨C, hC⟩ := isBdd_coe_boundedSeries U f
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  exact ⟨C, fun I => norm_coeff_hasseTaylorAtCenter_le U B _ hC0 hC n I⟩

noncomputable def hasseTaylorOnSeriesRing : U.O →+* PowerSeries U.O :=
  powerSeriesCodRestrict (U.O.val : U.O →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (fun _ _ h => Subtype.ext h) ((hasseTaylorAtCenter U B).comp U.O.val)
    (fun f n => ⟨PowerSeries.coeff n (hasseTaylorAtCenter U B (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)), (U.O_eq _).2 (isBdd_coeff_hasseTaylorAtCenter U B f n)⟩)
    (fun _ _ => rfl)

lemma coe_coeff_hasseTaylorOnSeriesRing (f : U.O) (n : ℕ) :
    ((PowerSeries.coeff n (hasseTaylorOnSeriesRing U B f) : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = PowerSeries.coeff n (hasseTaylorAtCenter U B f) := by
  unfold hasseTaylorOnSeriesRing powerSeriesCodRestrict
  simp only [RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, PowerSeries.coeff_mk]

lemma map_hasseTaylorOnSeriesRing (f : U.O) :
    PowerSeries.map (U.O.val : U.O →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hasseTaylorOnSeriesRing U B f) = hasseTaylorAtCenter U B f := by
  ext n : 1; rw [PowerSeries.coeff_map]; exact coe_coeff_hasseTaylorOnSeriesRing U B f n

lemma coeff_zero_hasseTaylorOnSeriesRing (f : U.O) : PowerSeries.coeff 0 (hasseTaylorOnSeriesRing U B f) = f :=
  Subtype.ext (by rw [coe_coeff_hasseTaylorOnSeriesRing]; exact coeff_zero_hasseTaylor _ _ _ _)

lemma hasseTaylorOnSeriesRing_algebraMap (a : P) :
    hasseTaylorOnSeriesRing U B (algebraMap P U.O a) = PowerSeries.C (algebraMap P U.O a) := by
  apply eq_of_map_eq_of_injective (U.O.val : U.O →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (fun _ _ h => Subtype.ext h)
  rw [map_hasseTaylorOnSeriesRing, PowerSeries.map_C]
  change hasseTaylorAtCenter U B ((algebraMap P U.O a : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = _
  rw [coe_algebraMap_boundedSeries]; exact hasseTaylor_C _ _ _ a

lemma supN_coeff_hasseTaylorOnSeriesRing_lt_one (f : U.O) (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (n : ℕ) (hn : 0 < n) :
    Desingularization.NonarchimedeanAnalysis.supNorm ((PowerSeries.coeff n (hasseTaylorOnSeriesRing U B f) : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) < 1 := by
  obtain ⟨ρ, hρ1, hρ⟩ := exists_norm_coeff_hasseTaylorAtCenter_lt_one U B _ hf n hn
  rw [coe_coeff_hasseTaylorOnSeriesRing]
  have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans (hρ 0)
  exact lt_of_le_of_lt (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le hρ0 hρ) hρ1

lemma hasseTaylorOnSeriesRing_comp_taylor : (hasseTaylorOnSeriesRing U B).comp U.taylor = (PowerSeries.map U.taylor).comp (flowOnBaseField U B) := by
  have := charP_powerSeries_boundedSeries U
  refine ringHom_ext_of_constantCoeff_eq_of_pBasis p (R := U.O) U.u U.opb.1 _ _ (fun y => ?_) (fun i => ?_)
  · simp only [RingHom.comp_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      coeff_zero_hasseTaylorOnSeriesRing, PowerSeries.coeff_map, coeff_zero_flowOnBaseField]
  · apply eq_of_map_eq_of_injective (U.O.val : U.O →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (fun _ _ h => Subtype.ext h)
    rw [RingHom.comp_apply, RingHom.comp_apply, map_hasseTaylorOnSeriesRing]
    have e : ∀ F : PowerSeries U.K', PowerSeries.map (U.O.val : U.O →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
        (PowerSeries.map U.taylor F) = PowerSeries.map (taylorSeries U) F := by
      intro F; ext n : 1; simp [taylorSeries]
    rw [e, show ((U.taylor (U.u i) : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = _ from U.taylor_baseCoords i]
    exact hasseTaylor_C_add_X _ _ _ i

end

end Desingularization.SemistableReduction.AnalyticFrames.HasseTaylorFlow
