import Desingularization.SemistableReduction.ImmediateRadicialExtensions.OrthogonalBasisExtensionality
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.DeckTransformations
open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents

lemma norm_eq_of_norm_sub_lt {Q : Type u} [NormedField Q] [IsUltrametricDist Q] {a b : Q}
    (h : ‖a - b‖ < ‖b‖) : ‖a‖ = ‖b‖ := by
  have e : a = b + (a - b) := by ring
  rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h.ne', max_eq_left h.le]

section
variable {p j : ℕ} [hp : Fact p.Prime] {P : Type u} [NormedField P] [IsUltrametricDist P] [CharP P p]
  [PerfectRing P p] {G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P} (β : Fin j → G.O)
  {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q] [IsAlgClosed Q] [CharP Q p]

theorem exists_deck_of_isolated_point (hFB : Desingularization.NonarchimedeanAnalysis.OrthoPBasisPreservedBySeparableAdjoin.{u} p) (hFZ : Desingularization.NonarchimedeanAnalysis.FiniteSeparableCommonZeros.{u}) (hTay : Desingularization.SemistableReduction.UniversalPolydiscs.ExistsUniqueTaylorMap.{u} p)
    (hj : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian fun m => (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)))
    {ξ : G.E →+* Q} (hξ : ∀ x, ‖ξ x‖ = ‖x‖) {π : G.E} (hπ0 : 0 < ‖π‖) (hπ1 : ‖π‖ < 1)
    {e : Fin j → Q} (he : ∀ m, ‖e m‖ ≤ ‖π‖)
    (hfib : ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum e (map ξ (G.taylor (G.ψ (β m)))) = ξ (G.ψ (β m)))
    (hsep : ∀ e' : Fin j → Q, (∀ m, ‖e' m‖ ≤ ‖π‖) →
      (∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum e' (map ξ (G.taylor (G.ψ (β m)))) = ξ (G.ψ (β m))) →
      (∀ m, ‖e' m - e m‖ < ‖π‖) → e' = e) :
    ∃ ε : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q, Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.IsIntegralConstantCoeffLtOne ε ∧ (∀ m, constantCoeff (ε m) = e m) ∧
      (∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp ε (map ξ (G.taylor (G.ψ (β m)))) = map ξ (G.taylor (G.ψ (β m)))) ∧
      ∀ m, Desingularization.NonarchimedeanAnalysis.supNorm (ε m - X m) ≤ ‖π‖ := by
  have hE : CharP G.E p := Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.charP_field (G := G)
  have ha : ∀ m, ‖e m‖ < 1 := fun m => (he m).trans_lt hπ1
  set T : G.E →+* Q := Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.taylorPointHom G.norm_coeff_taylor_le hξ ha with hTdef
  have hTapp : ∀ x, T x = Desingularization.NonarchimedeanAnalysis.evalTsum e (map ξ (G.taylor x)) := fun x => rfl
  have hTu : ∀ m, T (G.ψ (G.u m)) = ξ (G.ψ (G.u m)) + e m := fun m =>
    Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.taylorPointHom_apply_of_taylor_eq G.norm_coeff_taylor_le hξ ha (fun m => G.taylor_coordinate m) m
  have hTsub : ∀ x, ‖T x - ξ x‖ ≤ ‖π‖ * ‖x‖ := fun x =>
    Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.norm_taylorPointHom_sub_le G.norm_coeff_taylor_le hξ ha G.constantCoeff_taylor (norm_nonneg _) hπ1.le he x
  have hTiso : ∀ x, ‖T x‖ = ‖x‖ := fun x => by
    by_cases hx : x = 0
    · simp [hx]
    · rw [← hξ x]
      refine norm_eq_of_norm_sub_lt ((hTsub x).trans_lt ?_)
      rw [hξ]
      exact mul_lt_of_lt_one_left (norm_pos_iff.2 hx) hπ1
  have hβT : ∀ i, T (G.ψ (β i)) = ξ (G.ψ (β i)) := fun i => by rw [hTapp]; exact hfib i
  have hr : ∀ m, ‖T (G.ψ (G.u m)) - ξ (G.ψ (G.u m))‖ ≤ ‖π‖ := fun m => by
    rw [hTu]; simpa using he m
  obtain ⟨hTL, hcl, hopb⟩ := Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.isClosed_and_isOrthonormalPBasis_subfieldAdjoin β hFB hFZ hj hξ hTiso (norm_nonneg _) hπ1 hTsub hβT π hπ0 hπ1
    hr (by
      intro hTL σ hσ hσA hbd m
      set T' : G.E →+* Q := σ.comp (T.codRestrict (Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.subfieldAdjoin ξ (Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.scaledDifference ξ T π)) hTL) with hT'def
      have hT'x : ∀ x, T' x = σ ⟨T x, hTL x⟩ := fun x => rfl
      have hσξ : ∀ x, σ ⟨ξ x, Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.apply_mem_subfieldAdjoin ξ T π x⟩ = ξ x := hσA
      have hT'sub : ∀ x, ‖T' x - ξ x‖ ≤ ‖π‖ * ‖x‖ := fun x => by
        rw [hT'x, ← hσξ x, ← map_sub, hσ]
        exact hTsub x
      have hT'le : ∀ x, ‖T' x‖ ≤ ‖x‖ := fun x => by rw [hT'x, hσ]; exact (hTiso x).le
      obtain ⟨ha', hT'eq⟩ := Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.exists_eq_taylorPointHom G.norm_coeff_taylor_le hξ G.constantCoeff_taylor G.opb (fun m => G.taylor_coordinate m) T' hT'le
        (norm_nonneg _) hπ1 hT'sub
      set e' : Fin j → Q := fun m => T' (G.ψ (G.u m)) - ξ (G.ψ (G.u m)) with he'def
      have he'v : ∀ m, e' m = σ ⟨T (G.ψ (G.u m)), hTL _⟩ - ξ (G.ψ (G.u m)) := fun m => rfl
      have hfib' : ∀ i, Desingularization.NonarchimedeanAnalysis.evalTsum e' (map ξ (G.taylor (G.ψ (β i)))) = ξ (G.ψ (β i)) := fun i => by
        have h1 : T' (G.ψ (β i)) = Desingularization.NonarchimedeanAnalysis.evalTsum e' (map ξ (G.taylor (G.ψ (β i)))) := by
          rw [hT'eq]; rfl
        rw [← h1, hT'x]
        have : (⟨T (G.ψ (β i)), hTL _⟩ : Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.subfieldAdjoin ξ (Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.scaledDifference ξ T π)) = ⟨ξ (G.ψ (β i)), Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.apply_mem_subfieldAdjoin ξ T π _⟩ :=
          Subtype.ext (hβT i)
        rw [this, hσξ]
      have hdiff : ∀ m, e' m - e m = σ ⟨T (G.ψ (G.u m)), hTL _⟩ - T (G.ψ (G.u m)) := fun m => by
        rw [he'v]; linear_combination hTu m
      have hnorm : ∀ m, ‖e' m‖ ≤ ‖π‖ := fun m => by
        rw [he'v, ← hσξ, ← map_sub, hσ]
        show ‖T (G.ψ (G.u m)) - ξ (G.ψ (G.u m))‖ ≤ ‖π‖
        exact hr m
      have := hsep e' hnorm hfib' (fun m => by rw [hdiff]; exact hbd m)
      have h3 : e' m - e m = 0 := sub_eq_zero.2 (congrFun this m)
      rw [hdiff] at h3
      exact sub_eq_zero.1 h3)
  set H := Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.subfieldAdjoin ξ (Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.scaledDifference ξ T π) with hHdef
  have hEH : ∀ x, ξ x ∈ H := fun x => Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.apply_mem_subfieldAdjoin ξ T π x
  have : CharP H p := charP_of_injective_ringHom (f := ξ.codRestrict H hEH) (RingHom.injective _) p
  have : CompleteSpace H := hcl.completeSpace_coe
  have hnc : ∀ x : H, ‖(x : Q)‖ = ‖x‖ := fun x => rfl
  set uH : Fin j → H := fun m => ⟨ξ (G.ψ (G.u m)), Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.apply_mem_subfieldAdjoin ξ T π _⟩ with huH
  obtain ⟨TH, hTH, -⟩ := hTay H (Fin j) uH hopb
  set eH : Fin j → H := fun m => ⟨T (G.ψ (G.u m)), hTL _⟩ - uH m with heH
  have heHv : ∀ m, (eH m : Q) = e m := fun m => by
    show T (G.ψ (G.u m)) - ξ (G.ψ (G.u m)) = e m
    rw [hTu]; ring
  set ε : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q := fun m => X m + map H.subtype (TH (eH m)) with hεdef
  have hcoeffT : ∀ m I, ‖coeff I (map H.subtype (TH (eH m)))‖ ≤ ‖π‖ := fun m I => by
    rw [coeff_map]
    exact (hTH.le (eH m) I).trans (by rw [← hnc, heHv]; exact he m)
  have hεc : ∀ m, constantCoeff (ε m) = e m := fun m => by
    simp only [hεdef, map_add, constantCoeff_X, zero_add, constantCoeff_map, hTH.const]
    exact heHv m
  have hε1 : Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.IsIntegralConstantCoeffLtOne ε := fun m => ⟨fun I => by
      simp only [hεdef, map_add]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · rw [coeff_X]; split_ifs <;> simp
      · exact (hcoeffT m I).trans hπ1.le,
    by rw [hεc]; exact ha m⟩
  have hεd : ∀ m, Desingularization.NonarchimedeanAnalysis.supNorm (ε m - X m) ≤ ‖π‖ := fun m => by
    have : ε m - X m = map H.subtype (TH (eH m)) := by simp [hεdef]
    rw [this]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (norm_nonneg _) (hcoeffT m)
  obtain ⟨ρ', h0, h1, hAdm, -⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.exists_isAdmissibleSubst_radius_lt_one hε1 (a := 0) (fun m => by simp)
  set bm : G.E →+* Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) Q :=
    ((MvPowerSeries.map ξ).comp G.taylor).codRestrict (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) Q) (fun x => Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.hasBoundedCoeffs_map G.norm_coeff_taylor_le hξ x) with hbm
  set B : G.E →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q := (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.substAlgHom hAdm h0 h1).toRingHom.comp bm with hBdef
  have hB : ∀ x, B x = Desingularization.NonarchimedeanAnalysis.Polydisc.comp ε (map ξ (G.taylor x)) := fun x => rfl
  set A : G.E →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q := (MvPowerSeries.map H.subtype).comp (TH.comp (T.codRestrict H hTL)) with hAdef
  have hA : ∀ x, A x = map H.subtype (TH ⟨T x, hTL x⟩) := fun x => rfl
  set A2 : G.E →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q := (MvPowerSeries.map H.subtype).comp (TH.comp (ξ.codRestrict H hEH)) with hA2def
  have hA2 : ∀ x, A2 x = map H.subtype (TH ⟨ξ x, hEH x⟩) := fun x => rfl
  set B2 : G.E →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q := (MvPowerSeries.map ξ).comp G.taylor with hB2def
  have hAB2 : A2 = B2 := by
    refine ringHom_ext_of_eq_on_orthoBasis G.opb A2 B2 (fun m => ?_) (fun x => ?_)
    · rw [hA2]
      have : (⟨ξ (G.ψ (G.u m)), hEH _⟩ : H) = uH m := rfl
      rw [this, hTH.gen]
      (simp [hB2def, G.taylor_coordinate, map_add, map_C, map_X]) <;> rfl
    · rw [hA2, constantCoeff_map, hTH.const]
      simp [hB2def, constantCoeff_map, G.constantCoeff_taylor]
  have hAB : A = B := by
    refine ringHom_ext_of_eq_on_orthoBasis G.opb A B (fun m => ?_) (fun x => ?_)
    · rw [hA, hB]
      have : (⟨T (G.ψ (G.u m)), hTL _⟩ : H) = uH m + eH m := by
        rw [heH]; ring
      rw [this, map_add, hTH.gen, G.taylor_coordinate]
      simp only [map_add, MvPowerSeries.map_C, MvPowerSeries.map_X]
      rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_add hAdm h0 h1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X, add_assoc]
      rfl
    · rw [hA, hB, constantCoeff_map, hTH.const, Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.constantCoeff_comp hε1 (Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.hasBoundedCoeffs_map G.norm_coeff_taylor_le hξ x)]
      have : (fun m => constantCoeff (ε m)) = e := funext hεc
      rw [this]; rfl
  refine ⟨ε, hε1, hεc, fun m => ?_, hεd⟩
  rw [← hB, ← hAB, hA]
  have : (⟨T (G.ψ (β m)), hTL _⟩ : H) = ⟨ξ (G.ψ (β m)), hEH _⟩ := Subtype.ext (hβT m)
  rw [this, ← hA2, hAB2]
  rfl

end
end Desingularization.SemistableReduction.AlgClosedValuedFields.DeckTransformations
