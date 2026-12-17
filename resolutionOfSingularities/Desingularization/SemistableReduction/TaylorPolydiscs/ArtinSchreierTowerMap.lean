import Desingularization.SemistableReduction.TaylorPolydiscs.ArtinSchreierTowerProperties
open scoped NNReal Topology
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Filter

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.ArtinSchreierTower

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {p : ℕ}
  [hp : Fact p.Prime]

lemma comp_comp_artinSchreierSubst_eq_subst_subst {w v : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hw : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 w) (a : Fin j) {π : P} (hπ : ‖π‖ ≤ 1) :
    (fun m => (subst w (subst (artinSchreierSubst p a π) (v m) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) =
      fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp w (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (artinSchreierSubst p a π) (v m)) := by
  funext m
  rw [subst_eq_comp (admissible_zero_artinSchreierSubst p hp.out.one_lt.le a hπ), subst_eq_comp hw]

lemma isAdmissible_of_isArtinSchreierTower {r : ℕ} {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (h : IsArtinSchreierTower p r w) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 w := by
  induction h with
  | base v hv => exact isAdmissible_of_isAutFixingOrigin hv
  | step r w a π v hw hπ0 hπ1 hv ih =>
    rw [comp_comp_artinSchreierSubst_eq_subst_subst ih a hπ1.le]
    exact isAdmissible_comp ih (isAdmissible_comp (admissible_zero_artinSchreierSubst p hp.out.one_lt.le a hπ1.le) (isAdmissible_of_isAutFixingOrigin hv))

omit hp in
lemma isAutFixingOrigin_subst {v v' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hv : IsAutFixingOrigin v) (hv' : IsAutFixingOrigin v') :
    IsAutFixingOrigin fun m => (subst v (v' m) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
  have hV := isAdmissible_of_isAutFixingOrigin hv
  have hV' := isAdmissible_of_isAutFixingOrigin hv'
  have e : (fun m => (subst v (v' m) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) = fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp v (v' m) := by
    funext m; rw [subst_eq_comp hV]
  rw [e]
  have hc := isAdmissible_comp hV hV'
  refine ⟨⟨fun m => ⟨(hc m).1, by rw [constantCoeff_eq_zero_of_admissible_zero hc m, norm_zero]; exact zero_lt_one⟩, ?_⟩,
    constantCoeff_eq_zero_of_admissible_zero hc⟩
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.jacobian_comp hV hV' le_rfl zero_lt_one, map_mul,
    constantCoeff_comp hV (isBounded_of_isConstantNorm (isConstantNorm_jacobian_of_isAut hv'.1)), norm_mul, hv'.1.2, hv.1.2, one_mul]

theorem isArtinSchreierTower_subst {r r' : ℕ} {w w' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hw : IsArtinSchreierTower p r w)
    (hw' : IsArtinSchreierTower p r' w') : IsArtinSchreierTower p (r + r') fun m => (subst w (w' m) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
  have hwA := isAdmissible_of_isArtinSchreierTower hw
  induction hw' with
  | base v' hv' =>
    show IsArtinSchreierTower p r _
    cases hw with
    | base v hv => exact IsArtinSchreierTower.base _ (isAutFixingOrigin_subst hv hv')
    | step r0 w0 a π v hw0 hπ0 hπ1 hv =>
      have hw0A := isAdmissible_of_isArtinSchreierTower hw0
      have hA := admissible_zero_artinSchreierSubst p hp.out.one_lt.le a hπ1.le
      have hV := isAdmissible_of_isAutFixingOrigin hv
      have e : (fun m => (subst (fun m => (subst w0 (subst (artinSchreierSubst p a π) (v m) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))
          (v' m) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) = fun m => (subst w0 (subst (artinSchreierSubst p a π)
            (subst v (v' m) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
        rw [comp_comp_artinSchreierSubst_eq_subst_subst hw0A a hπ1.le]
        funext m
        have hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (v' m) := IsIntegral.isBounded (hv'.1.1 m).1
        rw [subst_eq_comp (isAdmissible_comp hw0A (isAdmissible_comp hA hV)), subst_eq_comp hV, subst_eq_comp hA,
          subst_eq_comp hw0A, comp_comp hw0A (isAdmissible_comp hA hV) hb, comp_comp hA hV hb]
      rw [e]
      exact IsArtinSchreierTower.step r0 w0 a π _ hw0 hπ0 hπ1 (isAutFixingOrigin_subst hv hv')
  | step r'' w'' a π v hw'' hπ0 hπ1 hv ih =>
    have hA := admissible_zero_artinSchreierSubst p hp.out.one_lt.le a hπ1.le
    have hV := isAdmissible_of_isAutFixingOrigin hv
    have hw''A := isAdmissible_of_isArtinSchreierTower hw''
    have e : (fun m => (subst w (subst w'' (subst (artinSchreierSubst p a π) (v m) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) =
        fun m => (subst (fun m => (subst w (w'' m) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (subst (artinSchreierSubst p a π) (v m) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
      funext m
      have hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (artinSchreierSubst p a π) (v m)) :=
        Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hA le_rfl zero_le_one (IsIntegral.isBounded (hv.1.1 m).1)
      have e2 : (fun m => (subst w (w'' m) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) = fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp w (w'' m) := by
        funext m; rw [subst_eq_comp hwA]
      rw [e2, subst_eq_comp (isAdmissible_comp hwA hw''A), subst_eq_comp hA, subst_eq_comp hw''A, subst_eq_comp hwA,
        comp_comp hwA hw''A hb]
    rw [e]
    exact IsArtinSchreierTower.step (r + r'') _ a π v ih hπ0 hπ1 hv

end

section
variable {j : ℕ} {P Q : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  [NormedField Q] {p : ℕ} [hp : Fact p.Prime]

omit [IsUltrametricDist P] [CompleteSpace P] in
lemma map_pderiv (i : P →+* Q) (b : Fin j) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : map i (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b f) = Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (map i f) := by
  ext K; simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_formalPartialDeriv, coeff_map, map_mul, map_natCast]

omit [IsUltrametricDist P] [CompleteSpace P] in
lemma map_jacobian (i : P →+* Q) (v : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    map i (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian v) = Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian fun m => map i (v m) := by
  unfold Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian
  rw [RingHom.map_det]
  congr 1
  ext a b
  simp [RingHom.mapMatrix_apply, map_pderiv]

omit [IsUltrametricDist P] [CompleteSpace P] hp in
lemma isAutFixingOrigin_map {i : P →+* Q} (hi : IsIsometric i) {v : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hv : IsAutFixingOrigin v) :
    IsAutFixingOrigin fun m => map i (v m) := by
  refine ⟨⟨fun m => ⟨fun I => ?_, ?_⟩, ?_⟩, fun m => ?_⟩
  · rw [coeff_map, hi]; exact (hv.1.1 m).1 I
  · rw [constantCoeff_map, hi]; exact (hv.1.1 m).2
  · rw [← map_jacobian, constantCoeff_map, hi]; exact hv.1.2
  · rw [constantCoeff_map, hv.2 m, map_zero]

omit [IsUltrametricDist P] [CompleteSpace P] hp in
lemma map_artinSchreierSubst (i : P →+* Q) (a m : Fin j) (π : P) : map i (artinSchreierSubst p a π m) = artinSchreierSubst p a (i π) m := by
  by_cases h : m = a
  · subst h; simp [artinSchreierSubst, map_sub, map_pow, map_mul, map_C]
  · simp [artinSchreierSubst, h]

theorem isArtinSchreierTower_map {i : P →+* Q} (hi : IsIsometric i) {r : ℕ} {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (h : IsArtinSchreierTower p r w) :
    IsArtinSchreierTower p r fun m => map i (w m) := by
  induction h with
  | base v hv => exact IsArtinSchreierTower.base _ (isAutFixingOrigin_map hi hv)
  | step r w a π v hw hπ0 hπ1 hv ih =>
    have hwA := isAdmissible_of_isArtinSchreierTower hw
    have hA := admissible_zero_artinSchreierSubst p hp.out.one_lt.le a hπ1.le
    have e : (fun m => map i (subst w (subst (artinSchreierSubst p a π) (v m) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) =
        fun m => (subst (fun m => map i (w m)) (subst (artinSchreierSubst p a (i π)) (map i (v m)) : MvPowerSeries (Fin j) Q) : MvPowerSeries (Fin j) Q) := by
      funext m
      rw [map_subst (hasSubst_of_constantCoeff_zero (constantCoeff_eq_zero_of_admissible_zero hwA)),
        map_subst (hasSubst_of_constantCoeff_zero (constantCoeff_eq_zero_of_admissible_zero hA))]
      simp only [map_artinSchreierSubst]
    rw [e]
    refine IsArtinSchreierTower.step r _ a (i π) _ ih ?_ (by rw [hi]; exact hπ1) (isAutFixingOrigin_map hi hv)
    intro h0; apply hπ0; rw [← norm_eq_zero, ← hi, h0, norm_zero]

end

end Desingularization.SemistableReduction.UniversalPolydiscs.ArtinSchreierTower
