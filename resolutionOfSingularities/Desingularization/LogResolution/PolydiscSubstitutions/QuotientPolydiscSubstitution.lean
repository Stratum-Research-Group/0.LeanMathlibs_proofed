import Desingularization.LogResolution.PolydiscSubstitutions.PolydiscSubstitutionPullback
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.FiberSystems

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.AdmissiblePullback

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {p : ℕ}
open Desingularization.LogResolution.FiberSystems.AdmissibleSeriesGroup

lemma isAdmissible_of_isQuotientPolydisc {W : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hQ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsQuotientPolydisc p W) : IsAdmissible W := fun m =>
  ⟨(hQ.1 m).1, by rw [(hQ.1 m).2, norm_zero]; exact zero_lt_one⟩

lemma subst_eq_comp_of_isQuotientPolydisc {W : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hQ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsQuotientPolydisc p W) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : subst W f = Desingularization.NonarchimedeanAnalysis.Polydisc.comp W f :=
  (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst (fun m => (hQ.1 m).2) f).symm

lemma constantCoeff_comp_of_isQuotientPolydisc {W : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hQ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsQuotientPolydisc p W) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.comp W f) = constantCoeff f := by
  rw [constantCoeff_comp (isAdmissible_of_isQuotientPolydisc hQ) hf]
  have : (fun m => constantCoeff (W m)) = (0 : Fin j → P) := funext fun m => (hQ.1 m).2
  rw [this, Desingularization.LogResolution.FiberSystems.AdmissibleSeriesGroup.evalTsum_zero]

lemma isAdmissible_of_pullback_eq_subst {W : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hQ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsQuotientPolydisc p W) (hI : ∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f → Desingularization.NonarchimedeanAnalysis.supNorm (subst W f) = Desingularization.NonarchimedeanAnalysis.supNorm f)
    {g : P ≃+* P} (hg : ∀ x, ‖g x‖ = ‖x‖) {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ)
    {t : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (ht : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (t m)) (hLt : ∀ m, pullback g τ (W m) = subst W (t m)) :
    IsAdmissible t := by
  intro m
  have hA := isAdmissible_of_isPolydiscAutomorphism hτ
  have hWb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (W m) := hasBoundedCoeffs_of_hasIntegralCoeffs (hQ.1 m).1
  constructor
  · refine hasIntegralCoeffs_of_supNorm_le_one (ht m) ?_
    rw [← hI _ (ht m), ← hLt m, pullback, QuotientPolydiscHomogeneity.supNorm_map _ (norm_symm_apply_of_isometry hg)]
    exact supNorm_le_one_of_hasIntegralCoeffs (hasIntegralCoeffs_comp hA (hQ.1 m).1)
  · have e := congrArg constantCoeff (hLt m)
    rw [subst_eq_comp_of_isQuotientPolydisc hQ, constantCoeff_comp_of_isQuotientPolydisc hQ (ht m), pullback, constantCoeff_map, constantCoeff_comp hA hWb] at e
    rw [← e]
    simp only [RingEquiv.coe_toRingHom]
    rw [norm_symm_apply_of_isometry hg]
    exact inOpenUnitPolydisc_evalPoint (isAdmissible_of_isQuotientPolydisc hQ) (fun l => (hτ.1 l).2) m

theorem exists_isPolydiscAutomorphism_comp_eq_subst_map {W : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hQ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsQuotientPolydisc p W)
    (hI : ∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f → Desingularization.NonarchimedeanAnalysis.supNorm (subst W f) = Desingularization.NonarchimedeanAnalysis.supNorm f)
    {g : P ≃+* P} (hg : ∀ x, ‖g x‖ = ‖x‖) {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ)
    {t : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (ht : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (t m)) (hLt : ∀ m, pullback g τ (W m) = subst W (t m)) :
    ∃ τ' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ' ∧
      ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (W m) = subst (fun l => map (g : P →+* P) (W l)) (τ' m) := by
  have hAt := isAdmissible_of_pullback_eq_subst hQ hI hg hτ ht hLt
  have hA := isAdmissible_of_isPolydiscAutomorphism hτ
  have hAW := isAdmissible_of_isQuotientPolydisc hQ
  refine ⟨fun m => map (g : P →+* P) (t m), QuotientPolydiscHomogeneity.isPolydiscAutomorphism_map _ hg ⟨hAt, ?_⟩, fun m => ?_⟩
  · obtain ⟨ρ, h0, h1, hW', ht', -⟩ := Desingularization.LogResolution.FiberSystems.AdmissibleSeriesGroup.exists_isAdmissibleSubst_of_isAdmissible hAW hAt (inOpenUnitPolydisc_zero (P := P))
    obtain ⟨ρ2, h02, h12, hτ', hW2, -⟩ := Desingularization.LogResolution.FiberSystems.AdmissibleSeriesGroup.exists_isAdmissibleSubst_of_isAdmissible hA hAW (inOpenUnitPolydisc_zero (P := P))
    have e1 : Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian (fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp W (t m)) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp W (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian t) * Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian W := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.jacobian_comp hW' ht' h0 h1
    have e2 : Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian (fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (W m)) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian W) * Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian τ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.jacobian_comp hτ' hW2 h02 h12
    have e3 : (fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp W (t m)) = fun m => map (g.symm : P →+* P) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (W m)) :=
      funext fun m => by rw [← subst_eq_comp_of_isQuotientPolydisc hQ, ← hLt m]; rfl
    have e4 := congrArg (fun F => ‖constantCoeff F‖) (congrArg Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian e3)
    rw [e1, ← QuotientPolydiscHomogeneity.map_jacobian, e2, constantCoeff_map, map_mul, map_mul, norm_mul,
      constantCoeff_comp_of_isQuotientPolydisc hQ (QuotientPolydiscHomogeneity.hasBoundedCoeffs_jacobian fun m => ht m)] at e4
    simp only [RingEquiv.coe_toRingHom] at e4
    rw [norm_symm_apply_of_isometry hg, norm_mul, constantCoeff_comp hA (ArtinSchreierTower.hasBoundedCoeffs_of_hasConstantNorm hQ.2.1),
      QuotientPolydiscHomogeneity.norm_evalTsum_of_hasConstantNorm hQ.2.1 (fun l => (hτ.1 l).2), hτ.2, mul_one] at e4
    have hc : ‖constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian W)‖ ≠ 0 := norm_ne_zero_iff.2 hQ.2.1.1
    exact mul_right_cancel₀ hc (e4.trans (one_mul _).symm)
  · rw [← map_map_symm g (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (W m))]
    show map _ (pullback g τ (W m)) = _
    rw [hLt m, map_subst (hasSubst_of_constantCoeff_zero fun l => (hQ.1 l).2)]

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {p : ℕ}
open Desingularization.LogResolution.FiberSystems.AdmissibleSeriesGroup

theorem pullback_subst {W : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hQ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsQuotientPolydisc p W)
    (hI : ∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f → Desingularization.NonarchimedeanAnalysis.supNorm (subst W f) = Desingularization.NonarchimedeanAnalysis.supNorm f)
    {g : P ≃+* P} (hg : ∀ x, ‖g x‖ = ‖x‖) {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ)
    {t : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (ht : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (t m)) (hLt : ∀ m, pullback g τ (W m) = subst W (t m))
    {h : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hh : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs h) :
    pullback g τ (subst W h) = subst W (Desingularization.NonarchimedeanAnalysis.Polydisc.comp t (map (g.symm : P →+* P) h)) := by
  have hAt := isAdmissible_of_pullback_eq_subst hQ hI hg hτ ht hLt
  have hA := isAdmissible_of_isPolydiscAutomorphism hτ
  have hAW := isAdmissible_of_isQuotientPolydisc hQ
  have hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (map (g.symm : P →+* P) h) := QuotientPolydiscHomogeneity.hasBoundedCoeffs_map _ (norm_symm_apply_of_isometry hg) hh
  rw [subst_eq_comp_of_isQuotientPolydisc hQ, subst_eq_comp_of_isQuotientPolydisc hQ, pullback, Desingularization.LogResolution.FiberSystems.AdmissibleSeriesGroup.comp_comp hA hAW hh, map_comp_of_isometry (norm_symm_apply_of_isometry hg) (isAdmissible_comp hA hAW) hh]
  have e : (fun m => map (g.symm : P →+* P) (Desingularization.LogResolution.FiberSystems.AdmissibleSeriesGroup.comp τ W m)) = Desingularization.LogResolution.FiberSystems.AdmissibleSeriesGroup.comp W t := by
    funext m; show pullback g τ (W m) = _; rw [hLt m, subst_eq_comp_of_isQuotientPolydisc hQ]; rfl
  rw [e, Desingularization.LogResolution.FiberSystems.AdmissibleSeriesGroup.comp_comp hAW hAt hb]

lemma evalTsum_pullback {g : P ≃+* P} (hg : ∀ x, ‖g x‖ = ‖x‖) {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ)
    {x : Fin j → P} (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) {F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hF : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F) :
    Desingularization.NonarchimedeanAnalysis.evalTsum x (pullback g τ F) = g.symm (Desingularization.NonarchimedeanAnalysis.evalTsum (evalPoint τ fun l => g (x l)) F) := by
  have hA := isAdmissible_of_isPolydiscAutomorphism hτ
  have hgx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc fun l => g (x l) := fun l => by rw [hg]; exact hx l
  have := evalTsum_map_of_isometry (i := (g.symm : P →+* P)) (fun y => norm_symm_apply_of_isometry hg y) hgx (Desingularization.LogResolution.FiberSystems.AdmissibleSeriesGroup.hasBoundedCoeffs_comp hA hF)
  simp only [RingEquiv.coe_toRingHom, RingEquiv.symm_apply_apply] at this
  rw [pullback, this, Desingularization.LogResolution.FiberSystems.AdmissibleSeriesGroup.evalTsum_comp hA hgx hF]

end

section
variable {k : Type u} [Field k] {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]
  [Algebra k P] [CompleteSpace P] {p : ℕ}
open Desingularization.LogResolution.FiberSystems.AdmissibleSeriesGroup

theorem exists_pullback_eq_subst_of_fixesByConjugation (hCF : DescendsOfConstantOnFibers k p) (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) {w β β' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hQ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsQuotientPolydisc p w)
    (hβ : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β' m) ∧ β m = subst w (β' m))
    (hinj : ∀ a a' : Fin j → P, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a' → (∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (β' m) = Desingularization.NonarchimedeanAnalysis.evalTsum a' (β' m)) → a = a')
    {g : P ≃+* P} {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (h : FixesByConjugation β g τ) :
    ∃ t : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, (∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (t m)) ∧ ∀ m, pullback g τ (w m) = subst w (t m) := by
  have hA := isAdmissible_of_isPolydiscAutomorphism h.aut
  have hAW := isAdmissible_of_isQuotientPolydisc hQ
  have hgx : ∀ x : Fin j → P, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc fun l => g (x l) := fun x hx l => by rw [h.iso]; exact hx l
  have hval : ∀ x, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x → ∀ n, Desingularization.NonarchimedeanAnalysis.evalTsum (evalPoint w (evalPoint τ fun l => g (x l))) (β' n) =
      g (Desingularization.NonarchimedeanAnalysis.evalTsum (evalPoint w x) (β' n)) := by
    intro x hx n
    have hz : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (evalPoint τ fun l => g (x l)) := inOpenUnitPolydisc_evalPoint hA (hgx x hx)
    have hβb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β n) := by rw [(hβ n).2, subst_eq_comp_of_isQuotientPolydisc hQ]; exact Desingularization.LogResolution.FiberSystems.AdmissibleSeriesGroup.hasBoundedCoeffs_comp hAW (hβ n).1
    have e1 : Desingularization.NonarchimedeanAnalysis.evalTsum (evalPoint w (evalPoint τ fun l => g (x l))) (β' n) = Desingularization.NonarchimedeanAnalysis.evalTsum (evalPoint τ fun l => g (x l)) (β n) := by
      rw [(hβ n).2, subst_eq_comp_of_isQuotientPolydisc hQ, Desingularization.LogResolution.FiberSystems.AdmissibleSeriesGroup.evalTsum_comp hAW hz (hβ n).1]
    have e2 : Desingularization.NonarchimedeanAnalysis.evalTsum (evalPoint τ fun l => g (x l)) (β n) =
        Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => g (x l)) (map (g : P →+* P) (β n)) := by
      rw [← h.conj n, Desingularization.LogResolution.FiberSystems.AdmissibleSeriesGroup.evalTsum_comp hA (hgx x hx) hβb]
    have e3 : Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => g (x l)) (map (g : P →+* P) (β n)) = g (Desingularization.NonarchimedeanAnalysis.evalTsum x (β n)) := by
      have := evalTsum_map_of_isometry (i := (g : P →+* P)) (fun y => h.iso y) hx hβb
      simpa using this
    have e4 : Desingularization.NonarchimedeanAnalysis.evalTsum x (β n) = Desingularization.NonarchimedeanAnalysis.evalTsum (evalPoint w x) (β' n) := by
      rw [(hβ n).2, subst_eq_comp_of_isQuotientPolydisc hQ, Desingularization.LogResolution.FiberSystems.AdmissibleSeriesGroup.evalTsum_comp hAW hx (hβ n).1]
    rw [e1, e2, e3, e4]
  have key : ∀ m, ∃ t : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs t ∧ pullback g τ (w m) = subst w t := by
    intro m
    have hwb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (w m) := hasBoundedCoeffs_of_hasIntegralCoeffs (hQ.1 m).1
    obtain ⟨t, htb, -, heq⟩ := hCF j P w (pullback g τ (w m)) hP hQ (hasBoundedCoeffs_pullback h.iso hA hwb) (by
      intro x x' hx hx' hxx'
      rw [evalTsum_pullback h.iso h.aut hx hwb, evalTsum_pullback h.iso h.aut hx' hwb]
      congr 1
      have hy : evalPoint w (evalPoint τ fun l => g (x l)) = evalPoint w (evalPoint τ fun l => g (x' l)) :=
        hinj _ _ (inOpenUnitPolydisc_evalPoint hAW (inOpenUnitPolydisc_evalPoint hA (hgx x hx))) (inOpenUnitPolydisc_evalPoint hAW (inOpenUnitPolydisc_evalPoint hA (hgx x' hx'))) (fun n => by
          rw [hval x hx n, hval x' hx' n, show evalPoint w x = evalPoint w x' from funext hxx'])
      exact congrFun hy m)
    exact ⟨t, htb, heq⟩
  choose t ht using key
  exact ⟨t, fun m => (ht m).1, fun m => (ht m).2⟩

end

end Desingularization.LogResolution.ArtinSchreierFlows.AdmissiblePullback
