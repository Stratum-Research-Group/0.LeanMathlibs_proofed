import Desingularization.BoundedPowerSeries.PolydiscSeriesSupNorm
import Desingularization.LogResolution.AdditivePolynomials.InfiniteDeckTowerCurve
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.LogResolution.AnalyticFrames.BallSubgroup
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AnalyticFrames Desingularization.PolydiscAutomorphisms

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : FramedSeriesSetting k p η j)

def toAffinoid (g : U.K') : U.AA := ⟨g, U.aff.2.2.1 g.2⟩

lemma norm_baseCoords_le_one (i : Fin j) : ‖U.u i‖ ≤ 1 := (U.opb.2 (fun _ => 0) 0).2 i

lemma completeSpace_of_framedSeriesSetting (U' : FramedSeriesSetting k p η j) : CompleteSpace P := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete U'.big.sph

lemma hasBoundedCoeffs_taylor (g : U.K') : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs ((U.taylor g : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := ⟨_, U.norm_coeff_taylor_le g⟩

lemma supNorm_taylor_le (g : U.K') : Desingularization.NonarchimedeanAnalysis.supNorm ((U.taylor g : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ≤ ‖g‖ :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (norm_nonneg _) (U.norm_coeff_taylor_le g)

lemma hasBoundedCoeffs_boundedSeries (f : U.O) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := (U.O_eq _).1 f.2

structure IsBoundedMove (d : ℝ) (δ : U.AA ≃+* U.AA) : Prop where
  d0 : 0 ≤ d
  d1 : d < 1
  iso : ∀ y, ‖(δ y : P)‖ = ‖(y : P)‖
  base : ∀ y : U.AA, (y : P) ∈ U.K' → (δ y : P) ∈ U.K' ∧ ‖(δ y : P) - y‖ ≤ d * ‖(y : P)‖

variable {U}
variable {d : ℝ} {δ : U.AA ≃+* U.AA} (hδ : IsBoundedMove U d δ)

def restrictSubfield : U.K' →+* U.K' where
  toFun x := ⟨(δ (toAffinoid U x) : P), (hδ.base _ x.2).1⟩
  map_one' := by
    ext; show ((δ (toAffinoid U 1) : U.AA) : P) = ((1 : U.AA) : P)
    rw [show toAffinoid U 1 = 1 from rfl, map_one]
  map_mul' x y := by
    ext; show ((δ (toAffinoid U (x * y)) : U.AA) : P) = ((δ (toAffinoid U x) * δ (toAffinoid U y) : U.AA) : P)
    rw [← map_mul]; rfl
  map_zero' := by
    ext; show ((δ (toAffinoid U 0) : U.AA) : P) = ((0 : U.AA) : P)
    rw [show toAffinoid U 0 = 0 from rfl, map_zero]
  map_add' x y := by
    ext; show ((δ (toAffinoid U (x + y)) : U.AA) : P) = ((δ (toAffinoid U x) + δ (toAffinoid U y) : U.AA) : P)
    rw [← map_add]; rfl

lemma coe_restrictSubfield (x : U.K') : ((restrictSubfield hδ x : U.K') : P) = (δ (toAffinoid U x) : P) := rfl

lemma norm_restrictSubfield (x : U.K') : ‖restrictSubfield hδ x‖ = ‖x‖ := hδ.iso (toAffinoid U x)

lemma norm_restrictSubfield_sub_le (x : U.K') : ‖restrictSubfield hδ x - x‖ ≤ d * ‖x‖ := hδ.base (toAffinoid U x) x.2 |>.2

noncomputable def substSeries (i : Fin j) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P :=
  ((U.taylor (restrictSubfield hδ (U.u i)) : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) - C ((U.u i : U.K') : P)

lemma substSeries_sub_X (i : Fin j) :
    substSeries hδ i - X i = ((U.taylor (restrictSubfield hδ (U.u i) - U.u i) : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
  rw [map_sub, Subalgebra.coe_sub, U.taylor_baseCoords, substSeries]; ring

lemma norm_coeff_substSeries_sub_X_le (i : Fin j) (J : Fin j →₀ ℕ) : ‖coeff J (substSeries hδ i - X i)‖ ≤ d := by
  rw [substSeries_sub_X]
  refine (U.norm_coeff_taylor_le _ J).trans ((norm_restrictSubfield_sub_le hδ _).trans ?_)
  simpa using mul_le_mul_of_nonneg_left (norm_baseCoords_le_one U i) hδ.d0

lemma hasIntegralCoeffs_substSeries (i : Fin j) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (substSeries hδ i) := fun J => by
  have e : substSeries hδ i = X i + (substSeries hδ i - X i) := by ring
  rw [e, map_add]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ((norm_coeff_substSeries_sub_X_le hδ i J).trans hδ.d1.le))
  exact Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.hasIntegralCoeffs_X i J

lemma isAdmissibleSubst_substSeries : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst d (substSeries hδ) := fun m => ⟨hasIntegralCoeffs_substSeries hδ m, by
  have := norm_coeff_substSeries_sub_X_le hδ m 0
  rwa [map_sub, coeff_zero_X, sub_zero, coeff_zero_eq_constantCoeff_apply] at this⟩

noncomputable def compSubstRingHom : U.K' →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P :=
  haveI := completeSpace_of_framedSeriesSetting U
  { toFun := fun x => Desingularization.NonarchimedeanAnalysis.Polydisc.comp (substSeries hδ) ((U.taylor x : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
    map_one' := by simp only [map_one, OneMemClass.coe_one]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_one _
    map_mul' := fun x y => by
      simp only [map_mul, Subalgebra.coe_mul]
      exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_mul (isAdmissibleSubst_substSeries hδ) hδ.d0 hδ.d1 (hasBoundedCoeffs_taylor U x) (hasBoundedCoeffs_taylor U y)
    map_zero' := by simp only [map_zero, ZeroMemClass.coe_zero]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_zero _
    map_add' := fun x y => by
      simp only [map_add, Subalgebra.coe_add]
      exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_add (isAdmissibleSubst_substSeries hδ) hδ.d0 hδ.d1 (hasBoundedCoeffs_taylor U x) (hasBoundedCoeffs_taylor U y) }

lemma compSubstRingHom_baseCoords (i : Fin j) : compSubstRingHom hδ (U.u i) = ((U.taylor (restrictSubfield hδ (U.u i)) : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
  haveI := completeSpace_of_framedSeriesSetting U
  show Desingularization.NonarchimedeanAnalysis.Polydisc.comp (substSeries hδ) _ = _
  rw [U.taylor_baseCoords, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_add (isAdmissibleSubst_substSeries hδ) hδ.d0 hδ.d1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X, substSeries]
  ring

theorem comp_substSeries_taylor (x : U.K') :
    Desingularization.NonarchimedeanAnalysis.Polydisc.comp (substSeries hδ) ((U.taylor x : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = ((U.taylor (restrictSubfield hδ x) : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
  haveI := completeSpace_of_framedSeriesSetting U
  let φ' : U.K' →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := (U.O.val.toRingHom.comp U.taylor).comp (restrictSubfield hδ)
  have h := Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.ringHom_eq_of_supNorm_sub_le U.opb (compSubstRingHom hδ) φ'
    (fun x => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp (isAdmissibleSubst_substSeries hδ) hδ.d0 hδ.d1.le (hasBoundedCoeffs_taylor U x))
    (fun x => hasBoundedCoeffs_taylor U _) (fun i => (compSubstRingHom_baseCoords hδ i).trans rfl)
    (fun i => by
      rw [compSubstRingHom_baseCoords]; exact (supNorm_taylor_le U _).trans ((norm_restrictSubfield hδ _).trans_le (norm_baseCoords_le_one U i)))
    hδ.d0 hδ.d1 (fun x => by
      change Desingularization.NonarchimedeanAnalysis.supNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (substSeries hδ) ((U.taylor x : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) - ((U.taylor (restrictSubfield hδ x) : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) ≤ _
      have e : Desingularization.NonarchimedeanAnalysis.Polydisc.comp (substSeries hδ) ((U.taylor x : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) - ((U.taylor (restrictSubfield hδ x) : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) =
          (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (substSeries hδ) ((U.taylor x : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) - ((U.taylor x : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) +
            ((U.taylor (x - restrictSubfield hδ x) : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
        rw [map_sub, Subalgebra.coe_sub]; ring
      rw [e]
      refine (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_add_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp (isAdmissibleSubst_substSeries hδ) hδ.d0 hδ.d1.le (hasBoundedCoeffs_taylor U x))
        (hasBoundedCoeffs_taylor U x)) (hasBoundedCoeffs_taylor U _)).trans (max_le ?_ ?_)
      · exact (Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.supNorm_comp_sub_le (hasIntegralCoeffs_substSeries hδ) hδ.d0 hδ.d1 (norm_coeff_substSeries_sub_X_le hδ) (hasBoundedCoeffs_taylor U x)).trans
          (mul_le_mul_of_nonneg_left (supNorm_taylor_le U x) hδ.d0)
      · refine (supNorm_taylor_le U _).trans ?_
        rw [← norm_neg, neg_sub]; exact norm_restrictSubfield_sub_le hδ x)
  exact congrArg (fun φ : U.K' →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P => φ x) h

noncomputable def boundedSeriesRingHom : U.O →+* U.O :=
  haveI := completeSpace_of_framedSeriesSetting U
  { toFun := fun f => ⟨Desingularization.NonarchimedeanAnalysis.Polydisc.comp (substSeries hδ) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P),
      (U.O_eq _).2 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp (isAdmissibleSubst_substSeries hδ) hδ.d0 hδ.d1.le (hasBoundedCoeffs_boundedSeries U f))⟩
    map_one' := by ext1; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_one _
    map_mul' := fun f g => by
      ext1; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_mul (isAdmissibleSubst_substSeries hδ) hδ.d0 hδ.d1 (hasBoundedCoeffs_boundedSeries U f) (hasBoundedCoeffs_boundedSeries U g)
    map_zero' := by ext1; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_zero _
    map_add' := fun f g => by
      ext1; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_add (isAdmissibleSubst_substSeries hδ) hδ.d0 hδ.d1 (hasBoundedCoeffs_boundedSeries U f) (hasBoundedCoeffs_boundedSeries U g) }

lemma coe_boundedSeriesRingHom (f : U.O) : ((boundedSeriesRingHom hδ f : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (substSeries hδ) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := rfl

lemma boundedSeriesRingHom_taylor (x : U.K') : boundedSeriesRingHom hδ (U.taylor x) = U.taylor (restrictSubfield hδ x) :=
  Subtype.ext (comp_substSeries_taylor hδ x)

lemma supNorm_boundedSeriesRingHom_le (f : U.O) : Desingularization.NonarchimedeanAnalysis.supNorm ((boundedSeriesRingHom hδ f : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ≤ Desingularization.NonarchimedeanAnalysis.supNorm (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_comp_le (isAdmissibleSubst_substSeries hδ) hδ.d0 hδ.d1.le (hasBoundedCoeffs_boundedSeries U f)

lemma supNorm_boundedSeriesRingHom_sub_le (f : U.O) :
    Desingularization.NonarchimedeanAnalysis.supNorm ((boundedSeriesRingHom hδ f - f : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ≤ d * Desingularization.NonarchimedeanAnalysis.supNorm (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
  haveI := completeSpace_of_framedSeriesSetting U
  exact Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.supNorm_comp_sub_le (hasIntegralCoeffs_substSeries hδ) hδ.d0 hδ.d1 (norm_coeff_substSeries_sub_X_le hδ) (hasBoundedCoeffs_boundedSeries U f)

lemma comp_sub_of_hasBoundedCoeffs [CompleteSpace P] {ρ : ℝ} {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ τ) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (f - g) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f - Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ g := by
  rw [eq_sub_iff_add_eq, ← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_add hτ hρ0 hρ1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub hf hg) hg, sub_add_cancel]

theorem boundedSeriesRingHom_symm_apply {d' : ℝ} (hδ' : IsBoundedMove U d' δ.symm) (f : U.O) : boundedSeriesRingHom hδ' (boundedSeriesRingHom hδ f) = f := by
  haveI := completeSpace_of_framedSeriesSetting U
  set ρ := max d d'
  have hρ0 : 0 ≤ ρ := le_max_of_le_left hδ.d0
  have hρ1 : ρ < 1 := max_lt hδ.d1 hδ'.d1
  have ha : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ (substSeries hδ) := fun m => ⟨(isAdmissibleSubst_substSeries hδ m).1, (isAdmissibleSubst_substSeries hδ m).2.trans (le_max_left _ _)⟩
  have ha' : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ (substSeries hδ') :=
    fun m => ⟨(isAdmissibleSubst_substSeries hδ' m).1, (isAdmissibleSubst_substSeries hδ' m).2.trans (le_max_right _ _)⟩
  apply Subtype.ext
  rw [coe_boundedSeriesRingHom, coe_boundedSeriesRingHom, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_comp ha' ha hρ0 hρ1 (hasBoundedCoeffs_boundedSeries U f)]
  have hX : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp (substSeries hδ') (substSeries hδ m) = X m := by
    intro m
    rw [substSeries, comp_sub_of_hasBoundedCoeffs ha' hρ0 hρ1 (hasBoundedCoeffs_taylor U _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _), comp_substSeries_taylor, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_C]
    have : restrictSubfield hδ' (restrictSubfield hδ (U.u m)) = U.u m := by
      apply Subtype.ext
      rw [coe_restrictSubfield]
      have : toAffinoid U (restrictSubfield hδ (U.u m)) = δ (toAffinoid U (U.u m)) := rfl
      rw [this, RingEquiv.symm_apply_apply]; rfl
    rw [this, U.taylor_baseCoords]; ring
  simp only [hX]
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self _

theorem supNorm_boundedSeriesRingHom {d' : ℝ} (hδ' : IsBoundedMove U d' δ.symm) (f : U.O) :
    Desingularization.NonarchimedeanAnalysis.supNorm ((boundedSeriesRingHom hδ f : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = Desingularization.NonarchimedeanAnalysis.supNorm (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
  refine le_antisymm (supNorm_boundedSeriesRingHom_le hδ f) ?_
  conv_lhs => rw [← boundedSeriesRingHom_symm_apply hδ hδ' f]
  exact supNorm_boundedSeriesRingHom_le hδ' _

end
end Desingularization.LogResolution.AnalyticFrames.BallSubgroup
