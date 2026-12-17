import Desingularization.BoundedPowerSeries.PolydiscSeriesSupNorm
import Desingularization.SemistableReduction.LevelSubgroups.DeckGroupExhaustionsAndFlows
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.CloseSubgroup
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AnalyticFrames Desingularization.PolydiscAutomorphisms

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : FrameSetting k p η j)

def inclCoeffField (g : U.K') : U.AA := ⟨g, U.aff.2.2.1 g.2⟩

lemma norm_baseCoords_le_one (i : Fin j) : ‖U.u i‖ ≤ 1 := (U.opb.2 (fun _ => 0) 0).2 i

lemma completeSpace_of_frameSetting (U' : FrameSetting k p η j) : CompleteSpace P := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete U'.big.sph

lemma isBounded_taylor (g : U.K') : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs ((U.taylor g : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := ⟨_, U.norm_coeff_taylor_le g⟩

lemma supNorm_taylor_le (g : U.K') : Desingularization.NonarchimedeanAnalysis.supNorm ((U.taylor g : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ≤ ‖g‖ :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (norm_nonneg _) (U.norm_coeff_taylor_le g)

lemma isBounded_coe_boundedSeries (f : U.O) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := (U.O_eq _).1 f.2

structure MovesByAtMost (d : ℝ) (δ : U.AA ≃+* U.AA) : Prop where
  d0 : 0 ≤ d
  d1 : d < 1
  iso : ∀ y, ‖(δ y : P)‖ = ‖(y : P)‖
  base : ∀ y : U.AA, (y : P) ∈ U.K' → (δ y : P) ∈ U.K' ∧ ‖(δ y : P) - y‖ ≤ d * ‖(y : P)‖

variable {U}
variable {d : ℝ} {δ : U.AA ≃+* U.AA} (hδ : MovesByAtMost U d δ)

def restrictCoeffField : U.K' →+* U.K' where
  toFun x := ⟨(δ (inclCoeffField U x) : P), (hδ.base _ x.2).1⟩
  map_one' := by
    ext; show ((δ (inclCoeffField U 1) : U.AA) : P) = ((1 : U.AA) : P)
    rw [show inclCoeffField U 1 = 1 from rfl, map_one]
  map_mul' x y := by
    ext; show ((δ (inclCoeffField U (x * y)) : U.AA) : P) = ((δ (inclCoeffField U x) * δ (inclCoeffField U y) : U.AA) : P)
    rw [← map_mul]; rfl
  map_zero' := by
    ext; show ((δ (inclCoeffField U 0) : U.AA) : P) = ((0 : U.AA) : P)
    rw [show inclCoeffField U 0 = 0 from rfl, map_zero]
  map_add' x y := by
    ext; show ((δ (inclCoeffField U (x + y)) : U.AA) : P) = ((δ (inclCoeffField U x) + δ (inclCoeffField U y) : U.AA) : P)
    rw [← map_add]; rfl

lemma coe_restrictCoeffField (x : U.K') : ((restrictCoeffField hδ x : U.K') : P) = (δ (inclCoeffField U x) : P) := rfl

lemma norm_restrictCoeffField (x : U.K') : ‖restrictCoeffField hδ x‖ = ‖x‖ := hδ.iso (inclCoeffField U x)

lemma norm_restrictCoeffField_sub_le (x : U.K') : ‖restrictCoeffField hδ x - x‖ ≤ d * ‖x‖ := hδ.base (inclCoeffField U x) x.2 |>.2

noncomputable def substitutionSeries (i : Fin j) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P :=
  ((U.taylor (restrictCoeffField hδ (U.u i)) : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) - C ((U.u i : U.K') : P)

lemma substitutionSeries_sub_X (i : Fin j) :
    substitutionSeries hδ i - X i = ((U.taylor (restrictCoeffField hδ (U.u i) - U.u i) : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
  rw [map_sub, Subalgebra.coe_sub, U.taylor_baseCoords, substitutionSeries]; ring

lemma norm_coeff_substitutionSeries_sub_X_le (i : Fin j) (J : Fin j →₀ ℕ) : ‖coeff J (substitutionSeries hδ i - X i)‖ ≤ d := by
  rw [substitutionSeries_sub_X]
  refine (U.norm_coeff_taylor_le _ J).trans ((norm_restrictCoeffField_sub_le hδ _).trans ?_)
  simpa using mul_le_mul_of_nonneg_left (norm_baseCoords_le_one U i) hδ.d0

lemma substitutionSeries_isIntegral (i : Fin j) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (substitutionSeries hδ i) := fun J => by
  have e : substitutionSeries hδ i = X i + (substitutionSeries hδ i - X i) := by ring
  rw [e, map_add]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ((norm_coeff_substitutionSeries_sub_X_le hδ i J).trans hδ.d1.le))
  exact Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.hasIntegralCoeffs_X i J

lemma substitutionSeries_isAdmissible : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst d (substitutionSeries hδ) := fun m => ⟨substitutionSeries_isIntegral hδ m, by
  have := norm_coeff_substitutionSeries_sub_X_le hδ m 0
  rwa [map_sub, coeff_zero_X, sub_zero, coeff_zero_eq_constantCoeff_apply] at this⟩

noncomputable def substRingHomCoeffField : U.K' →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P :=
  haveI := completeSpace_of_frameSetting U
  { toFun := fun x => Desingularization.NonarchimedeanAnalysis.Polydisc.comp (substitutionSeries hδ) ((U.taylor x : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
    map_one' := by simp only [map_one, OneMemClass.coe_one]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_one _
    map_mul' := fun x y => by
      simp only [map_mul, Subalgebra.coe_mul]
      exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_mul (substitutionSeries_isAdmissible hδ) hδ.d0 hδ.d1 (isBounded_taylor U x) (isBounded_taylor U y)
    map_zero' := by simp only [map_zero, ZeroMemClass.coe_zero]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_zero _
    map_add' := fun x y => by
      simp only [map_add, Subalgebra.coe_add]
      exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_add (substitutionSeries_isAdmissible hδ) hδ.d0 hδ.d1 (isBounded_taylor U x) (isBounded_taylor U y) }

lemma substRingHomCoeffField_baseCoords (i : Fin j) : substRingHomCoeffField hδ (U.u i) = ((U.taylor (restrictCoeffField hδ (U.u i)) : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
  haveI := completeSpace_of_frameSetting U
  show Desingularization.NonarchimedeanAnalysis.Polydisc.comp (substitutionSeries hδ) _ = _
  rw [U.taylor_baseCoords, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_add (substitutionSeries_isAdmissible hδ) hδ.d0 hδ.d1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X, substitutionSeries]
  ring

theorem comp_substitutionSeries_taylor (x : U.K') :
    Desingularization.NonarchimedeanAnalysis.Polydisc.comp (substitutionSeries hδ) ((U.taylor x : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = ((U.taylor (restrictCoeffField hδ x) : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
  haveI := completeSpace_of_frameSetting U
  let φ' : U.K' →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := (U.O.val.toRingHom.comp U.taylor).comp (restrictCoeffField hδ)
  have h := Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.ringHom_eq_of_supNorm_sub_le U.opb (substRingHomCoeffField hδ) φ'
    (fun x => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp (substitutionSeries_isAdmissible hδ) hδ.d0 hδ.d1.le (isBounded_taylor U x))
    (fun x => isBounded_taylor U _) (fun i => (substRingHomCoeffField_baseCoords hδ i).trans rfl)
    (fun i => by
      rw [substRingHomCoeffField_baseCoords]; exact (supNorm_taylor_le U _).trans ((norm_restrictCoeffField hδ _).trans_le (norm_baseCoords_le_one U i)))
    hδ.d0 hδ.d1 (fun x => by
      change Desingularization.NonarchimedeanAnalysis.supNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (substitutionSeries hδ) ((U.taylor x : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) - ((U.taylor (restrictCoeffField hδ x) : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) ≤ _
      have e : Desingularization.NonarchimedeanAnalysis.Polydisc.comp (substitutionSeries hδ) ((U.taylor x : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) - ((U.taylor (restrictCoeffField hδ x) : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) =
          (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (substitutionSeries hδ) ((U.taylor x : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) - ((U.taylor x : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) +
            ((U.taylor (x - restrictCoeffField hδ x) : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
        rw [map_sub, Subalgebra.coe_sub]; ring
      rw [e]
      refine (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_add_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp (substitutionSeries_isAdmissible hδ) hδ.d0 hδ.d1.le (isBounded_taylor U x))
        (isBounded_taylor U x)) (isBounded_taylor U _)).trans (max_le ?_ ?_)
      · exact (Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.supNorm_comp_sub_le (substitutionSeries_isIntegral hδ) hδ.d0 hδ.d1 (norm_coeff_substitutionSeries_sub_X_le hδ) (isBounded_taylor U x)).trans
          (mul_le_mul_of_nonneg_left (supNorm_taylor_le U x) hδ.d0)
      · refine (supNorm_taylor_le U _).trans ?_
        rw [← norm_neg, neg_sub]; exact norm_restrictCoeffField_sub_le hδ x)
  exact congrArg (fun φ : U.K' →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P => φ x) h

noncomputable def seriesRingHom : U.O →+* U.O :=
  haveI := completeSpace_of_frameSetting U
  { toFun := fun f => ⟨Desingularization.NonarchimedeanAnalysis.Polydisc.comp (substitutionSeries hδ) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P),
      (U.O_eq _).2 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp (substitutionSeries_isAdmissible hδ) hδ.d0 hδ.d1.le (isBounded_coe_boundedSeries U f))⟩
    map_one' := by ext1; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_one _
    map_mul' := fun f g => by
      ext1; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_mul (substitutionSeries_isAdmissible hδ) hδ.d0 hδ.d1 (isBounded_coe_boundedSeries U f) (isBounded_coe_boundedSeries U g)
    map_zero' := by ext1; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_zero _
    map_add' := fun f g => by
      ext1; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_add (substitutionSeries_isAdmissible hδ) hδ.d0 hδ.d1 (isBounded_coe_boundedSeries U f) (isBounded_coe_boundedSeries U g) }

lemma coe_seriesRingHom (f : U.O) : ((seriesRingHom hδ f : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (substitutionSeries hδ) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := rfl

lemma seriesRingHom_taylor (x : U.K') : seriesRingHom hδ (U.taylor x) = U.taylor (restrictCoeffField hδ x) :=
  Subtype.ext (comp_substitutionSeries_taylor hδ x)

lemma supNorm_seriesRingHom_le (f : U.O) : Desingularization.NonarchimedeanAnalysis.supNorm ((seriesRingHom hδ f : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ≤ Desingularization.NonarchimedeanAnalysis.supNorm (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_comp_le (substitutionSeries_isAdmissible hδ) hδ.d0 hδ.d1.le (isBounded_coe_boundedSeries U f)

lemma supNorm_seriesRingHom_sub_le (f : U.O) :
    Desingularization.NonarchimedeanAnalysis.supNorm ((seriesRingHom hδ f - f : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ≤ d * Desingularization.NonarchimedeanAnalysis.supNorm (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
  haveI := completeSpace_of_frameSetting U
  exact Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.supNorm_comp_sub_le (substitutionSeries_isIntegral hδ) hδ.d0 hδ.d1 (norm_coeff_substitutionSeries_sub_X_le hδ) (isBounded_coe_boundedSeries U f)

lemma comp_sub_of_bounded [CompleteSpace P] {ρ : ℝ} {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ τ) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (f - g) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f - Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ g := by
  rw [eq_sub_iff_add_eq, ← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_add hτ hρ0 hρ1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub hf hg) hg, sub_add_cancel]

theorem seriesRingHom_symm_seriesRingHom {d' : ℝ} (hδ' : MovesByAtMost U d' δ.symm) (f : U.O) : seriesRingHom hδ' (seriesRingHom hδ f) = f := by
  haveI := completeSpace_of_frameSetting U
  set ρ := max d d'
  have hρ0 : 0 ≤ ρ := le_max_of_le_left hδ.d0
  have hρ1 : ρ < 1 := max_lt hδ.d1 hδ'.d1
  have ha : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ (substitutionSeries hδ) := fun m => ⟨(substitutionSeries_isAdmissible hδ m).1, (substitutionSeries_isAdmissible hδ m).2.trans (le_max_left _ _)⟩
  have ha' : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ (substitutionSeries hδ') :=
    fun m => ⟨(substitutionSeries_isAdmissible hδ' m).1, (substitutionSeries_isAdmissible hδ' m).2.trans (le_max_right _ _)⟩
  apply Subtype.ext
  rw [coe_seriesRingHom, coe_seriesRingHom, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_comp ha' ha hρ0 hρ1 (isBounded_coe_boundedSeries U f)]
  have hX : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp (substitutionSeries hδ') (substitutionSeries hδ m) = X m := by
    intro m
    rw [substitutionSeries, comp_sub_of_bounded ha' hρ0 hρ1 (isBounded_taylor U _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _), comp_substitutionSeries_taylor, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_C]
    have : restrictCoeffField hδ' (restrictCoeffField hδ (U.u m)) = U.u m := by
      apply Subtype.ext
      rw [coe_restrictCoeffField]
      have : inclCoeffField U (restrictCoeffField hδ (U.u m)) = δ (inclCoeffField U (U.u m)) := rfl
      rw [this, RingEquiv.symm_apply_apply]; rfl
    rw [this, U.taylor_baseCoords]; ring
  simp only [hX]
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self _

theorem supNorm_seriesRingHom {d' : ℝ} (hδ' : MovesByAtMost U d' δ.symm) (f : U.O) :
    Desingularization.NonarchimedeanAnalysis.supNorm ((seriesRingHom hδ f : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = Desingularization.NonarchimedeanAnalysis.supNorm (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
  refine le_antisymm (supNorm_seriesRingHom_le hδ f) ?_
  conv_lhs => rw [← seriesRingHom_symm_seriesRingHom hδ hδ' f]
  exact supNorm_seriesRingHom_le hδ' _

end
end Desingularization.SemistableReduction.AnalyticFrames.CloseSubgroup
