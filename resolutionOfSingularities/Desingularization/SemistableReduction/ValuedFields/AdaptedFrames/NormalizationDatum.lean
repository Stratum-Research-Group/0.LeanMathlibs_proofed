import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.CloseSeries
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.GroupActionData
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.AutomorphismNormalization
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AnalyticFrame

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : UnitData k p η j)

def residueFieldAlgebra (g : U.K') : U.AA := ⟨g, U.aff.2.2.1 g.2⟩

lemma norm_unit_le (i : Fin j) : ‖U.u i‖ ≤ 1 := (U.opb.2 (fun _ => 0) 0).2 i

lemma completeSpace (U' : UnitData k p η j) : CompleteSpace P := completeSpace_of_sphericallyComplete U'.big.sph

lemma hasBoundedCoeffs_taylor (g : U.K') : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded ((U.taylorExpansion g : U.O) : series j P) := ⟨_, U.taylorExpansion_le g⟩

lemma supNorm_taylor_le (g : U.K') : supNorm ((U.taylorExpansion g : U.O) : series j P) ≤ ‖g‖ :=
  supNorm_le (norm_nonneg _) (U.taylorExpansion_le g)

lemma hasBoundedCoeffs_valuationRing (f : U.O) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded (f : series j P) := (U.O_eq _).1 f.2

structure NormalizationDatum (d : ℝ) (δ : U.AA ≃+* U.AA) : Prop where
  d0 : 0 ≤ d
  d1 : d < 1
  iso : ∀ y, ‖(δ y : P)‖ = ‖(y : P)‖
  base : ∀ y : U.AA, (y : P) ∈ U.K' → (δ y : P) ∈ U.K' ∧ ‖(δ y : P) - y‖ ≤ d * ‖(y : P)‖

variable {U}
variable {d : ℝ} {δ : U.AA ≃+* U.AA} (hδ : NormalizationDatum U d δ)

def fieldDerivation : U.K' →+* U.K' where
  toFun x := ⟨(δ (residueFieldAlgebra U x) : P), (hδ.base _ x.2).1⟩
  map_one' := by
    ext; show ((δ (residueFieldAlgebra U 1) : U.AA) : P) = ((1 : U.AA) : P)
    rw [show residueFieldAlgebra U 1 = 1 from rfl, map_one]
  map_mul' x y := by
    ext; show ((δ (residueFieldAlgebra U (x * y)) : U.AA) : P) = ((δ (residueFieldAlgebra U x) * δ (residueFieldAlgebra U y) : U.AA) : P)
    rw [← map_mul]; rfl
  map_zero' := by
    ext; show ((δ (residueFieldAlgebra U 0) : U.AA) : P) = ((0 : U.AA) : P)
    rw [show residueFieldAlgebra U 0 = 0 from rfl, map_zero]
  map_add' x y := by
    ext; show ((δ (residueFieldAlgebra U (x + y)) : U.AA) : P) = ((δ (residueFieldAlgebra U x) + δ (residueFieldAlgebra U y) : U.AA) : P)
    rw [← map_add]; rfl

lemma delta_coe (x : U.K') : ((fieldDerivation hδ x : U.K') : P) = (δ (residueFieldAlgebra U x) : P) := rfl

lemma norm_delta (x : U.K') : ‖fieldDerivation hδ x‖ = ‖x‖ := hδ.iso (residueFieldAlgebra U x)

lemma norm_delta_sub (x : U.K') : ‖fieldDerivation hδ x - x‖ ≤ d * ‖x‖ := hδ.base (residueFieldAlgebra U x) x.2 |>.2

noncomputable def galoisElement (i : Fin j) : series j P :=
  ((U.taylorExpansion (fieldDerivation hδ (U.u i)) : U.O) : series j P) - C ((U.u i : U.K') : P)

lemma gamma_sub_X (i : Fin j) :
    galoisElement hδ i - X i = ((U.taylorExpansion (fieldDerivation hδ (U.u i) - U.u i) : U.O) : series j P) := by
  rw [map_sub, Subalgebra.coe_sub, U.taylorExpansion_unit, galoisElement]; ring

lemma gamma_isClose (i : Fin j) (J : Fin j →₀ ℕ) : ‖coeff J (galoisElement hδ i - X i)‖ ≤ d := by
  rw [gamma_sub_X]
  refine (U.taylorExpansion_le _ J).trans ((norm_delta_sub hδ _).trans ?_)
  simpa using mul_le_mul_of_nonneg_left (norm_unit_le U i) hδ.d0

lemma gamma_isIntegral (i : Fin j) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (galoisElement hδ i) := fun J => by
  have e : galoisElement hδ i = X i + (galoisElement hδ i - X i) := by ring
  rw [e, map_add]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ((gamma_isClose hδ i J).trans hδ.d1.le))
  exact isIntegral_X i J

lemma gamma_isAdmissible : IsAdmissible d (galoisElement hδ) := fun m => ⟨gamma_isIntegral hδ m, by
  have := gamma_isClose hδ m 0
  rwa [map_sub, coeff_zero_X, sub_zero, coeff_zero_eq_constantCoeff_apply] at this⟩

noncomputable def fieldHom : U.K' →+* series j P :=
  haveI := completeSpace U
  { toFun := fun x => comparison (galoisElement hδ) ((U.taylorExpansion x : U.O) : series j P)
    map_one' := by simp only [map_one, OneMemClass.coe_one]; exact comp_one _
    map_mul' := fun x y => by
      simp only [map_mul, Subalgebra.coe_mul]
      exact comp_mul (gamma_isAdmissible hδ) hδ.d0 hδ.d1 (hasBoundedCoeffs_taylor U x) (hasBoundedCoeffs_taylor U y)
    map_zero' := by simp only [map_zero, ZeroMemClass.coe_zero]; exact comp_zero _
    map_add' := fun x y => by
      simp only [map_add, Subalgebra.coe_add]
      exact comp_add (gamma_isAdmissible hδ) hδ.d0 hδ.d1 (hasBoundedCoeffs_taylor U x) (hasBoundedCoeffs_taylor U y) }

lemma phi_unit (i : Fin j) : fieldHom hδ (U.u i) = ((U.taylorExpansion (fieldDerivation hδ (U.u i)) : U.O) : series j P) := by
  haveI := completeSpace U
  show comparison (galoisElement hδ) _ = _
  rw [U.taylorExpansion_unit, comp_add (gamma_isAdmissible hδ) hδ.d0 hδ.d1 (hasBoundedCoeffs_C _) (hasBoundedCoeffs_X _), comp_C, comp_X, galoisElement]
  ring

theorem compare_gamma_taylor (x : U.K') :
    comparison (galoisElement hδ) ((U.taylorExpansion x : U.O) : series j P) = ((U.taylorExpansion (fieldDerivation hδ x) : U.O) : series j P) := by
  haveI := completeSpace U
  let φ' : U.K' →+* series j P := (U.O.val.toRingHom.comp U.taylorExpansion).comp (fieldDerivation hδ)
  have h := eq_of_isClose U.opb (fieldHom hδ) φ'
    (fun x => hasBoundedCoeffs_comp (gamma_isAdmissible hδ) hδ.d0 hδ.d1.le (hasBoundedCoeffs_taylor U x))
    (fun x => hasBoundedCoeffs_taylor U _) (fun i => (phi_unit hδ i).trans rfl)
    (fun i => by
      rw [phi_unit]; exact (supNorm_taylor_le U _).trans ((norm_delta hδ _).trans_le (norm_unit_le U i)))
    hδ.d0 hδ.d1 (fun x => by
      change supNorm (comparison (galoisElement hδ) ((U.taylorExpansion x : U.O) : series j P) - ((U.taylorExpansion (fieldDerivation hδ x) : U.O) : series j P)) ≤ _
      have e : comparison (galoisElement hδ) ((U.taylorExpansion x : U.O) : series j P) - ((U.taylorExpansion (fieldDerivation hδ x) : U.O) : series j P) =
          (comparison (galoisElement hδ) ((U.taylorExpansion x : U.O) : series j P) - ((U.taylorExpansion x : U.O) : series j P)) +
            ((U.taylorExpansion (x - fieldDerivation hδ x) : U.O) : series j P) := by
        rw [map_sub, Subalgebra.coe_sub]; ring
      rw [e]
      refine (supNorm_add_le (hasBoundedCoeffs_sub (hasBoundedCoeffs_comp (gamma_isAdmissible hδ) hδ.d0 hδ.d1.le (hasBoundedCoeffs_taylor U x))
        (hasBoundedCoeffs_taylor U x)) (hasBoundedCoeffs_taylor U _)).trans (max_le ?_ ?_)
      · exact (supNorm_compare_sub_le (gamma_isIntegral hδ) hδ.d0 hδ.d1 (gamma_isClose hδ) (hasBoundedCoeffs_taylor U x)).trans
          (mul_le_mul_of_nonneg_left (supNorm_taylor_le U x) hδ.d0)
      · refine (supNorm_taylor_le U _).trans ?_
        rw [← norm_neg, neg_sub]; exact norm_delta_sub hδ x)
  exact congrArg (fun φ : U.K' →+* series j P => φ x) h

noncomputable def normMap : U.O →+* U.O :=
  haveI := completeSpace U
  { toFun := fun f => ⟨comparison (galoisElement hδ) (f : series j P),
      (U.O_eq _).2 (hasBoundedCoeffs_comp (gamma_isAdmissible hδ) hδ.d0 hδ.d1.le (hasBoundedCoeffs_valuationRing U f))⟩
    map_one' := by ext1; exact comp_one _
    map_mul' := fun f g => by
      ext1; exact comp_mul (gamma_isAdmissible hδ) hδ.d0 hδ.d1 (hasBoundedCoeffs_valuationRing U f) (hasBoundedCoeffs_valuationRing U g)
    map_zero' := by ext1; exact comp_zero _
    map_add' := fun f g => by
      ext1; exact comp_add (gamma_isAdmissible hδ) hδ.d0 hδ.d1 (hasBoundedCoeffs_valuationRing U f) (hasBoundedCoeffs_valuationRing U g) }

lemma normMap_coe (f : U.O) : ((normMap hδ f : U.O) : series j P) = comparison (galoisElement hδ) (f : series j P) := rfl

lemma psi_taylor (x : U.K') : normMap hδ (U.taylorExpansion x) = U.taylorExpansion (fieldDerivation hδ x) :=
  Subtype.ext (compare_gamma_taylor hδ x)

lemma supNorm_psi_le (f : U.O) : supNorm ((normMap hδ f : U.O) : series j P) ≤ supNorm (f : series j P) :=
  supNorm_comp_le (gamma_isAdmissible hδ) hδ.d0 hδ.d1.le (hasBoundedCoeffs_valuationRing U f)

lemma supNorm_psi_sub (f : U.O) :
    supNorm ((normMap hδ f - f : U.O) : series j P) ≤ d * supNorm (f : series j P) := by
  haveI := completeSpace U
  exact supNorm_compare_sub_le (gamma_isIntegral hδ) hδ.d0 hδ.d1 (gamma_isClose hδ) (hasBoundedCoeffs_valuationRing U f)

lemma compare_sub [CompleteSpace P] {ρ : ℝ} {τ : Fin j → series j P} (hτ : IsAdmissible ρ τ) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) {f g : series j P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded f) (hg : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded g) :
    comparison τ (f - g) = comparison τ f - comparison τ g := by
  rw [eq_sub_iff_add_eq, ← comp_add hτ hρ0 hρ1 (hasBoundedCoeffs_sub hf hg) hg, sub_add_cancel]

theorem psi_inv {d' : ℝ} (hδ' : NormalizationDatum U d' δ.symm) (f : U.O) : normMap hδ' (normMap hδ f) = f := by
  haveI := completeSpace U
  set ρ := max d d'
  have hρ0 : 0 ≤ ρ := le_max_of_le_left hδ.d0
  have hρ1 : ρ < 1 := max_lt hδ.d1 hδ'.d1
  have ha : IsAdmissible ρ (galoisElement hδ) := fun m => ⟨(gamma_isAdmissible hδ m).1, (gamma_isAdmissible hδ m).2.trans (le_max_left _ _)⟩
  have ha' : IsAdmissible ρ (galoisElement hδ') :=
    fun m => ⟨(gamma_isAdmissible hδ' m).1, (gamma_isAdmissible hδ' m).2.trans (le_max_right _ _)⟩
  apply Subtype.ext
  rw [normMap_coe, normMap_coe, comp_comp ha' ha hρ0 hρ1 (hasBoundedCoeffs_valuationRing U f)]
  have hX : ∀ m, comparison (galoisElement hδ') (galoisElement hδ m) = X m := by
    intro m
    rw [galoisElement, compare_sub ha' hρ0 hρ1 (hasBoundedCoeffs_taylor U _) (hasBoundedCoeffs_C _), compare_gamma_taylor, comp_C]
    have : fieldDerivation hδ' (fieldDerivation hδ (U.u m)) = U.u m := by
      apply Subtype.ext
      rw [delta_coe]
      have : residueFieldAlgebra U (fieldDerivation hδ (U.u m)) = δ (residueFieldAlgebra U (U.u m)) := rfl
      rw [this, RingEquiv.symm_apply_apply]; rfl
    rw [this, U.taylorExpansion_unit]; ring
  simp only [hX]
  exact comp_X_eq_self _

theorem supNorm_psi {d' : ℝ} (hδ' : NormalizationDatum U d' δ.symm) (f : U.O) :
    supNorm ((normMap hδ f : U.O) : series j P) = supNorm (f : series j P) := by
  refine le_antisymm (supNorm_psi_le hδ f) ?_
  conv_lhs => rw [← psi_inv hδ hδ' f]
  exact supNorm_psi_le hδ' _

end
end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.AutomorphismNormalization
