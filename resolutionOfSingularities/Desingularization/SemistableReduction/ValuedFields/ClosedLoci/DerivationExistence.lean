import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.LocalGenerators
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.ShiftSubstitution
open MvPowerSeries
universe u

namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.FirstOrderDerivations
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves

lemma hasBoundedCoeffs_jacobian {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] {F : Fin j → GlobalFrames.series j P}
    (hF : ∀ x, IsBounded (F x)) : IsBounded (GlobalFrames.jacobian F) := by
  let M : Matrix (Fin j) (Fin j) (SeriesComposition.bounded (Fin j) P) :=
    Matrix.of fun x b => ⟨pairing b (F x), SeriesComposition.isBounded_pderiv (hF x) b⟩
  have h1 : GlobalFrames.jacobian F = (SeriesComposition.bounded (Fin j) P).val M.det := by
    rw [AlgHom.map_det]; rfl
  rw [h1]
  exact M.det.2

end Desingularization.SemistableReduction.RegularModels.HullDynamics.FirstOrderDerivations

namespace Desingularization.SemistableReduction.RegularModels.HullDynamics
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.HullDynamics.FirstOrderDerivations

theorem derivation_exists {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hVC : valuationCompatibleFiber k p) (hV : fiberVolume k p) (hH : fiberHom k) (hU : universalExtension.{u}) (hBE : largeExtension k)
    (hTS : ThickSubset k p) : standardPropertyDatum k p := by
  intro K P _ _ _ _ _ v η hv hth hη n t j hj S G hP ht
  classical
  set L := S.M
  set ηM : L →ₐ[k] P := η.comp S.M.val with hηM
  set Φ := S.Φ with hΦ
  obtain ⟨t', ht'⟩ := exists_separatingBasis_intermediate p hTS v hv hth t ht S.M S.a S.pow_mem
  have hfib : IsFibration ⊥ t' ηM Φ := (hVC L P n ηM Φ S.vc).1 t' ht'
  have hsep := isSeparable_bot t' ht'
  set b : Fin j → L := fun m => ⟨t (Fin.castLE hj m), S.base_mem ⟨Fin.castLE hj m, m.2⟩⟩ with hbdef
  have hβ : ∀ m, Φ (b m) = rename (embedding hj) (AffineSemistableModels.beta S hj m) := by
    intro m
    rw [AffineSemistableModels.beta, sndCoeff_zero_eq_evalSndZero]
    exact eq_rename_of_vars_subset hj (S.base ⟨Fin.castLE hj m, m.2⟩)
  have hbdd : ∀ m, IsBounded (AffineSemistableModels.beta S hj m) := by
    intro m
    rw [AffineSemistableModels.beta]
    exact hasBoundedCoeffs_sndCoeff hj (S.vc.contr _) 0
  have hoff : ∀ (m : Fin j) (c : Fin n), j ≤ (c : ℕ) →
      coeff (Finsupp.single c 1) (Φ ⟨t (Fin.castLE hj m), S.base_mem ⟨Fin.castLE hj m, m.2⟩⟩) = 0 := by
    intro m c hc
    have := hβ m
    change coeff _ (Φ (b m)) = 0
    rw [this, coeff_single_rename, dif_neg (by omega)]
  have hdet := det_jacobian_fst_ne_zero (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.Slices.taylor_expansion p) hj t ht S.M
    (fun m => S.base_mem ⟨Fin.castLE hj m, m.2⟩) η Φ (fun h => S.vc.const h) t' ht' hfib.et hoff
  have hlin : (Matrix.of fun m l : Fin j => coeff (Finsupp.single l 1) (AffineSemistableModels.beta S hj m)).det ≠ 0 := by
    have heq : (Matrix.of fun m l : Fin j => coeff (Finsupp.single l 1) (AffineSemistableModels.beta S hj m)) =
        Matrix.of fun m c : Fin j => coeff (Finsupp.single (Fin.castLE hj c) 1)
          (Φ ⟨t (Fin.castLE hj m), S.base_mem ⟨Fin.castLE hj m, m.2⟩⟩) := by
      ext m l
      rw [Matrix.of_apply, Matrix.of_apply, AffineSemistableModels.beta, sndCoeff_zero_eq_evalSndZero, coeff_single_evalSndZero]
      rfl
    rw [heq]; exact hdet
  set βO : Fin j → G.O := fun m => ⟨AffineSemistableModels.beta S hj m, (G.O_eq _).2 (hbdd m)⟩ with hβO
  refine ⟨βO, fun m => rfl, ⟨hP, ?_, ?_, ?_⟩⟩
  · have hc : constantCoeff (GlobalFrames.jacobian fun m => (βO m : GlobalFrames.series j P)) ≠ 0 := by
      rw [constantCoeff_jacobian]; exact hlin
    refine ⟨hc, fun I => ?_⟩
    refine FiberHomeomorphism.coeff_le_of_points hP (hasBoundedCoeffs_jacobian hbdd) (fun a ha => ?_) I
    obtain ⟨-, -, -, -, -, -, hnorm⟩ := forall_of_forall_at hV hH hP hj t' hsep ηM Φ hfib b (fun m => AffineSemistableModels.beta S hj m)
      hβ hbdd hlin P hP.ac hP.sph hP.onto (RingHom.id P) (fun x => rfl) a ha
    have hid : (fun m => map (RingHom.id P) (AffineSemistableModels.beta S hj m)) = fun m => (βO m : GlobalFrames.series j P) := by
      funext m; rw [MvPowerSeries.map_id]; rfl
    rw [hid] at hnorm
    rw [hnorm, constantCoeff_jacobian]
  · intro Q _ _ _ i hQ hi a ha
    obtain ⟨g, τ, hg, hτ, hτc, hcmp, -⟩ := forall_of_forall_at hV hH hP hj t' hsep ηM Φ hfib b
      (fun m => AffineSemistableModels.beta S hj m) hβ hbdd hlin Q hQ.ac hQ.sph hQ.onto i hi a ha
    refine ⟨g, τ, hτc, hg, hτ, fun m => hcmp m, ?_, ?_⟩
    · rintro δ ⟨δ0, hδ0, -⟩; exact absurd hδ0 (Set.notMem_empty _)
    · rintro δ ⟨δ0, hδ0, -⟩; exact absurd hδ0 (Set.notMem_empty _)
  · exact exists_generator_at hV hU hBE hP hj t' hsep ηM Φ hfib b G βO hβ hlin

end Desingularization.SemistableReduction.RegularModels.HullDynamics
