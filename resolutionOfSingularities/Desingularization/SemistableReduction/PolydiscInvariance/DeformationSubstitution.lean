import Desingularization.SemistableReduction.PolydiscInvariance.LocalSubalgebraNonUnits
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.ScaledDirectionDictionary
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies
universe u

variable {k L : Type u} [Field k] [Field L] [Algebra k L]

theorem hasSubst_X_inl : HasSubst (fun _ : Unit => (X (Sum.inl ()) : MvPowerSeries (Unit ⊕ Unit) L)) :=
  hasSubst_of_constantCoeff_zero fun _ => by simp
theorem hasSubst_X_inr : HasSubst (fun _ : Unit => (X (Sum.inr ()) : MvPowerSeries (Unit ⊕ Unit) L)) :=
  hasSubst_of_constantCoeff_zero fun _ => by simp
theorem hasSubst_sumElim_X_of_constantCoeff_eq_zero (c : MvPowerSeries Unit L) (hc : constantCoeff c = 0) :
    HasSubst (Sum.elim (fun _ : Unit => (X () : MvPowerSeries Unit L)) (fun _ : Unit => c) :
      Unit ⊕ Unit → MvPowerSeries Unit L) :=
  hasSubst_of_constantCoeff_zero fun s => by cases s <;> simp [hc]

theorem hasCoeffsIn_X (z : Subalgebra k L) {σ : Type} (s : σ) : HasCoeffsIn (z : Set L) (X s : MvPowerSeries σ L) := by
  classical
  intro d; rw [coeff_X]; split_ifs
  · exact one_mem z
  · exact zero_mem z

theorem hasCoeffsIn_subst (hA : CoeffSpanProperties k) {σ τ : Type} [Finite σ] (z : Subalgebra k L) (a : σ → MvPowerSeries τ L)
    (ha : ∀ s, HasCoeffsIn (z : Set L) (a s) ∧ constantCoeff (a s) = 0) (F : MvPowerSeries σ L)
    (hF : HasCoeffsIn (z : Set L) F) : HasCoeffsIn (z : Set L) (subst a F) := by
  have := hA.coefIn_subst (R := z) (S := {(1:L)}) (c := a) (F := F) ha (by rwa [spanIn_singleton_one])
  rwa [spanIn_singleton_one] at this

theorem hasCoeffsIn_mul (hA : CoeffSpanProperties k) {σ : Type} (z : Subalgebra k L) {F G : MvPowerSeries σ L}
    (hF : HasCoeffsIn (z : Set L) F) (hG : HasCoeffsIn (z : Set L) G) : HasCoeffsIn (z : Set L) (F * G) := by
  have := hA.coefIn_mul (R := z) (S := {(1:L)}) hF (by rwa [spanIn_singleton_one])
  rwa [spanIn_singleton_one] at this

theorem hasCoeffsIn_nonUnits_mul (hA : CoeffSpanProperties k) {σ : Type} (z : Subalgebra k L) (hz : IsLocalSubalgebra z) {F G : MvPowerSeries σ L}
    (hF : HasCoeffsIn (z : Set L) F) (hG : HasCoeffsIn (Desingularization.LogRegularModels.nonUnits z) G) : HasCoeffsIn (Desingularization.LogRegularModels.nonUnits z) (F * G) := by
  have := hA.coefIn_mul (R := z) (S := Desingularization.LogRegularModels.nonUnits z) hF (by rwa [spanIn_nonUnits hz])
  rwa [spanIn_nonUnits hz] at this

theorem constantCoeff_subst (hA : CoeffSpanProperties k) {σ τ : Type} [Fintype σ] (j : τ) (a : σ → MvPowerSeries τ L)
    (ha : ∀ s, constantCoeff (a s) = 0) (F : MvPowerSeries σ L) :
    constantCoeff (subst a F) = constantCoeff F :=
  (hA.subst_lin (k := k) F j ha).1

theorem exists_extension_sending_X_of_isDeformation (hA : CoeffSpanProperties k) (hB : DeformationExtensionProperties k) (φ : SeriesAlgHom k L Unit) (hφ : IsDeformation φ) (c : MvPowerSeries Unit L)
    (hc : constantCoeff c = 0) :
    ∃ E : MvPowerSeries Unit L →ₐ[k] MvPowerSeries Unit L, (∀ x, E (C x) = φ x) ∧ E (X ()) = c ∧
      (∀ F, constantCoeff (E F) = constantCoeff F) ∧
      ∀ z : Subalgebra k L, PreservesCoeffs φ z → HasCoeffsIn (z : Set L) c → ∀ F, HasCoeffsIn (z : Set L) F →
        HasCoeffsIn (z : Set L) (E F) := by
  let iL : MvPowerSeries Unit L →ₐ[L] MvPowerSeries (Unit ⊕ Unit) L := substAlgHom hasSubst_X_inl
  let iR : MvPowerSeries Unit L →ₐ[L] MvPowerSeries (Unit ⊕ Unit) L := substAlgHom hasSubst_X_inr
  let ev : MvPowerSeries (Unit ⊕ Unit) L →ₐ[L] MvPowerSeries Unit L := substAlgHom (hasSubst_sumElim_X_of_constantCoeff_eq_zero c hc)
  have hiL : ∀ F, iL F = subst _ F := fun F => by rw [coe_substAlgHom]
  have hiR : ∀ F, iR F = subst _ F := fun F => by rw [coe_substAlgHom]
  have hev : ∀ F, ev F = subst _ F := fun F => by rw [coe_substAlgHom]
  let φ' : SeriesAlgHom k L (Unit ⊕ Unit) := (iL.restrictScalars k).comp φ
  have hφ' : IsDeformation φ' := fun x => by
    change constantCoeff (iL (φ x)) = x
    rw [hiL, constantCoeff_subst hA (Sum.inl ()) _ (fun _ => by simp), hφ x]
  obtain ⟨θ, hθ, hθX, hθC, hθc, hθk⟩ := hB.til φ' hφ'
  refine ⟨((ev.restrictScalars k).comp θ.toAlgHom).comp (iR.restrictScalars k), ?_, ?_, ?_, ?_⟩
  · intro x
    have h1 : iR (C x) = C x := by
      have := iR.commutes x
      rwa [MvPowerSeries.algebraMap_apply, MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self,
        RingHom.id_apply] at this
    simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, AlgEquiv.coe_toAlgHom, h1, hθC]
    change ev (iL (φ x)) = φ x
    rw [hev, hiL, subst_comp_subst_apply hasSubst_X_inl (hasSubst_sumElim_X_of_constantCoeff_eq_zero c hc)]
    have : (fun _ : Unit => subst (Sum.elim (fun _ : Unit => (X () : MvPowerSeries Unit L)) (fun _ : Unit => c) :
      Unit ⊕ Unit → MvPowerSeries Unit L) (X (Sum.inl ()) : MvPowerSeries (Unit ⊕ Unit) L)) = X := by
      funext s; rw [subst_X (hasSubst_sumElim_X_of_constantCoeff_eq_zero c hc)]; rfl
    rw [this, subst_self]; rfl
  · simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, AlgEquiv.coe_toAlgHom]
    rw [hiR, subst_X hasSubst_X_inr, hθX, hev, subst_X (hasSubst_sumElim_X_of_constantCoeff_eq_zero c hc)]; rfl
  · intro F
    simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, AlgEquiv.coe_toAlgHom]
    rw [hev, constantCoeff_subst hA () _ (fun s => by cases s <;> simp [hc]), hθc, hiR,
      constantCoeff_subst hA (Sum.inr ()) _ (fun _ => by simp)]
  · intro z hz hcz F hF
    simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, AlgEquiv.coe_toAlgHom]
    rw [hev]
    refine hasCoeffsIn_subst hA z _ (fun s => by cases s <;> simp [hc, hcz, hasCoeffsIn_X]) _ ?_
    have hk : PreservesCoeffs φ' (z.toSubmodule.toAddSubgroup : Set L) := fun f hf => by
      change HasCoeffsIn (z : Set L) (iL (φ f))
      rw [hiL]; exact hasCoeffsIn_subst hA z _ (fun _ => ⟨hasCoeffsIn_X z _, by simp⟩) _ (hz f hf)
    refine (hθk (z.toSubmodule.toAddSubgroup) hk _).mpr ?_
    rw [hiR]; exact hasCoeffsIn_subst hA z _ (fun _ => ⟨hasCoeffsIn_X z _, by simp⟩) _ hF
theorem hasCoeffsIn_C (z : Subalgebra k L) {σ : Type} {f : L} (hf : f ∈ z) : HasCoeffsIn (z : Set L) (C f : MvPowerSeries σ L) := by
  classical
  intro d; rw [coeff_C]; split_ifs
  · exact hf
  · exact zero_mem z

theorem exists_hasCoeffsIn_eq_X_mul_of_constantCoeff_eq_zero (z : Subalgebra k L) {F : MvPowerSeries Unit L} (hF : HasCoeffsIn (z : Set L) F)
    (h0 : constantCoeff F = 0) : ∃ G, HasCoeffsIn (z : Set L) G ∧ F = X () * G := by
  obtain ⟨G, hG⟩ := (X_dvd_iff (s := ()) (φ := F)).mpr fun m hm => by
    have : m = 0 := by ext; exact hm
    subst this; rw [coeff_zero_eq_constantCoeff_apply, h0]
  refine ⟨G, fun d => ?_, hG⟩
  have := hF (Finsupp.single () 1 + d)
  rwa [hG, X, coeff_add_monomial_mul, one_mul] at this

theorem exists_isDeformation_multiplying_by_one_add (hA : CoeffSpanProperties k) (hB : DeformationExtensionProperties k) (φ θ : SeriesAlgHom k L Unit) (hφ : IsDeformation φ) (hθ : IsDeformation θ)
    (c : MvPowerSeries Unit L) (hc : constantCoeff c = 0) :
    ∃ ψ : SeriesAlgHom k L Unit, IsDeformation ψ ∧ (∀ x, θ x = C x → ψ x = φ x) ∧
      (∀ x, θ x = C x * (1 + X ()) → ψ x = φ x * (1 + c)) ∧
      ∀ z : Subalgebra k L, PreservesCoeffs φ z → HasCoeffsIn (z : Set L) c → PreservesCoeffs θ z →
        PreservesCoeffs ψ z ∧ (∀ f ∈ z, ∃ W, HasCoeffsIn (z : Set L) W ∧ ψ f = φ f + c * W) ∧
        (∀ m, MapsToUnitMultiple z θ m → ∃ W, HasCoeffsIn (z : Set L) W ∧ ψ m = φ m * (1 + c * W)) := by
  obtain ⟨E, hEC, hEX, hEc, hEk⟩ := exists_extension_sending_X_of_isDeformation hA hB φ hφ c hc
  refine ⟨E.comp θ, fun x => ?_, fun x hx => ?_, fun x hx => ?_, fun z hz hcz hθz => ⟨fun f hf => ?_, fun f hf => ?_, fun m hm => ?_⟩⟩
  · rw [AlgHom.comp_apply, hEc, hθ x]
  · rw [AlgHom.comp_apply, hx, hEC]
  · rw [AlgHom.comp_apply, hx, map_mul, map_add, map_one, hEC, hEX]
  · exact hEk z hz hcz _ (hθz f hf)
  · obtain ⟨G, hG, e⟩ := exists_hasCoeffsIn_eq_X_mul_of_constantCoeff_eq_zero z (F := θ f - C f) (fun d => by rw [map_sub]; exact sub_mem (hθz f hf d) (hasCoeffsIn_C z hf d))
      (by rw [map_sub, hθ f, constantCoeff_C, sub_self])
    refine ⟨E G, hEk z hz hcz G hG, ?_⟩
    rw [AlgHom.comp_apply, show θ f = C f + X () * G by rw [← e]; ring, map_add, map_mul, hEC, hEX]
  · obtain ⟨u, hu, hu1, hum⟩ := hm
    obtain ⟨G, hG, e⟩ := exists_hasCoeffsIn_eq_X_mul_of_constantCoeff_eq_zero z (F := u - 1)
      (fun d => by
        rw [map_sub, coeff_one]
        refine sub_mem (hu d) ?_
        split_ifs
        · exact one_mem z
        · exact zero_mem z)
      (by rw [map_sub, hu1, map_one, sub_self])
    refine ⟨E G, hEk z hz hcz G hG, ?_⟩
    rw [AlgHom.comp_apply, hum, show u = 1 + X () * G by rw [← e]; ring, map_mul, map_add, map_one, map_mul,
      hEC, hEX]
end Desingularization.SemistableReduction.CubeTranslations.ScaledDirectionDictionary
