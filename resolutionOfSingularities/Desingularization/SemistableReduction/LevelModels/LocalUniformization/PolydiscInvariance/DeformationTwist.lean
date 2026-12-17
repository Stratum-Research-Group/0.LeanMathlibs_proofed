import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.LocalSubalgebra
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.HomogeneousShiftDictionary
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u

variable {k L : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field L] [Algebra k L]

theorem hasSubst_X_inl : HasSubst (fun _ : Unit => (X (Sum.inl ()) : MvPowerSeries (Unit ⊕ Unit) L)) :=
  hasSubst_of_constantCoeff_zero fun _ => by simp

theorem hasSubst_X_inr : HasSubst (fun _ : Unit => (X (Sum.inr ()) : MvPowerSeries (Unit ⊕ Unit) L)) :=
  hasSubst_of_constantCoeff_zero fun _ => by simp

theorem hasSubst_sumElim_X (c : MvPowerSeries Unit L) (hc : constantCoeff c = 0) :
    HasSubst (Sum.elim (fun _ : Unit => (X () : MvPowerSeries Unit L)) (fun _ : Unit => c) :
      Unit ⊕ Unit → MvPowerSeries Unit L) :=
  hasSubst_of_constantCoeff_zero fun s => by cases s <;> simp [hc]

theorem hasCoeffsIn_X (z : Subalgebra vk.integer L) {σ : Type} (s : σ) : HasCoeffsIn (z : Set L) (X s : MvPowerSeries σ L) := by
  classical
  intro d
  rw [coeff_X]
  split_ifs
  · exact one_mem z
  · exact zero_mem z

theorem hasCoeffsIn_subst (hA : CoeffSpanProperties vk) {σ τ : Type} [Finite σ] (z : Subalgebra vk.integer L) (a : σ → MvPowerSeries τ L)
    (ha : ∀ s, HasCoeffsIn (z : Set L) (a s) ∧ constantCoeff (a s) = 0) (F : MvPowerSeries σ L)
    (hF : HasCoeffsIn (z : Set L) F) : HasCoeffsIn (z : Set L) (subst a F) := by
  have h := hA.coefIn_subst (R := z) (S := {(1:L)}) (c := a) (F := F) ha (by rwa [span_singleton_one])
  rwa [span_singleton_one] at h

theorem hasCoeffsIn_mul (hA : CoeffSpanProperties vk) {σ : Type} (z : Subalgebra vk.integer L) {F G : MvPowerSeries σ L}
    (hF : HasCoeffsIn (z : Set L) F) (hG : HasCoeffsIn (z : Set L) G) : HasCoeffsIn (z : Set L) (F * G) := by
  have h := hA.coefIn_mul (R := z) (S := {(1:L)}) hF (by rwa [span_singleton_one])
  rwa [span_singleton_one] at h

theorem hasCoeffsIn_nonunitsIn_mul (hA : CoeffSpanProperties vk) {σ : Type} (z : Subalgebra vk.integer L) (hz : IsLocalSubalgebra z) {F G : MvPowerSeries σ L}
    (hF : HasCoeffsIn (z : Set L) F) (hG : HasCoeffsIn (nonunitsIn z) G) : HasCoeffsIn (nonunitsIn z) (F * G) := by
  have h := hA.coefIn_mul (R := z) (S := nonunitsIn z) hF (by rwa [span_nonunitsIn hz])
  rwa [span_nonunitsIn hz] at h

theorem constantCoeff_subst (hA : CoeffSpanProperties vk) {σ τ : Type} [Fintype σ] (j : τ) (a : σ → MvPowerSeries τ L)
    (ha : ∀ s, constantCoeff (a s) = 0) (F : MvPowerSeries σ L) :
    constantCoeff (subst a F) = constantCoeff F :=
  (hA.subst_lin (k := k) F j ha).1

theorem exists_substAlgHom_of_isDeformationMap (hA : CoeffSpanProperties vk) (hB : PowerSeriesExtensionProperties vk) (φ : PowerSeriesHom vk L Unit) (hφ : IsDeformationMap φ) (c : MvPowerSeries Unit L)
    (hc : constantCoeff c = 0) :
    ∃ E : MvPowerSeries Unit L →ₐ[k] MvPowerSeries Unit L, (∀ x, E (C x) = φ x) ∧ E (X ()) = c ∧
      (∀ F, constantCoeff (E F) = constantCoeff F) ∧
      ∀ z : Subalgebra vk.integer L, MapsCoeffsInto φ z → HasCoeffsIn (z : Set L) c → ∀ F, HasCoeffsIn (z : Set L) F →
        HasCoeffsIn (z : Set L) (E F) := by
  let iL : MvPowerSeries Unit L →ₐ[L] MvPowerSeries (Unit ⊕ Unit) L := substAlgHom hasSubst_X_inl
  let iR : MvPowerSeries Unit L →ₐ[L] MvPowerSeries (Unit ⊕ Unit) L := substAlgHom hasSubst_X_inr
  let ev : MvPowerSeries (Unit ⊕ Unit) L →ₐ[L] MvPowerSeries Unit L := substAlgHom (hasSubst_sumElim_X c hc)
  have hiL : ∀ F, iL F = subst _ F := fun F => by rw [coe_substAlgHom]
  have hiR : ∀ F, iR F = subst _ F := fun F => by rw [coe_substAlgHom]
  have hev : ∀ F, ev F = subst _ F := fun F => by rw [coe_substAlgHom]
  let φ' : PowerSeriesHom vk L (Unit ⊕ Unit) := (iL.restrictScalars k).comp φ
  have hφ' : IsDeformationMap φ' := fun x => by
    change constantCoeff (iL (φ x)) = x
    rw [hiL, constantCoeff_subst hA (Sum.inl ()) _ (fun _ => by simp), hφ x]
  obtain ⟨θ, hθ, hθX, hθC, hθc, hθk⟩ := hB.til φ' hφ'
  refine ⟨((ev.restrictScalars k).comp θ.toAlgHom).comp (iR.restrictScalars k), ?_, ?_, ?_, ?_⟩
  · intro x
    have h1 : iR (C x) = C x := by
      have h := iR.commutes x
      rwa [MvPowerSeries.algebraMap_apply, MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self,
        RingHom.id_apply] at h
    simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, AlgEquiv.coe_toAlgHom, h1, hθC]
    change ev (iL (φ x)) = φ x
    rw [hev, hiL, subst_comp_subst_apply hasSubst_X_inl (hasSubst_sumElim_X c hc)]
    have h2 : (fun _ : Unit => subst (Sum.elim (fun _ : Unit => (X () : MvPowerSeries Unit L)) (fun _ : Unit => c) :
      Unit ⊕ Unit → MvPowerSeries Unit L) (X (Sum.inl ()) : MvPowerSeries (Unit ⊕ Unit) L)) = X := by
      funext s
      rw [subst_X (hasSubst_sumElim_X c hc)]
      rfl
    rw [h2, subst_self]
    rfl
  · simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, AlgEquiv.coe_toAlgHom]
    rw [hiR, subst_X hasSubst_X_inr, hθX, hev, subst_X (hasSubst_sumElim_X c hc)]
    rfl
  · intro F
    simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, AlgEquiv.coe_toAlgHom]
    rw [hev, constantCoeff_subst hA () _ (fun s => by cases s <;> simp [hc]), hθc, hiR,
      constantCoeff_subst hA (Sum.inr ()) _ (fun _ => by simp)]
  · intro z hz hcz F hF
    simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, AlgEquiv.coe_toAlgHom]
    rw [hev]
    refine hasCoeffsIn_subst hA z _ (fun s => by cases s <;> simp [hc, hcz, hasCoeffsIn_X]) _ ?_
    have hk : MapsCoeffsInto φ' (z.toSubmodule.toAddSubgroup : Set L) := fun f hf => by
      change HasCoeffsIn (z : Set L) (iL (φ f))
      rw [hiL]
      exact hasCoeffsIn_subst hA z _ (fun _ => ⟨hasCoeffsIn_X z _, by simp⟩) _ (hz f hf)
    refine (hθk (z.toSubmodule.toAddSubgroup) hk _).mpr ?_
    rw [hiR]
    exact hasCoeffsIn_subst hA z _ (fun _ => ⟨hasCoeffsIn_X z _, by simp⟩) _ hF

theorem hasCoeffsIn_C (z : Subalgebra vk.integer L) {σ : Type} {f : L} (hf : f ∈ z) : HasCoeffsIn (z : Set L) (C f : MvPowerSeries σ L) := by
  classical
  intro d
  rw [coeff_C]
  split_ifs
  · exact hf
  · exact zero_mem z

theorem exists_eq_X_mul_of_constantCoeff_eq_zero (z : Subalgebra vk.integer L) {F : MvPowerSeries Unit L} (hF : HasCoeffsIn (z : Set L) F)
    (h0 : constantCoeff F = 0) : ∃ G, HasCoeffsIn (z : Set L) G ∧ F = X () * G := by
  obtain ⟨G, hG⟩ := (X_dvd_iff (s := ()) (φ := F)).mpr fun m hm => by
    have hm0 : m = 0 := by ext; exact hm
    subst hm0
    rw [coeff_zero_eq_constantCoeff_apply, h0]
  refine ⟨G, fun d => ?_, hG⟩
  have h := hF (Finsupp.single () 1 + d)
  rwa [hG, X, coeff_add_monomial_mul, one_mul] at h

theorem exists_isDeformationMap_twist (hA : CoeffSpanProperties vk) (hB : PowerSeriesExtensionProperties vk) (φ θ : PowerSeriesHom vk L Unit) (hφ : IsDeformationMap φ) (hθ : IsDeformationMap θ)
    (c : MvPowerSeries Unit L) (hc : constantCoeff c = 0) :
    ∃ ψ : PowerSeriesHom vk L Unit, IsDeformationMap ψ ∧ (∀ x, θ x = C x → ψ x = φ x) ∧
      (∀ x, θ x = C x * (1 + X ()) → ψ x = φ x * (1 + c)) ∧
      ∀ z : Subalgebra vk.integer L, MapsCoeffsInto φ z → HasCoeffsIn (z : Set L) c → MapsCoeffsInto θ z →
        MapsCoeffsInto ψ z ∧ (∀ f ∈ z, ∃ W, HasCoeffsIn (z : Set L) W ∧ ψ f = φ f + c * W) ∧
        (∀ m, ScalesByUnit z θ m → ∃ W, HasCoeffsIn (z : Set L) W ∧ ψ m = φ m * (1 + c * W)) := by
  obtain ⟨E, hEC, hEX, hEc, hEk⟩ := exists_substAlgHom_of_isDeformationMap hA hB φ hφ c hc
  refine ⟨E.comp θ, fun x => ?_, fun x hx => ?_, fun x hx => ?_,
    fun z hz hcz hθz => ⟨fun f hf => ?_, fun f hf => ?_, fun m hm => ?_⟩⟩
  · rw [AlgHom.comp_apply, hEc, hθ x]
  · rw [AlgHom.comp_apply, hx, hEC]
  · rw [AlgHom.comp_apply, hx, map_mul, map_add, map_one, hEC, hEX]
  · exact hEk z hz hcz _ (hθz f hf)
  · obtain ⟨G, hG, e⟩ := exists_eq_X_mul_of_constantCoeff_eq_zero z (F := θ f - C f)
      (fun d => by rw [map_sub]; exact sub_mem (hθz f hf d) (hasCoeffsIn_C z hf d))
      (by rw [map_sub, hθ f, constantCoeff_C, sub_self])
    refine ⟨E G, hEk z hz hcz G hG, ?_⟩
    rw [AlgHom.comp_apply, show θ f = C f + X () * G by rw [← e]; ring, map_add, map_mul, hEC, hEX]
  · obtain ⟨u, hu, hu1, hum⟩ := hm
    obtain ⟨G, hG, e⟩ := exists_eq_X_mul_of_constantCoeff_eq_zero z (F := u - 1)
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

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.HomogeneousShiftDictionary
