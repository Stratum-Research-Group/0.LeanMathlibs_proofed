import Desingularization.SemistableReduction.ValuedFields.UniversalSplitting.TranscendenceDegree
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.NormalHullTransfer
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.HullDynamics Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}
  {Y : ChartDatum p η t (j + 1) hj .flat} {W : FlowDatum Y}

lemma lift_field (Z : InitialData W) (T : Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ReductionSetting p (Z.E.i.comp η) n 1 (j + 1)) (hT : Z.CompatibleSetting T) {m : ℕ}
    (Ψ : K → series m Z.E.Q) (l : Fin n ⊕ Fin 1 → series m Z.E.Q) (hl : Z.IsLift Ψ l) (h : K) :
    subst l (T.taylorExpansion ⟨(Z.E.i.comp η) h, T.L_le h⟩) = Ψ h := by
  have hx : ((Z.E.i.comp η) h) ∈ Z.N := hT.KK ▸ T.L_le h
  rw [hT.taylorExpansion _ ⟨_, hx⟩ rfl]
  exact hl.2.1 h ⟨_, hx⟩ rfl

lemma lift_spec (Z : InitialData W) (T : Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ReductionSetting p (Z.E.i.comp η) n 1 (j + 1)) (hT : Z.CompatibleSetting T) {m : ℕ}
    (Ψ : K → series m Z.E.Q) (l : Fin n ⊕ Fin 1 → series m Z.E.Q) (hl : Z.IsLift Ψ l) (i : Fin (j + 1)) :
    subst l (T.st i) = (0 : series m Z.E.Q) := by
  have hx : ((T.u i : T.K') : Z.E.Q) ∈ Z.N := hT.KK ▸ T.le₂ (T.u i).2
  have hs : HasSubst l := hasSubst_of_constantCoeff_zero fun a => (hl.1 a).2
  rw [T.st_eq, ← coe_substAlgHom hs, map_sub, coe_substAlgHom hs, hT.taylorExpansion _ ⟨_, hx⟩ rfl,
    hl.2.2.1 (Y.T.u i) ⟨_, hx⟩ (hT.u i), subst_C]
  simp

end

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q] {m : ℕ}

lemma span_subst (F : Subfield Q) {ι : Type*} (g : ι → series m Q) {d : Fin m → series m Q}
    (hd : ∀ l, constantCoeff (d l) = 0) {x : series m Q} (hx : x ∈ Submodule.span F (Set.range g)) :
    subst d x ∈ Submodule.span F (Set.range fun i => subst d (g i)) := by
  have hs : HasSubst d := hasSubst_of_constantCoeff_zero hd
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    exact Submodule.subset_span ⟨i, rfl⟩
  | zero => rw [← coe_substAlgHom hs, map_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb =>
    rw [← coe_substAlgHom hs, map_add, coe_substAlgHom hs]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha =>
    have : subst d (c • a) = c • subst d a := by
      show subst d ((c : Q) • a) = (c : Q) • subst d a
      rw [← coe_substAlgHom hs, map_smul]
    rw [this]; exact Submodule.smul_mem _ _ ha

lemma algebraicIndependent_hull (F : Subfield Q) {ι : Type*} (g ex : ι → series m Q) {c d z : Fin m → series m Q}
    (hc : ∀ l, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (c l) ∧ constantCoeff (c l) = 0) (hd : ∀ l, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (d l) ∧ constantCoeff (d l) = 0)
    (hcd : ∀ l, subst c (d l) = X l) (hdex : ∀ i, subst d (g i) = ex i)
    (hz : ∀ l, z l ∈ Submodule.span F (Set.range g) ∧ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (z l))
    (hind : ∀ (G : MvPolynomial (Fin m) Q) I, ∃ I', ‖G.coeff I‖ ≤ ‖coeff I' (MvPolynomial.aeval z G)‖) :
    ∃ y : Fin m → series m Q, (∀ l, y l ∈ Submodule.span F (Set.range ex) ∧ IntegralityCondition (y l)) ∧
      ∀ (G : MvPolynomial (Fin m) Q) I, ‖G.coeff I‖ ≤ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (MvPolynomial.aeval y G) := by
  obtain ⟨h1, h2⟩ := algebraicIndependent_trans hc hd hcd (fun l => (hz l).2) hind
  refine ⟨fun l => subst d (z l), fun l => ⟨?_, h1 l⟩, h2⟩
  have := span_subst F g (fun s => (hd s).2) (hz l).1
  rwa [show (fun i => subst d (g i)) = ex from funext hdex] at this

end

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.NormalHullTransfer
