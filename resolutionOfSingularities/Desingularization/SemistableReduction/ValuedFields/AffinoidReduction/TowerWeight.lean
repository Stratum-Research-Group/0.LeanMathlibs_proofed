import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.ResidueFieldTaylorExpansion
import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.TaylorShiftIsometry
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.InvariantSubfields
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.UniversalSplitting.JacobianInverse Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.RenameSurjectivity

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : ChartPredatum p ι t j} {hj : j ≤ n}
  {w₀ : Fin j → series j P} {E : FieldExtensionData k P}

lemma hasBoundedCoeffs_liftVars (hj : j ≤ n) {g : series j P} (hg : IsBounded g) : IsBounded (chartLift hj g) :=
  hasBoundedCoeffs_rename (Fin.castLE_injective hj) hg

lemma liftVars_eq_rename (hj : j ≤ n) (g : series j P) : chartLift hj g = rename (baseEmbedding hj) g := lift_eq hj g

theorem weight_of_tower [Fact p.Prime] [CharP k p] (hTT : taylorTower.{u} p) (L : FieldTower S₀ hj w₀ E)
    (tay : L.KK →+* MvPowerSeries (Fin n ⊕ Fin 0) E.Q)
    (c : Fin n → MvPowerSeries (Fin n ⊕ Fin 0) E.Q) (hc0 : ∀ m, constantCoeff (c m) = 0)
    (tayj : L.KKj →+* series n E.Q) (hjc : ∀ x, constantCoeff (tayj x) = x)
    (hct : ∀ (x : L.KKj) (hx : (x : E.Q) ∈ L.KK), tay ⟨x, hx⟩ = subst c (tayj x))
    (hgen : ∀ (f g : L.O) I, (g : series n P) = hasseDeriv I f → MvPowerSeries.coeff I (tayj ⟨L.ξ f, L.O_le f⟩) = L.ξ g)
    (hw₀i : ∀ i, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (w₀ i)) :
    ∃ w : Fin j → series j E.Q,
      (∀ i, tay ⟨L.u i, L.le₂ (L.u i).2⟩ - C ((L.u i : L.K') : E.Q) = subst c (chartLift hj (w i))) ∧
      (∀ r, HullDynamics.IsTower p r w₀ → HullDynamics.IsTower p r w) ∧ (∀ i, constantCoeff (w i) = 0) ∧
      ∀ i, IntegralityCondition (w i) := by
  classical
  have hw₀ : ∀ i, IsBounded (w₀ i) := fun i => ⟨1, hw₀i i⟩
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have hs : HasSubst c := hasSubst_of_constantCoeff_zero hc0
  let fu : Fin j → L.O := fun i => ⟨chartLift hj (w₀ i), (L.O_eq _).2 (hasBoundedCoeffs_liftVars hj (hw₀ i))⟩
  let T : Fin j → series n E.Q := fun i => tayj ⟨L.ξ (fu i), L.O_le _⟩ - C (L.ξ (fu i))
  have hTcoef : ∀ i (I : Fin n →₀ ℕ), I ≠ 0 → (g : L.O) → (g : series n P) = hasseDeriv I (chartLift hj (w₀ i)) →
      MvPowerSeries.coeff I (T i) = L.ξ g := by
    intro i I hI g hg
    simp only [T, map_sub, coeff_C, if_neg hI, sub_zero]
    exact hgen (fu i) g I hg
  have honly : ∀ i, SupportedIn {m : Fin n | (m : ℕ) < j} (T i) := by
    intro i I hI m hm
    by_contra hc
    apply hI
    have hI0 : I ≠ 0 := by rintro rfl; simp at hm
    have hb : IsBounded (hasseDeriv I (chartLift hj (w₀ i))) := LayerAction.hasBoundedCoeffs_hasseDeriv I (hasBoundedCoeffs_liftVars hj (hw₀ i))
    rw [hTcoef i I hI0 ⟨_, (L.O_eq _).2 hb⟩ rfl]
    have h0 : hasseDeriv I (chartLift hj (w₀ i)) = 0 := by
      apply hasseDeriv_eq_zero_of_vars_subset _ I m hm hc
      rw [liftVars_eq_rename]; exact vars_subset_rename hj _
    have e : (⟨hasseDeriv I (chartLift hj (w₀ i)), (L.O_eq _).2 hb⟩ : L.O) = 0 := Subtype.ext h0
    rw [e, map_zero]
  let w : Fin j → series j E.Q := fun i => killCompl (baseEmbedding hj) (T i)
  have hupw : ∀ i, chartLift hj (w i) = T i := fun i => by
    rw [liftVars_eq_rename]; exact rename_restrictToVars hj (honly i)
  have hw0 : ∀ m, constantCoeff (w m) = 0 := by
    intro m
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_killCompl, Finsupp.embDomain_zero,
      coeff_zero_eq_constantCoeff_apply]
    simp only [T, map_sub, hjc, constantCoeff_C, sub_self]
  have hwint : ∀ m, IntegralityCondition (w m) := by
    intro m I
    by_cases hI : I = 0
    · subst hI
      rw [coeff_zero_eq_constantCoeff_apply, hw0, norm_zero]; exact zero_le_one
    have hI' : Finsupp.embDomain (baseEmbedding hj) I ≠ 0 := by rwa [Ne, Finsupp.embDomain_eq_zero]
    have hb : IsBounded (hasseDeriv (Finsupp.embDomain (baseEmbedding hj) I) (chartLift hj (w₀ m))) :=
      LayerAction.hasBoundedCoeffs_hasseDeriv _ (hasBoundedCoeffs_liftVars hj (hw₀ m))
    show ‖MvPowerSeries.coeff I (killCompl (baseEmbedding hj) (T m))‖ ≤ 1
    rw [coeff_killCompl, hTcoef m _ hI' ⟨_, (L.O_eq _).2 hb⟩ rfl, L.ξ_iso]
    refine SeriesComposition.supNorm_le zero_le_one fun J => TaylorIsomorphism.norm_coeff_hasseDeriv_le _ _ fun K => ?_
    exact norm_coeff_rename_le (Fin.castLE_injective hj) K zero_le_one (hw₀i m)
  refine ⟨w, fun i => ?_, fun r hr => ?_, hw0, hwint⟩
  · have hu : (L.u i : E.Q) = L.ξ (fu i) := L.u_eq i (fu i) rfl
    have e1 : (⟨(L.u i : E.Q), L.le₂ (L.u i).2⟩ : L.KK) = ⟨L.ξ (fu i), by rw [← hu]; exact L.le₂ (L.u i).2⟩ :=
      Subtype.ext hu
    rw [e1, hct ⟨L.ξ (fu i), L.O_le _⟩, hupw, hu]
    simp only [T, subst_sub hs, subst_C]
  · let upH : SeriesComposition.bounded (Fin j) P →+* L.O :=
      ((rename (baseEmbedding hj)).toRingHom.comp (SeriesComposition.bounded (Fin j) P).val.toRingHom).codRestrict L.O
        (fun f => (L.O_eq _).2 (by
          show IsBounded (rename (baseEmbedding hj) (f : series j P))
          rw [← liftVars_eq_rename]; exact hasBoundedCoeffs_liftVars hj f.2))
    let ξj : SeriesComposition.bounded (Fin j) P →+* E.Q := L.ξ.comp upH
    have hupH : ∀ f, (upH f : series n P) = chartLift hj (f : series j P) := fun f => by
      rw [liftVars_eq_rename]; rfl
    have hiso : ∀ f : SeriesComposition.bounded (Fin j) P, ‖ξj f‖ = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (f : series j P) := by
      intro f
      show ‖L.ξ (upH f)‖ = _
      rw [L.ξ_iso, hupH]
      exact supNorm_rename (Fin.castLE_injective hj) f.2
    refine hTT j P E.Q (SeriesComposition.bounded (Fin j) P) ξj (fun f => SeriesComposition.mem_bounded) hiso r w₀ w hr
      hw0 (fun m I f hI hf => ?_)
    · rw [coeff_killCompl]
      have hI' : Finsupp.embDomain (baseEmbedding hj) I ≠ 0 := by
        rwa [Ne, Finsupp.embDomain_eq_zero]
      apply hTcoef m _ hI' (upH f)
      rw [hupH, hf, liftVars_eq_rename, liftVars_eq_rename, hasseDeriv_rename]
end

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.InvariantSubfields
