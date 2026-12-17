import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.RescaleHom
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.Rescaling
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AffineSemistableModels Desingularization.SemistableReduction.RegularModels.UniversalSplitting Desingularization.SemistableReduction.RegularModels.HullDynamics Desingularization.SemistableReduction.RegularModels.UniversalSplitting.ArcZeroSet

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}
  {Y : ChartDatum p η t (j + 1) hj .flat} {W : FlowDatum Y} {Z : InitialData W}
  {T : Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ReductionSetting p (Z.E.i.comp η) n 1 (j + 1)} (hT : Z.CompatibleSetting T)
  {ψ : subalgebra T →+* PowerSeries Z.E.Q} {τ : Fin n → PowerSeries Z.E.Q}
  (hψ0 : ∀ y, PowerSeries.constantCoeff (ψ y) = y)
  (hτ : ∀ m, PowerSeries.constantCoeff (τ m) = 0)

def residueAlgebraMap : Y.T.K' →+* subalgebra T := Z.κ.codRestrict (subalgebra T) (kappa_mem_integralClosure hT)

def residueNorm : Y.T.K' →+* Z.N :=
  Z.κ.codRestrict Z.N.toSubring (fun x => mem_ideal_of_mem_integralSubring hT (kappa_mem_integralClosure hT x))

include hψ0 hτ

theorem rescale_residueField [Fact p.Prime] [CharP Z.E.Q p] (hrep : ∀ h, ψ (etaAlgHom T h) = subst τ (T.Φ h))
    (tt : Fin (j + 1) → Y.T.K') (htt : ∀ m, (tt m : P) = η (t (Fin.castLE hj m)))
    (hdec : ∀ x : Y.T.K', ∃ c : (Fin (j + 1) → Fin p) → Y.T.K', x = ∑ I, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.monomial tt I * c I ^ p) :
    ∀ x, ψ (residueAlgebraMap hT x) = restrictionHom hT hψ0 hτ (residueNorm hT x) := by
  have hdec' : ∀ x : Y.T.K', ∃ c : (Fin (j + 1) → Fin p) → Y.T.K',
      x = ∑ I, (∏ m, tt m ^ (I m : ℕ)) * c I ^ p := fun x => by simpa [Desingularization.SemistableReduction.RegularModels.AdditiveCurves.monomial] using hdec x
  have hu : ∀ m, (ψ.comp (residueAlgebraMap hT)) (tt m) = ((restrictionHom hT hψ0 hτ).comp (residueNorm hT)) (tt m) := by
    intro m
    by_cases hm : m = Fin.last j
    · subst hm
      have htl : tt (Fin.last j) = ⟨η (pointSection t hj), shift_mem (Y := Y)⟩ := Subtype.ext (htt _)
      have hA : residueAlgebraMap hT (tt (Fin.last j)) =
          etaAlgHom T (pointSection t hj) - ⟨_, scalar_mem_integralSubring hT⟩ * baseAlgebra hT := by
        apply Subtype.ext
        simp only [residueAlgebraMap, RingHom.codRestrict_apply, htl, kappa_shift]
        simp [baseAlgebra]
      have hN : residueNorm hT (tt (Fin.last j)) =
          ⟨_, mem_ideal_of_mem_integralSubring hT (eta_mem_subalgebra T (pointSection t hj))⟩ -
            ⟨_, mem_ideal_of_mem_integralSubring hT (scalar_mem_integralSubring hT)⟩ * Z.b₀ := by
        apply Subtype.ext
        simp only [residueNorm, RingHom.codRestrict_apply, htl, kappa_shift]
        simp
      simp only [RingHom.comp_apply]
      rw [hA, hN, map_sub, map_mul, map_sub, map_mul, subst_apply_scalar hT hψ0 hτ, rescaleHom_apply_scalar hT hψ0 hτ, hrep,
        rescaleHom_apply, rescale_apply_generator hT hψ0 hτ, rescaleHom_apply, rescale_apply_basePoint hT hψ0 hτ]
    · have hmj : (m : ℕ) < j := lt_of_le_of_ne (Nat.lt_succ_iff.1 m.2) (fun h => hm (Fin.ext h))
      have hmem : t (Fin.castLE hj m) ∈ chartBasis k t j :=
        IntermediateField.subset_adjoin k _ ⟨Fin.castLE hj m, by simpa using hmj, rfl⟩
      have hk := kappa_zero Z (tt m) _ hmem (htt m)
      have hA : residueAlgebraMap hT (tt m) = etaAlgHom T (t (Fin.castLE hj m)) := by
        apply Subtype.ext
        simp only [residueAlgebraMap, RingHom.codRestrict_apply, hk, htt, coe_eta, AlgHom.comp_apply]
      have hN : residueNorm hT (tt m) = ⟨_, mem_ideal_of_mem_integralSubring hT (eta_mem_subalgebra T (t (Fin.castLE hj m)))⟩ := by
        apply Subtype.ext
        simp only [residueNorm, RingHom.codRestrict_apply, hk, htt]
        simp
      simp only [RingHom.comp_apply]
      rw [hA, hN, hrep, rescaleHom_apply, rescale_apply_generator hT hψ0 hτ]
  have hc : ∀ x, constantCoeff ((ψ.comp (residueAlgebraMap hT)) x) = constantCoeff (((restrictionHom hT hψ0 hτ).comp (residueNorm hT)) x) := by
    intro x
    simp only [RingHom.comp_apply]
    rw [show constantCoeff (ψ (residueAlgebraMap hT x)) = PowerSeries.constantCoeff (ψ (residueAlgebraMap hT x)) from rfl, hψ0,
      show constantCoeff (restrictionHom hT hψ0 hτ (residueNorm hT x)) = PowerSeries.constantCoeff (restrictionHom hT hψ0 hτ (residueNorm hT x))
        from rfl, rescaleHom_apply, rescale_const hT hψ0 hτ]
    rfl
  have key := Desingularization.SemistableReduction.RegularModels.UniversalSplitting.FlowTrajectory.eq_of_pBasis (τ := Unit) (R := Z.E.Q) p tt hdec' _ _ hu hc
  intro x
  exact RingHom.congr_fun key x

lemma norm_rescaleHom_le (hl1 : ∀ s, IntegralityCondition (leadingLinear hT ψ τ s)) (w : Z.N) (m : ℕ) :
    ‖PowerSeries.coeff m (restrictionHom hT hψ0 hτ w)‖ ≤ ‖(w : Z.E.Q)‖ := by
  rw [rescaleHom_apply]
  have hg := bound_subst zero_lt_one zero_le_one (norm_nonneg _) (leadingTerm_apply_zero hT hψ0 hτ)
    (gaussNorm_eq_one_of_isIntegral hl1) (G := Z.taylorExpansion w) (fun I => by rw [one_pow, mul_one]; exact Z.taylorExpansion_le w I)
  simpa using hg m

theorem rescale_mem_integralSubring [Fact p.Prime] [CharP Z.E.Q p] (hrep : ∀ h, ψ (etaAlgHom T h) = subst τ (T.Φ h))
    (tt : Fin (j + 1) → Y.T.K') (htt : ∀ m, (tt m : P) = η (t (Fin.castLE hj m)))
    (hdec : ∀ x : Y.T.K', ∃ c : (Fin (j + 1) → Fin p) → Y.T.K', x = ∑ I, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.monomial tt I * c I ^ p)
    (hψle : ∀ y m, ‖PowerSeries.coeff m (ψ y)‖ ≤ ‖(y : Z.E.Q)‖) (hl1 : ∀ s, IntegralityCondition (leadingLinear hT ψ τ s))
    (y : subalgebra T) : ψ y = restrictionHom hT hψ0 hτ ⟨y, mem_ideal_of_mem_integralSubring hT y.2⟩ := by
  set S := Subring.closure ((T.K' : Set Z.E.Q) ∪ Set.range (Z.E.i.comp η)) with hS
  have hle : S ≤ subalgebra T := Subring.le_topologicalClosure _
  have key : ∀ z (hz : z ∈ S), ψ ⟨z, hle hz⟩ = restrictionHom hT hψ0 hτ ⟨z, mem_ideal_of_mem_integralSubring hT (hle hz)⟩ := by
    intro z hz
    induction hz using Subring.closure_induction with
    | mem x hx =>
      rcases hx with hx | ⟨h, rfl⟩
      · rw [hT.K'] at hx
        obtain ⟨x', rfl⟩ := hx
        exact rescale_residueField hT hψ0 hτ hrep tt htt hdec x'
      · exact (hrep h).trans (by rw [rescaleHom_apply, rescale_apply_generator hT hψ0 hτ])
    | zero => exact (map_zero ψ).trans (map_zero _).symm
    | one => exact (map_one ψ).trans (map_one _).symm
    | add x y hx hy ihx ihy =>
      show ψ (⟨x, hle hx⟩ + ⟨y, hle hy⟩) = restrictionHom hT hψ0 hτ (⟨x, mem_ideal_of_mem_integralSubring hT (hle hx)⟩ + ⟨y, mem_ideal_of_mem_integralSubring hT (hle hy)⟩)
      rw [map_add, map_add, ihx, ihy]
    | neg x hx ihx =>
      show ψ (-⟨x, hle hx⟩) = restrictionHom hT hψ0 hτ (-⟨x, mem_ideal_of_mem_integralSubring hT (hle hx)⟩)
      rw [map_neg, map_neg, ihx]
    | mul x y hx hy ihx ihy =>
      show ψ (⟨x, hle hx⟩ * ⟨y, hle hy⟩) = restrictionHom hT hψ0 hτ (⟨x, mem_ideal_of_mem_integralSubring hT (hle hx)⟩ * ⟨y, mem_ideal_of_mem_integralSubring hT (hle hy)⟩)
      rw [map_mul, map_mul, ihx, ihy]
  ext m
  rw [← sub_eq_zero, ← norm_le_zero_iff]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hy : (y : Z.E.Q) ∈ closure (S : Set Z.E.Q) := y.2
  obtain ⟨b, hb, hdist⟩ := Metric.mem_closure_iff.1 hy ε hε
  have hb' := key b hb
  set yb : subalgebra T := y - ⟨b, hle hb⟩ with hyb
  have e1 : ψ y = ψ yb + ψ ⟨b, hle hb⟩ := by rw [← map_add, hyb, sub_add_cancel]
  have e2 : restrictionHom hT hψ0 hτ ⟨y, mem_ideal_of_mem_integralSubring hT y.2⟩ =
      restrictionHom hT hψ0 hτ ⟨yb, mem_ideal_of_mem_integralSubring hT yb.2⟩ + restrictionHom hT hψ0 hτ ⟨b, mem_ideal_of_mem_integralSubring hT (hle hb)⟩ := by
    rw [← map_add]; congr 1; apply Subtype.ext; simp [hyb]
  rw [e1, e2, hb', map_add, map_add, add_sub_add_right_eq_sub, zero_add]
  have hn : ‖(yb : Z.E.Q)‖ ≤ ε := by
    rw [hyb]; simpa [dist_eq_norm] using hdist.le
  exact (norm_sub_le _ _).trans (max_le ((hψle yb m).trans hn)
    ((norm_rescaleHom_le hT hψ0 hτ hl1 _ m).trans hn))

end

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.Rescaling
