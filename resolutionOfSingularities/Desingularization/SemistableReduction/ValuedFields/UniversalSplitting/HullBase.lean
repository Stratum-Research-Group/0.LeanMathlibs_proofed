import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.UniversalSplitting.HullLift
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.ReductionSetup
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.NormalizedPreArc
import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.SemistableModelProperties
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.NormalHullTransfer
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.HullDynamics Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

section
variable {k : Type u} [Field k] {p : ℕ}

lemma iso_symm {Q Q' : Type u} [NormedField Q] [NormedField Q'] [Algebra k Q] [Algebra k Q']
    (e : Q ≃ₐ[k] Q') (he : ∀ x, ‖e x‖ = ‖x‖) (x : Q') : ‖e.symm x‖ = ‖x‖ := by
  have h := he (e.symm x)
  rw [AlgEquiv.apply_symm_apply] at h
  exact h.symm

lemma isIntegral_map {Q Q' : Type u} [NormedField Q] [NormedField Q'] {m : ℕ} (f : Q →+* Q')
    (hf : ∀ x, ‖f x‖ = ‖x‖) {g : series m Q} (hg : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral g ∧ constantCoeff g = 0) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (map f g) ∧ constantCoeff (map f g) = 0 :=
  ⟨fun I => by rw [coeff_map, hf]; exact hg.1 I, by simp [hg.2]⟩

theorem hull_base [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] [Fact p.Prime] [CharP k p]
    (hInitialDataBaseChange : initialDataBaseChange k p) (hJacobian : JacobianHypothesis k p) (hCC : FiberConnectedComponents k p) (hHull : AffineSemistableModels.ConvexHullProperty k p)
    (hFV : HullDynamics.fiberVolume k p) (hFH : HullDynamics.fiberHom k)
    {K P : Type u} [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P]
    (v : Valuation K ℝ≥0) (η : K →ₐ[k] P) (n : ℕ) (t : Fin n → K) (s j : ℕ) (hj : j + 1 ≤ n)
    (hη : ∀ g, ‖η g‖ = v g) (hfr : Frame k p v t s) (hsj : s ≤ j)
    (Y : ChartDatum p η t (j + 1) hj .flat) (F : OrthogonalFrame Y.T.toReductionSetting) (Δ : ReductionData F) (hW : Δ.IsWound)
    (W : FlowDatum Y) (Z : InitialData W) (y : Fin (n - j) → K) (Ψ : K →ₐ[k] series (n - j) P)
    (hG : HasGoodFibers W y Ψ) :
    ∃ (Z' : InitialData W) (E' : FieldExtensionData k Z.E.Q) (e : Z'.E.Q ≃ₐ[k] E'.Q)
      (H : NormalHull (E'.i.comp (Z.E.i.comp η)) ⊤ (chartBasis k t j) (n - j)) (c d : Fin (n - j) → series (n - j) Z'.E.Q),
      (∀ x, ‖e x‖ = ‖x‖) ∧ (∀ h, e.symm ((E'.i.comp (Z.E.i.comp η)) h) = (Z'.E.i.comp η) h) ∧
      (∀ l, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (c l) ∧ constantCoeff (c l) = 0) ∧ (∀ l, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (d l) ∧ constantCoeff (d l) = 0) ∧
      (∀ l, subst c (d l) = X l) ∧
      ∀ h : K, subst d (map (Z'.E.i : P →+* Z'.E.Q) (Ψ h)) = map (e.symm : E'.Q →+* Z'.E.Q) (H.ex ⟨h, trivial⟩) := by
  have hbig : LargeAction k P := Y.T.big
  obtain ⟨hy, hF, hI⟩ := hG
  set η₂ : K →ₐ[k] Z.E.Q := Z.E.i.comp η with hη₂d
  have hη₂ : ∀ g, ‖η₂ g‖ = v g := fun g => by simp [η₂, Z.E.iso, hη]
  obtain ⟨Ψ₂, hΨ₂, hF₂⟩ := (hFV K P (n - j) (chartBasis k t j) y η Ψ hbig hy hF).1 Z.E.Q Z.E.i Z.E.iso
  set φ := (IntermediateField.topEquiv (F := k) (E := K)) with hφ
  have hcompη : η₂.comp ((⊤ : IntermediateField k K).val.comp φ.symm.toAlgHom) = η₂ :=
    AlgHom.ext fun h => by simp [φ]
  have hPoly := SeparableFiberModel.exists_polynomial_of_isFiber hFH η₂ ⊤ (chartBasis k t j) φ (chartBasis k t j) y Ψ₂ Z.E.big le_top
    (fun h => Iff.rfl) hy (by rw [hcompη]; exact hF₂)
  obtain ⟨z, hz, hzind⟩ := hJacobian K P v η n t s j hj hη hfr hsj Y F Δ hW W Z y Ψ ⟨hy, hF, hI⟩
  have hr : Set.range ⇑(Ψ₂.comp φ.toAlgHom) = Set.range fun h => map (Z.E.i : P →+* Z.E.Q) (Ψ h) := by
    ext f; constructor
    · rintro ⟨h, rfl⟩; exact ⟨h.1, by simp [hΨ₂, φ]⟩
    · rintro ⟨h, rfl⟩; exact ⟨φ.symm h, by simp [hΨ₂, φ]⟩
  have hJP : JacobianProperty (Ψ₂.comp φ.toAlgHom) :=
    ⟨z, fun l => ⟨by rw [hr]; exact span_sub _ _ (hz l).1, (hz l).2⟩, hzind⟩
  have hts : ∀ m : basisSet n s, t m.1 ∈ chartBasis k t j := fun m =>
    IntermediateField.subset_adjoin k _ ⟨m.1, lt_of_lt_of_le m.2 hsj, rfl⟩
  have hChartCompatibility : ChartCompatibility η₂ (Ψ₂.comp φ.toAlgHom) := by
    intro h hh I hI
    exact hCC K Z.E.Q v n s t (chartBasis k t j) η₂ (Fin (n - j)) Ψ₂ hfr.gr hη₂ hts hF₂.ctr (h : K)
      (fun e => hh (Subtype.ext e)) I hI
  obtain ⟨E', H, Ψh, hΨh, hOv⟩ := hHull K Z.E.Q v η₂ hfr.vff hfr.thick hη₂ Z.E.big ⊤ (chartBasis k t j) 0 (n - j)
    (Ψ₂.comp φ.toAlgHom) (fun g => IntermediateField.mem_top) hPoly hJP hChartCompatibility
  obtain ⟨Z', e, he, hei, -⟩ := hInitialDataBaseChange K P v η n t s j hj hη hfr hsj Y W Z E'
  have hes : ∀ x, ‖e.symm x‖ = ‖x‖ := iso_symm e he
  have hei' : ∀ x, e.symm (E'.i (Z.E.i x)) = Z'.E.i x := fun x => by
    rw [← hei, AlgEquiv.symm_apply_apply]
  have hη' : ∀ h, e.symm ((E'.i.comp (Z.E.i.comp η)) h) = (Z'.E.i.comp η) h := fun h => by
    simp only [AlgHom.comp_apply, hei']
  obtain ⟨c, hcA, hc0, hcH⟩ := hOv
  haveI : CompleteSpace E'.Q := SeriesComposition.completeSpace_of_sphericallyComplete E'.big.sph
  obtain ⟨d₀, hd₀, hcd₀, hd₀c⟩ := inv_sub hcA hc0
  have hHex : ∀ h : K, H.ex ⟨h, trivial⟩ =
      subst d₀ (map (E'.i : Z.E.Q →+* E'.Q) (map (Z.E.i : P →+* Z.E.Q) (Ψ h))) := by
    intro h
    rw [← subst_inv hc0 (fun l => (hd₀ l).2) hd₀c (H.ex ⟨h, trivial⟩), hcH, hΨh]
    simp [hΨ₂, φ]
  refine ⟨Z', E', e, H, fun l => map (e.symm : E'.Q →+* Z'.E.Q) (c l),
    fun l => map (e.symm : E'.Q →+* Z'.E.Q) (d₀ l), he, hη',
    fun l => isIntegral_map _ hes ⟨(hcA.1 l).1, hc0 l⟩, fun l => isIntegral_map _ hes (hd₀ l), fun l => ?_, fun h => ?_⟩
  · rw [← map_subst (hasSubst_of_constantCoeff_zero hc0), hcd₀, map_X]
  · rw [hHex, map_subst (hasSubst_of_constantCoeff_zero fun l => (hd₀ l).2)]
    congr 1
    ext I
    simp [coeff_map, hei']

end

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.NormalHullTransfer
