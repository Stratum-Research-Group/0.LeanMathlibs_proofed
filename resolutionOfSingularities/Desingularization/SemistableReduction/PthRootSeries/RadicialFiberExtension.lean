import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.PthRootSeries.RadicalCoordinates
import Desingularization.SemistableReduction.PthRootSeries.PthPowerApproximation
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.UniversalPolydiscs IntermediateField Desingularization.SemistableReduction.ArtinSchreierDiscs.RadicalCoordinates

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs

theorem existsRadicialFiberExtension_of_pthRoot {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [hp : Fact p.Prime] [CharP k p]
    (hR : FiberSystemExtendsAlongPthRoot k p) (hF : UniversalPolydiscs.UniversalPolydiscFiberBaseChangeAndVolume k p) : FiberSystemExtendsAlongPurelyInseparable k p := by
  intro M M' P _ _ _ _ _ _ _ ι m a B y y' η Ψ hBig hEss hpow hy hy' hfib
  haveI := hEss
  haveI : CharP M' p := charP_of_injective_algebraMap (algebraMap k M').injective p
  obtain ⟨hN, yT, ΨT, c, hrel, hfT, hrad, hcomp, hspan⟩ :=
    admitsRadicalCoordinates_top p ι B η Ψ hR hBig hy' hpow hy hfib
  let e : (⊤ : IntermediateField k M') ≃ₐ[k] M' := IntermediateField.topEquiv
  have hBe : (B.map (codRestrictField ι ⊤ hN)).map (e : (⊤ : IntermediateField k M') →ₐ[k] M') = B.map ι := by
    rw [IntermediateField.map_map]; rfl
  have hη : η.comp (e : (⊤ : IntermediateField k M') →ₐ[k] M') =
      η.comp (⊤ : IntermediateField k M').val :=
    AlgHom.ext fun _ => rfl
  have hrel' := isSeparatingTranscendenceBasisOver_map e hrel
  have hfib' := isFiberSystem_map_algEquiv (η' := η) e (by rw [hη]; exact hfT)
  rw [hBe] at hrel' hfib'
  have hfin := ((hF M' P m (B.map ι) _ η _ hBig hrel' hfib').2.1 y' hy')
  refine ⟨ΨT.comp (e.symm : M' →ₐ[k] (⊤ : IntermediateField k M')), c, hfin, hrad, fun h => ?_,
    fun g hg => ?_⟩
  · rw [← hcomp h]; rfl
  · obtain ⟨r, a', h', ha', hg'⟩ := hspan g hg
    refine ⟨r, a', fun s => e (h' s), ha', ?_⟩
    rw [hg']
    refine Finset.sum_congr rfl fun s _ => ?_
    simp

theorem contractionCoeffNormLt {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [hp : Fact p.Prime]
    [CharP k p] :
    ContractionCoeffNormLt k p := by
  intro K P _ _ _ _ _ v n s t B η σ _ Ψ hgr hη htB hctr h hh I hI
  classical
  haveI : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  haveI : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  obtain ⟨m0, hm0⟩ : ∃ m0, I m0 ≠ 0 := by
    by_contra hc; push Not at hc; exact hI (Finsupp.ext hc)
  have hI' : ¬ ∀ m, p ^ I m0 ∣ I m := fun hd =>
    absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) (hd m0))
      (not_le.2 (Nat.lt_pow_self hp.out.one_lt))
  obtain ⟨ι, _, u, hh', g', hu, -, hsum, hg'⟩ := exists_sum_mul_pow_pow_add_valuation_lt v hgr (B : Set K) B.one_mem
    (fun x y hx hy => B.mul_mem hx hy) htB (I m0) h hh
  have hcoeff : coeff I (Ψ h) = coeff I (Ψ g') := by
    rw [hsum, map_add, map_sum, map_add, map_sum, Finset.sum_eq_zero, zero_add]
    intro l _
    rw [map_mul, hctr.cst _ (hu l), map_pow, coeff_C_mul, coeff_pow_pow_eq_zero_of_not_dvd _ _ _ hI', mul_zero]
  rw [hcoeff, hη h]
  calc ‖coeff I (Ψ g')‖ ≤ ‖η g'‖ := hctr.contr g' I
    _ = v g' := hη g'
    _ < v h := by exact_mod_cast hg'

end Desingularization.SemistableReduction.ArtinSchreierDiscs
