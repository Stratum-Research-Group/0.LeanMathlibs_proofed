import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.FrobeniusDescentOfJacobianData
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.HullDynamics Desingularization.SemistableReduction.RegularModels.UniversalSplitting.SeparableFiberModel

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting

theorem exists_pthRoot_polynomial {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hSep : SeparableIntermediate k p) (hValuationCompatibleFiber : valuationCompatibleFiber k p) (hFibExtInsep : ExistsFibrationExtensionPurelyInseparable k p) (hCC : FiberConnectedComponents k p) (hHom : fiberHom k) :
    AffineSemistableModels.chartPolynomial k p := by
  intro K P _ _ _ _ _ v η hv _ hη n t s j _ S hfr hsj hP
  obtain ⟨B, yM, Ψ₀, Ψ, c, hco, hmap, hrelM, hfibM, hfibK, hc, hΨc⟩ :=
    exists_initial_data hSep hValuationCompatibleFiber hFibExtInsep η hv.1 hP t hfr.sep S
  have hcc : ∀ h : K, h ≠ 0 → ∀ I, I ≠ 0 → ‖coeff I (Ψ h)‖ < ‖η h‖ :=
    hCC K P v n s t (AffineSemistableModels.chartBasis k t j) η (Fin (n - j)) Ψ hfr.gr hη
      (fun m => IntermediateField.subset_adjoin k _ ⟨m.1, lt_of_lt_of_le m.2 hsj, rfl⟩) hfibK.ctr
  have hΨ₀ : ∀ h, Ψ₀ h = rename (equiv n j).symm (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.fiber (j := j) (S.Φ h)) := fun h => by
    ext I; rw [hco, coeff_rename_equiv_symm]
  have hBle : AffineSemistableModels.chartBasis k t j ≤ S.M := by
    rw [← hmap]; rintro _ ⟨x, -, rfl⟩; exact x.2
  have hBmem : ∀ h : S.M, (h : K) ∈ AffineSemistableModels.chartBasis k t j ↔ (AlgEquiv.refl : S.M ≃ₐ[k] S.M) h ∈ B := by
    intro h
    rw [← hmap, IntermediateField.mem_map]
    constructor
    · rintro ⟨x, hx, hxh⟩
      have : x = h := Subtype.ext hxh
      rw [← this]; exact hx
    · intro hh; exact ⟨h, hh, rfl⟩
  have e1 : η.comp (S.M.val.comp (AlgEquiv.refl : S.M ≃ₐ[k] S.M).symm.toAlgHom) = η.comp S.M.val :=
    AlgHom.ext fun _ => rfl
  have hP0 := exists_polynomial_of_isFiber hHom η S.M (AffineSemistableModels.chartBasis k t j) AlgEquiv.refl B yM Ψ₀ hP hBle hBmem hrelM
    (e1.symm ▸ hfibM)
  have e2 : Ψ₀.comp (AlgEquiv.refl : S.M ≃ₐ[k] S.M).toAlgHom = Ψ₀ := AlgHom.ext fun _ => rfl
  rw [e2] at hP0
  have e3 : η.comp ((⊤ : IntermediateField k K).val.comp
      (IntermediateField.topEquiv (F := k) (E := K)).symm.toAlgHom) = η :=
    AlgHom.ext fun x => by simp
  have hBtop : ∀ h : (⊤ : IntermediateField k K), (h : K) ∈ AffineSemistableModels.chartBasis k t j ↔
      IntermediateField.topEquiv h ∈ AffineSemistableModels.chartBasis k t j := fun _ => Iff.rfl
  have hPt := exists_polynomial_of_isFiber hHom η ⊤ (AffineSemistableModels.chartBasis k t j) IntermediateField.topEquiv (AffineSemistableModels.chartBasis k t j) _ Ψ hP
    le_top hBtop (relativelySeparable t hfr.sep j) (e3.symm ▸ hfibK)
  refine ⟨equiv n j, Ψ₀, Ψ.comp (IntermediateField.topEquiv (F := k) (E := K)).toAlgHom, hco, hP0,
    hPt, of_coeff_injective η S.M Ψ₀ Ψ c hc.1 hΨc (fun h I => hfibM.ctr.contr h I) hfibK.ctr.const hcc,
    fun h hh I hI => ?_, fun hJ => ?_⟩
  · have h2 : ((Ψ.comp (IntermediateField.topEquiv (F := k) (E := K)).toAlgHom) h) = Ψ (h : K) :=
      rfl
    rw [h2]
    exact hcc _ (by simpa using hh) I hI
  · obtain ⟨yS, hyS⟩ := hJ
    have hd : FiberDatum (Set.range fun h : S.M => Desingularization.SemistableReduction.RegularModels.AdditiveCurves.fiber (j := j) (S.Φ h)) yS := hyS
    have hd0 := (jacobianData_rename (equiv n j) hd).mono (S' := Set.range Ψ₀) (by
      rintro _ ⟨_, ⟨h, rfl⟩, rfl⟩; exact ⟨h, hΨ₀ h⟩)
    refine ⟨⟨_, hd0⟩, ⟨_, (jacobianData_subst hd0 c hc.1).mono ?_⟩⟩
    rintro _ ⟨_, ⟨h, rfl⟩, rfl⟩
    refine ⟨IntermediateField.topEquiv.symm (S.M.val h), ?_⟩
    simpa using hΨc h

theorem exists_descent_of_frobenius {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [hp : Fact p.Prime] [CharP k p]
    (hSep : SeparableIntermediate k p) (hValuationCompatibleFiber : valuationCompatibleFiber k p) (hFibExtInsep : ExistsFibrationExtensionPurelyInseparable k p) : IdealDescends k p := by
  intro K P _ _ _ _ _ v η hv _ _ n t j _ S y Ψg hP ht _ hfib hJ
  obtain ⟨B, yM, Ψ₀, Ψ, c, hco, hmap, hrelM, hfibM, hfibK, hc, hΨc⟩ :=
    exists_initial_data hSep hValuationCompatibleFiber hFibExtInsep η hv.1 hP t ht S
  obtain ⟨x, hx⟩ := hJ
  have hxd : FiberDatum (Set.range Ψg) x := hx
  obtain ⟨τ, hτ, hτeq, hτinj⟩ := domain_eq hfibK hfib
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have : PerfectRing P p := by have := hP.ac; infer_instance
  have : CharP (series (n - j) P) p :=
    charP_of_injective_algebraMap (algebraMap P (series (n - j) P)).injective p
  have hsc : HasSubst c := hasSubst_of_constantCoeff_zero fun l => (hc.1.1 l).2
  have hsτ : HasSubst τ := hasSubst_of_constantCoeff_zero fun l => (hτ l).2
  set T : series (n - j) P →ₐ[P] series (n - j) P := (substAlgHom hsτ).comp (substAlgHom hsc)
  have hT : ∀ f, T f = subst τ (subst c f) := fun f => by
    simp only [T, AlgHom.comp_apply, coe_substAlgHom]
  have hq : ∀ z ∈ Submodule.span P (Set.range Ψg),
      z ^ p ^ S.a ∈ Submodule.span P (T.toLinearMap '' Set.range Ψ₀) := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨h, rfl⟩ := hf
      refine Submodule.subset_span ⟨Ψ₀ ⟨h ^ p ^ S.a, S.pow_mem h⟩, ⟨_, rfl⟩, ?_⟩
      rw [AlgHom.toLinearMap_apply, hT, ← hΨc, ← hτeq, ← map_pow]
      rfl
    | zero => rw [zero_pow (pow_ne_zero _ hp.out.ne_zero)]; exact zero_mem _
    | add f g _ _ hf hg => rw [add_pow_char_pow]; exact add_mem hf hg
    | smul r f _ hf => rw [smul_pow]; exact Submodule.smul_mem _ _ hf
  have hpow : ∀ l, ∃ x', x' ∈ Submodule.span P (Set.range Ψ₀) ∧
      x l ^ p ^ S.a = subst τ (subst c x') := by
    intro l
    have := hq _ (hxd.1 l).1
    rw [Submodule.span_image, Submodule.mem_map] at this
    obtain ⟨x', hx', hxe⟩ := this
    exact ⟨x', hx', by rw [← hxe, AlgHom.toLinearMap_apply, hT]⟩
  choose x' hx'S hx'eq using hpow
  have hbdd : ∀ f ∈ Set.range Ψ₀, IsBounded f := by
    rintro _ ⟨h, rfl⟩; exact ⟨_, hfibM.ctr.contr h⟩
  have hd := jacobianData_descend p S.a hbdd c τ hc.1 hτ hτinj hxd hx'S hx'eq
  have hΨ₀ : ∀ h, Ψ₀ h = rename (equiv n j).symm (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.fiber (j := j) (S.Φ h)) := fun h => by
    ext I; rw [hco, coeff_rename_equiv_symm]
  have hd2 := (jacobianData_rename (equiv n j).symm hd).mono
    (S' := Set.range fun h : S.M => Desingularization.SemistableReduction.RegularModels.AdditiveCurves.fiber (j := j) (S.Φ h)) (by
      rintro _ ⟨_, ⟨h, rfl⟩, rfl⟩
      refine ⟨h, ?_⟩
      rw [hΨ₀, Equiv.symm_symm, rename_rename_symm])
  exact ⟨_, hd2⟩

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting
