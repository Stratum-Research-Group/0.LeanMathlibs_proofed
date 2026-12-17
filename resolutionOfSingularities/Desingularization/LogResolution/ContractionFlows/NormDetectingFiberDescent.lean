import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.ContractionFlows.FrobeniusIntegralSpanBound
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.ArtinSchreierFlows.FiberSystem

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows

theorem fiberIsPolydisc_of_contractionHigherCoeffNormLt {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hSep : IntermediateFieldHasRelativePBasis k p) (hVC : VirtualCoordinatesIsFiberSystem k p) (hFiberSysExtInsep : RadicialExtensionFibration k p) (hCC : ContractionHigherCoeffNormLt k p) (hHom : FiberSystemHomogeneous k) :
    DeckTransformations.FiberIsPolydisc k p := by
  intro K P _ _ _ _ _ v G η _ _ hη hSm n t s e' j _ S hfr hsj hP
  have hsep : IsSeparatingBasis k t := by
    haveI : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
    unfold Desingularization.LogResolution.AlgClosedValuedFields.IsSeparatingBasis Desingularization.LogResolution.AlgClosedValuedFields.IsPBasis
    rw [ringExpChar.eq K p]
    exact hfr.sep
  obtain ⟨B, yM, Ψ₀, Ψ, c, hco, hmap, hrelM, hfibM, hfibK, hc, hΨc⟩ :=
    exists_isFiberSystem_of_tangentModelData hSep hVC hFiberSysExtInsep η ⟨n, t, hsep⟩ hP hSm t hsep S
  have hcc : ∀ h : K, h ≠ 0 → ∀ I, I ≠ 0 → ‖coeff I (Ψ h)‖ < ‖η h‖ :=
    hCC K P v n s t (DeckTransformations.baseSubfield k t j) η (Fin (n - j)) Ψ hfr.gr hη
      (fun m => IntermediateField.subset_adjoin k _ ⟨m.1, lt_of_lt_of_le m.2 hsj, rfl⟩) hfibK.ctr
  have hΨ₀ : ∀ h, Ψ₀ h = rename (verticalIndexEquiv n j).symm (restrictToFiber (j := j) (S.Φ h)) := fun h => by
    ext I; rw [hco, coeff_rename_symm]
  have hBle : DeckTransformations.baseSubfield k t j ≤ S.M := by
    rw [← hmap]; rintro _ ⟨x, -, rfl⟩; exact x.2
  have hBmem : ∀ h : S.M, (h : K) ∈ DeckTransformations.baseSubfield k t j ↔ (AlgEquiv.refl : S.M ≃ₐ[k] S.M) h ∈ B := by
    intro h
    rw [← hmap, IntermediateField.mem_map]
    constructor
    · rintro ⟨x, hx, hxh⟩
      have : x = h := Subtype.ext hxh
      rw [← this]; exact hx
    · intro hh; exact ⟨h, hh, rfl⟩
  have e1 : η.comp (S.M.val.comp (AlgEquiv.refl : S.M ≃ₐ[k] S.M).symm.toAlgHom) = η.comp S.M.val :=
    AlgHom.ext fun _ => rfl
  have hP0 := isUniversalPolydisc_of_isFiberSystem hHom η S.M (DeckTransformations.baseSubfield k t j) AlgEquiv.refl B yM Ψ₀ hP hBle hBmem hrelM
    (e1.symm ▸ hfibM)
  have e2 : Ψ₀.comp (AlgEquiv.refl : S.M ≃ₐ[k] S.M).toAlgHom = Ψ₀ := AlgHom.ext fun _ => rfl
  rw [e2] at hP0
  have e3 : η.comp ((⊤ : IntermediateField k K).val.comp
      (IntermediateField.topEquiv (F := k) (E := K)).symm.toAlgHom) = η :=
    AlgHom.ext fun x => by simp
  have hBtop : ∀ h : (⊤ : IntermediateField k K), (h : K) ∈ DeckTransformations.baseSubfield k t j ↔
      IntermediateField.topEquiv h ∈ DeckTransformations.baseSubfield k t j := fun _ => Iff.rfl
  have hPt := isUniversalPolydisc_of_isFiberSystem hHom η ⊤ (DeckTransformations.baseSubfield k t j) IntermediateField.topEquiv (DeckTransformations.baseSubfield k t j) _ Ψ hP
    le_top hBtop (isRelativePBasis_baseSubfield_of_isSeparatingBasis t hsep j) (e3.symm ▸ hfibK)
  refine ⟨verticalIndexEquiv n j, Ψ₀, Ψ.comp (IntermediateField.topEquiv (F := k) (E := K)).toAlgHom, hco, hP0 hSm,
    hPt hSm, isStrictContraction_of_isCoeffwiseInjectiveSubst η S.M Ψ₀ Ψ c hc.1 hΨc (fun h I => hfibM.ctr.contr h I) hfibK.ctr.const hcc,
    fun h hh I hI => ?_, fun hJ => ?_⟩
  · have h2 : ((Ψ.comp (IntermediateField.topEquiv (F := k) (E := K)).toAlgHom) h) = Ψ (h : K) :=
      rfl
    rw [h2]
    exact hcc _ (by simpa using hh) I hI
  · obtain ⟨yS, hyS⟩ := hJ
    have hd : IntegralSpanCoeffBound (Set.range fun h : S.M => restrictToFiber (j := j) (S.Φ h)) yS := hyS
    have hd0 := (integralSpanCoeffBound_rename (verticalIndexEquiv n j) hd).mono (S' := Set.range Ψ₀) (by
      rintro _ ⟨_, ⟨h, rfl⟩, rfl⟩; exact ⟨h, hΨ₀ h⟩)
    refine ⟨⟨_, hd0⟩, ⟨_, (integralSpanCoeffBound_subst hd0 c hc.1).mono ?_⟩⟩
    rintro _ ⟨_, ⟨h, rfl⟩, rfl⟩
    refine ⟨IntermediateField.topEquiv.symm (S.M.val h), ?_⟩
    simpa using hΨc h

theorem hasNormDetectingFibersDescent_of_radicialExtensionFibration {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [hp : Fact p.Prime] [CharP k p]
    (hSep : IntermediateFieldHasRelativePBasis k p) (hVC : VirtualCoordinatesIsFiberSystem k p) (hFiberSysExtInsep : RadicialExtensionFibration k p) : NormDetectingFibersDescent k p := by
  intro K P _ _ _ _ _ v G η _ _ _ hSm n t j _ S y Ψg hP ht _ hfib hJ
  obtain ⟨B, yM, Ψ₀, Ψ, c, hco, hmap, hrelM, hfibM, hfibK, hc, hΨc⟩ :=
    exists_isFiberSystem_of_tangentModelData hSep hVC hFiberSysExtInsep η ⟨n, t, ht⟩ hP hSm t ht S
  obtain ⟨x, hx⟩ := hJ
  have hxd : IntegralSpanCoeffBound (Set.range Ψg) x := hx
  obtain ⟨τ, hτ, hτeq, hτinj⟩ := exists_integral_subst_of_isFiberSystem hfibK hfib
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have : PerfectRing P p := by have := hP.ac; infer_instance
  have : CharP (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) P) p :=
    charP_of_injective_algebraMap (algebraMap P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) P)).injective p
  have hsc : HasSubst c := hasSubst_of_constantCoeff_zero fun l => (hc.1.1 l).2
  have hsτ : HasSubst τ := hasSubst_of_constantCoeff_zero fun l => (hτ l).2
  set T : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) P →ₐ[P] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) P := (substAlgHom hsτ).comp (substAlgHom hsc)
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
  have hbdd : ∀ f ∈ Set.range Ψ₀, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f := by
    rintro _ ⟨h, rfl⟩; exact ⟨_, hfibM.ctr.contr h⟩
  have hd := integralSpanCoeffBound_of_pow_eq_subst p S.a hbdd c τ hc.1 hτ hτinj hxd hx'S hx'eq
  have hΨ₀ : ∀ h, Ψ₀ h = rename (verticalIndexEquiv n j).symm (restrictToFiber (j := j) (S.Φ h)) := fun h => by
    ext I; rw [hco, coeff_rename_symm]
  have hd2 := (integralSpanCoeffBound_rename (verticalIndexEquiv n j).symm hd).mono
    (S' := Set.range fun h : S.M => restrictToFiber (j := j) (S.Φ h)) (by
      rintro _ ⟨_, ⟨h, rfl⟩, rfl⟩
      refine ⟨h, ?_⟩
      rw [hΨ₀, Equiv.symm_symm, rename_rename_symm])
  exact ⟨_, hd2⟩

end Desingularization.LogResolution.ArtinSchreierFlows
