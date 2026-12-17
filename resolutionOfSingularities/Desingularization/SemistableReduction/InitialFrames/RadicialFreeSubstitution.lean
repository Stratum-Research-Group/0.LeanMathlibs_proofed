import Desingularization.SemistableReduction.InitialFrames.BoundedSubstitution
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.TowerLayers
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.ArtinSchreierDiscs.BaseChangeJacobian Desingularization.SemistableReduction.AffinoidFrames.RenameVariables

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {Q : Type u} [NormedField Q]
  [IsUltrametricDist Q] [Algebra k Q] {p n j : ℕ} {t : Fin n → K}

lemma renameSumEmptyEquiv_subst {c : Fin n → MvPowerSeries (Fin n ⊕ Fin 0) Q} (hc0 : ∀ m, constantCoeff (c m) = 0)
    (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q) : renameSumEmptyEquiv Q n (subst c f) = subst (fun m => renameSumEmptyEquiv Q n (c m)) f := by
  have hc : HasSubst c := hasSubst_of_constantCoeff_zero hc0
  show MvPowerSeries.rename (sumFinZeroEquiv n) (subst c f) = subst (fun m => MvPowerSeries.rename (sumFinZeroEquiv n) (c m)) f
  simp only [rename_eq_subst]
  exact subst_comp_subst_apply hc (HasSubst.X_comp _) f

theorem exists_isRadicialFreeSubst_eq_subst_inl [Fact p.Prime] [CharP Q p] (hFiberExtendsInsep : ArtinSchreierDiscs.FiberSystemExtendsAlongPurelyInseparable.{u} k p) (hVol : UniversalPolydiscs.UniversalPolydiscFiberBaseChangeAndVolume.{u} k p)
    (hQ : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k Q) (hEssFiniteType : Algebra.EssFiniteType k K) (ht : IsSeparatingTranscendenceBasis k t) (η : K →ₐ[k] Q)
    (Φ : K →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q) (hvc : Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p η Φ) (hfib : UniversalPolydiscs.IsUniversalPolydiscFiber (⊥ : IntermediateField k K) t η Φ)
    (S : PowerSeriesModel p η t j) (y : Fin n → S.M) (hRM : UniversalPolydiscs.IsSeparatingTranscendenceBasisOver (⊥ : IntermediateField k S.M) y)
    (hfibM : UniversalPolydiscs.IsUniversalPolydiscFiber (⊥ : IntermediateField k S.M) y (η.comp S.M.val) S.Φ)
    (c : Fin n → MvPowerSeries (Fin n ⊕ Fin 0) Q) (hc0 : ∀ m, constantCoeff (c m) = 0)
    (hΦc : ∀ h : S.M, Φ h = renameSumEmptyEquiv Q n (subst c (S.Φ h))) :
    ∃ c' : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q, ArtinSchreierDiscs.IsRadicialFreeSubst p c' ∧
      ∀ m, c m = subst (fun a => (X (Sum.inl a) : MvPowerSeries (Fin n ⊕ Fin 0) Q)) (c' m) := by
  have hRt : UniversalPolydiscs.IsSeparatingTranscendenceBasisOver (⊥ : IntermediateField k K) t := Desingularization.SemistableReduction.UniversalPolydiscs.GenericTaylorSystem.isSeparatingTranscendenceBasisOver_bot t ht
  have hRt' : UniversalPolydiscs.IsSeparatingTranscendenceBasisOver ((⊥ : IntermediateField k S.M).map S.M.val) t := by
    rw [IntermediateField.map_bot]; exact hRt
  have hpow : ∀ g : K, g ^ p ^ S.a ∈ (S.M.val).fieldRange := fun g => ⟨⟨_, S.pow_mem g⟩, rfl⟩
  obtain ⟨Ψ', c'', hfib', hrad, hcomp, -⟩ :=
    hFiberExtendsInsep S.M K Q S.M.val n S.a ⊥ y t η S.Φ hQ hEssFiniteType hpow hRM hRt' hfibM
  rw [IntermediateField.map_bot] at hfib'
  have hvc' : Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p η Ψ' := (hVol K Q n ⊥ t η Ψ' hQ hRt hfib').2.2.2 rfl Φ hvc
  have hmapid : ∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q, MvPowerSeries.map ((AlgHom.id k Q : Q →ₐ[k] Q) : Q →+* Q) f = f := by
    intro f; ext; simp
  have hid : (AlgHom.id k Q).comp η = η := AlgHom.id_comp η
  have hctrΦ : UniversalPolydiscs.IsContractivePolydiscMap (⊥ : IntermediateField k K) ((AlgHom.id k Q).comp η) Φ := hid ▸ hfib.ctr
  have hctrΨ : UniversalPolydiscs.IsContractivePolydiscMap (⊥ : IntermediateField k K) ((AlgHom.id k Q).comp η) Ψ' := hid ▸ hfib'.ctr
  obtain ⟨τ, hτ, hΦτ⟩ := hfib'.univ Q (AlgHom.id k Q) (fun x => rfl) (Fin n) Φ hctrΦ
  obtain ⟨τ', hτ', hΨτ⟩ := hfib.univ Q (AlgHom.id k Q) (fun x => rfl) (Fin n) Ψ' hctrΨ
  simp only [hmapid] at hΦτ hΨτ
  have hτs : HasSubst τ := hasSubst_of_constantCoeff_zero (fun m => (hτ m).2)
  have hτ's : HasSubst τ' := hasSubst_of_constantCoeff_zero (fun m => (hτ' m).2)
  have hX0 : ∀ m, constantCoeff (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q) = 0 := fun m => constantCoeff_X m
  have hsubX : ∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q, subst (fun m => (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q)) f = f := fun f => by
    rw [subst_self]; rfl
  have hinv : ∀ m, subst τ (τ' m) = X m := by
    have := eq_of_subst_tangentSystem_eq (p := p) hvc (a := fun m => subst τ (τ' m)) (b := fun m => X m)
      (fun m => by rw [RestrictedSeries.constantCoeff_subst_of_constantCoeff_eq_zero (fun m => (hτ m).2), (hτ' m).2]) hX0
      (fun h => by rw [hsubX, ← subst_comp_subst_apply hτ's hτs, ← hΨτ, ← hΦτ])
    exact fun m => congrFun this m
  have hinv' : ∀ m, subst τ' (τ m) = X m := by
    have := eq_of_subst_tangentSystem_eq (p := p) hvc' (a := fun m => subst τ' (τ m)) (b := fun m => X m)
      (fun m => by rw [RestrictedSeries.constantCoeff_subst_of_constantCoeff_eq_zero (fun m => (hτ' m).2), (hτ m).2]) hX0
      (fun h => by rw [hsubX, ← subst_comp_subst_apply hτs hτ's, ← hΦτ, ← hΨτ])
    exact fun m => congrFun this m
  have hc''0 : ∀ m, constantCoeff (c'' m) = 0 := fun m => (hrad.1.1 m).2
  have hc''s : HasSubst c'' := hasSubst_of_constantCoeff_zero hc''0
  have heq : (fun m => renameSumEmptyEquiv Q n (c m)) = fun m => subst τ (c'' m) := by
    apply eq_of_subst_tangentSystem_eq (p := p) S.vc
    · intro m; rw [constantCoeff_renameSumEmptyEquiv, hc0]
    · intro m; rw [RestrictedSeries.constantCoeff_subst_of_constantCoeff_eq_zero (fun m => (hτ m).2), hc''0]
    · intro h
      rw [← renameSumEmptyEquiv_subst hc0, ← hΦc, ← subst_comp_subst_apply hc''s hτs, ← hcomp, hΦτ]
      rfl
  refine ⟨fun m => renameSumEmptyEquiv Q n (c m), ?_, fun m => ?_⟩
  · rw [heq]; exact isRadicialFreeSubst_subst_of_inverse hrad hτ hτ' hinv hinv'
  · rw [← renameSumEmptyEquiv_symm_apply]; exact ((renameSumEmptyEquiv Q n).symm_apply_apply _).symm
end

end Desingularization.SemistableReduction.AffinoidFrames.TowerLayers
