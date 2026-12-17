import Foliation.AllRanks.Global.LocalGoodness.GoodStarLocal
import Foliation.AllRanks.Global.FieldCriterion.SemilocalFreenessSpread

universe u

namespace Foliation.AllRanks.Global.LocalGoodness

open Desingularization.LogRegularModels Compat.Torification InvariantIdeals Statement.RationalCharts

theorem free_of_localizedModule_away {R M Rₛ Mₛ : Type*} [CommRing R] [AddCommGroup M] [Module R M] [CommRing Rₛ]
    [Nontrivial Rₛ] [Algebra R Rₛ] [AddCommGroup Mₛ] [Module R Mₛ] [Module Rₛ Mₛ] [IsScalarTower R Rₛ Mₛ] (b : R)
    [IsLocalization.Away b Rₛ] (f : M →ₗ[R] Mₛ) [IsLocalizedModule (Submonoid.powers b) f]
    [Module.Free (Localization.Away b) (LocalizedModule.Away b M)]
    [Module.Finite (Localization.Away b) (LocalizedModule.Away b M)] :
    Module.Free Rₛ Mₛ ∧
      Module.finrank Rₛ Mₛ = Module.finrank (Localization.Away b) (LocalizedModule.Away b M) := by
  classical
  let eA : Localization.Away b ≃ₐ[R] Rₛ := IsLocalization.algEquiv (Submonoid.powers b) _ Rₛ
  haveI : Nontrivial (Localization.Away b) := eA.symm.injective.nontrivial
  let bas := Module.Free.chooseBasis (Localization.Away b) (LocalizedModule.Away b M)
  let ι := Module.Free.ChooseBasisIndex (Localization.Away b) (LocalizedModule.Away b M)
  let e1 : LocalizedModule.Away b M ≃ₗ[R] Mₛ :=
    IsLocalizedModule.linearEquiv (Submonoid.powers b) (LocalizedModule.mkLinearMap (Submonoid.powers b) M) f
  let e2 : LocalizedModule.Away b M ≃ₗ[R] (ι →₀ Localization.Away b) := bas.repr.restrictScalars R
  let e3 : (ι →₀ Localization.Away b) ≃ₗ[R] (ι →₀ Rₛ) := Finsupp.mapRange.linearEquiv eA.toLinearEquiv
  let eR : Mₛ ≃ₗ[R] (ι →₀ Rₛ) := e1.symm.trans (e2.trans e3)
  let eS : Mₛ ≃ₗ[Rₛ] (ι →₀ Rₛ) := LinearEquiv.extendScalarsOfIsLocalizationEquiv (Submonoid.powers b) Rₛ eR
  refine ⟨Module.Free.of_equiv eS.symm, ?_⟩
  rw [eS.finrank_eq, Module.finrank_finsupp_self, Module.finrank_eq_card_chooseBasisIndex]

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

attribute [local instance] algebraAway

set_option synthInstance.maxHeartbeats 200000

theorem finite_of_isIntegral {A C : Subalgebra k E} (hAC : A ≤ C) (hfg : C.FG) (hint : ∀ x ∈ C, IsIntegral A x) :
    letI := KummerCharts.algebraOfLE hAC
    Module.Finite A C := by
  letI := KummerCharts.algebraOfLE hAC
  haveI : IsScalarTower k A C := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : Algebra.FiniteType k C := (Subalgebra.fg_iff_finiteType C).1 hfg
  haveI : Algebra.FiniteType A C := Algebra.FiniteType.of_restrictScalars_finiteType k A C
  haveI : IsScalarTower A C E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let vC : C →ₐ[A] E := { toRingHom := C.val.toRingHom, commutes' := fun _ => rfl }
  haveI : Algebra.IsIntegral A C := ⟨fun x => by
    rw [← isIntegral_algHom_iff vC Subtype.val_injective]
    exact hint x x.2⟩
  exact Algebra.IsIntegral.finite

variable {K : IntermediateField k E} {F : Submodule K (Derivation k K K)} {X : Model k K} {π : IdealSheaf k K}

set_option maxHeartbeats 1000000 in

theorem exists_tsharp_free_away (hS : FoliationSetting K F X π) {V : Model k K} (N : EtaleNeighborhood K V) {C' : Subalgebra k E}
    (hadm : IsAdmissibleCover N.etaleRing C' (piGens K X π N.piece))
    (hG : Module.Projective C' (foliationLogDerivations K F C' (piGens K X π N.piece)) ∧ Module.Finite C' (foliationLogDerivations K F C' (piGens K X π N.piece)))
    (p : Ideal N.etaleRing) (hp : p.IsPrime) :
    ∃ f : N.etaleRing, f ∉ p ∧ Module.Free (awayIn C' (f : E)) (foliationLogDerivations K F (awayIn C' (f : E)) (piGens K X π N.piece)) ∧
      Module.finrank (awayIn C' (f : E)) (foliationLogDerivations K F (awayIn C' (f : E)) (piGens K X π N.piece)) =
        Module.finrank C' (foliationLogDerivations K F C' (piGens K X π N.piece)) := by
  obtain ⟨hc, hK, hfg, hle, hKC, hPA⟩ := admissibleCover_properties hS N hadm
  have hPC : piGens K X π N.piece ⊆ C' := hPA.trans hle
  set P := piGens K X π N.piece with hPdef
  letI iAC := KummerCharts.algebraOfLE hle
  obtain ⟨-, L, hL, -, hC'eq, -⟩ := hadm
  have hint : ∀ x ∈ C', IsIntegral N.etaleRing x := fun x hx => by
    rw [hC'eq] at hx; exact isIntegral_of_mem_normalizationIn hx
  haveI hfin : Module.Finite N.etaleRing C' := finite_of_isIntegral hle hfg hint
  haveI : Algebra.FiniteType k C' := (Subalgebra.fg_iff_finiteType C').1 hfg
  haveI : IsNoetherianRing C' := Algebra.FiniteType.isNoetherianRing k C'
  haveI := hG.1
  haveI := hG.2
  haveI : Module.Projective C' (logDerivationExtensionSubmodule K F C' P) := Module.Projective.of_equiv (restrictLinearEquiv K hK F C' P hKC).symm
  haveI : Module.Finite C' (logDerivationExtensionSubmodule K F C' P) := Module.Finite.equiv (restrictLinearEquiv K hK F C' P hKC).symm
  haveI : Module.FinitePresentation C' (logDerivationExtensionSubmodule K F C' P) := Module.finitePresentation_of_finite C' _
  haveI := hp
  have hinj : ∀ a : N.etaleRing, a ∉ p → algebraMap N.etaleRing C' a ≠ 0 := by
    intro a ha h0
    apply ha
    have : (a : E) = 0 := congrArg Subtype.val h0
    rw [show a = 0 from Subtype.ext this]; exact p.zero_mem
  have hfl : ∀ Q : PrimeSpectrum C', Q ∈ Module.freeLocus C' (logDerivationExtensionSubmodule K F C' P) := by
    intro Q
    rw [(Module.freeLocus_eq_univ_iff).2 inferInstance]; trivial
  obtain ⟨f, hfp, hfree, hrank⟩ :=
    FieldCriterion.exists_free_away_of_primesOver (A := N.etaleRing) (B := C') (logDerivationExtensionSubmodule K F C' P) p hinj (fun Q _ => hfl Q)
  have hf0 : (f : E) ≠ 0 := fun h => hinj f hfp (Subtype.ext h)
  have hfC : (f : E) ∈ C' := hle f.2

  have hb : algebraMap N.etaleRing C' f = (⟨(f : E), hfC⟩ : C') := rfl
  haveI := isLocalization_awayIn C' hfC hf0
  haveI := isLocalizedModule_tsharpInclusionAway K F C' hfg hfC hf0 hPC
  rw [hb] at hfree hrank
  haveI := hfree
  obtain ⟨hfr, hrk⟩ := free_of_localizedModule_away (Rₛ := awayIn C' (f : E)) (⟨(f : E), hfC⟩ : C')
    (tsharpInclusionAway K F C' hfC hf0 hPC)
  have hKf : K ≤ fractionFieldIn (awayIn C' (f : E)) := le_fractionFieldIn_awayIn K hKC hfC
  refine ⟨f, hfp, Module.Free.of_equiv (restrictLinearEquiv K hK F (awayIn C' (f : E)) P hKf), ?_⟩
  have h2 := (restrictLinearEquiv K hK F (awayIn C' (f : E)) P hKf).finrank_eq
  have h3 := (restrictLinearEquiv K hK F C' P hKC).finrank_eq
  exact h2.symm.trans (hrk.trans (hrank.trans h3))

end Foliation.AllRanks.Global.LocalGoodness
