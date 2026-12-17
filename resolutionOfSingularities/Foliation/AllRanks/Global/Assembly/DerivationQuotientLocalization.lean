import Mathlib
import Foliation.AllRanks.Global.Assembly.DirectSummandSpread
import Foliation.AllRanks.Global.Assembly.DirectSummandGoodLocal

universe u

namespace Foliation.AllRanks.Global.Assembly

open IsLocalRing Foliation.Statement Foliation.AllRanks.Local.GoodLocus

section Loc

variable {k B : Type u} [Field k] [CommRing B] [IsDomain B] [Algebra k B] (p : Ideal B) [p.IsPrime]
  (T : Submodule B (Derivation k B B))

noncomputable def derivationToLocalizedQuotient :
    Derivation k B B →ₗ[B]
      (Derivation k (Localization.AtPrime p) (Localization.AtPrime p) ⧸ localizeDerivationModule T p) :=
  ((localizeDerivationModule T p).mkQ.restrictScalars B).comp (Foliation.AllRanks.Global.Assembly.derivationLocalizationExtensionLinear p)

theorem le_ker_derivationToLocalizedQuotient : T ≤ LinearMap.ker (Foliation.AllRanks.Global.Assembly.derivationToLocalizedQuotient p T) := by
  intro θ hθ
  rw [LinearMap.mem_ker]
  show Submodule.Quotient.mk (Foliation.AllRanks.Global.Assembly.derivationLocalizationExtension p θ) = 0
  rw [Submodule.Quotient.mk_eq_zero]
  exact Foliation.AllRanks.Local.GoodLocus.mem_localizeDerivationModule_of_isExtensionOf T hθ (Foliation.AllRanks.Global.Assembly.derivationLocalizationExtension_isExtensionOf p θ)

noncomputable def derivationQuotientToLocalizedQuotient :
    (Derivation k B B ⧸ T) →ₗ[B]
      (Derivation k (Localization.AtPrime p) (Localization.AtPrime p) ⧸ localizeDerivationModule T p) :=
  T.liftQ (Foliation.AllRanks.Global.Assembly.derivationToLocalizedQuotient p T) (Foliation.AllRanks.Global.Assembly.le_ker_derivationToLocalizedQuotient p T)

theorem derivationQuotientToLocalizedQuotient_mk (θ : Derivation k B B) :
    Foliation.AllRanks.Global.Assembly.derivationQuotientToLocalizedQuotient p T (Submodule.Quotient.mk θ) = Submodule.Quotient.mk (Foliation.AllRanks.Global.Assembly.derivationLocalizationExtension p θ) := rfl

theorem isLocalizedModule_derivationQuotientToLocalizedQuotient [Algebra.FiniteType k B] : IsLocalizedModule p.primeCompl (Foliation.AllRanks.Global.Assembly.derivationQuotientToLocalizedQuotient p T) where
  map_units s := by
    have hu : IsUnit (algebraMap B (Localization.AtPrime p) s) := IsLocalization.map_units _ s
    rw [Module.End.isUnit_iff]
    constructor
    · intro y z h
      have h' : algebraMap B (Localization.AtPrime p) s • y = algebraMap B (Localization.AtPrime p) s • z := by
        rw [algebraMap_smul, algebraMap_smul]; exact h
      have := congrArg (fun w => ((hu.unit⁻¹ : (Localization.AtPrime p)ˣ) : Localization.AtPrime p) • w) h'
      simp only [smul_smul, hu.val_inv_mul, one_smul] at this
      exact this
    · intro y
      refine ⟨((hu.unit⁻¹ : (Localization.AtPrime p)ˣ) : Localization.AtPrime p) • y, ?_⟩
      show (s : B) • (((hu.unit⁻¹ : (Localization.AtPrime p)ˣ) : Localization.AtPrime p) • y) = y
      rw [← algebraMap_smul (Localization.AtPrime p) (s : B), smul_smul, hu.mul_val_inv, one_smul]
  surj y := by
    obtain ⟨δ, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨s, θ, hθ⟩ := Foliation.AllRanks.Global.Assembly.exists_primeCompl_smul_isExtensionOf p δ
    refine ⟨(Submodule.Quotient.mk θ, s), ?_⟩
    show (s : B) • (Submodule.Quotient.mk δ : _ ⧸ localizeDerivationModule T p) = Submodule.Quotient.mk (Foliation.AllRanks.Global.Assembly.derivationLocalizationExtension p θ)
    rw [Foliation.AllRanks.Global.Assembly.derivationLocalizationExtension_eq_of_isExtensionOf p hθ, ← algebraMap_smul (Localization.AtPrime p) (s : B)]
    rfl
  exists_of_eq {x y} h := by
    obtain ⟨θ1, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨θ2, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    rw [Foliation.AllRanks.Global.Assembly.derivationQuotientToLocalizedQuotient_mk, Foliation.AllRanks.Global.Assembly.derivationQuotientToLocalizedQuotient_mk, Submodule.Quotient.eq] at h
    have hsub : Foliation.AllRanks.Global.Assembly.derivationLocalizationExtension p θ1 - Foliation.AllRanks.Global.Assembly.derivationLocalizationExtension p θ2 = Foliation.AllRanks.Global.Assembly.derivationLocalizationExtension p (θ1 - θ2) := by
      show Foliation.AllRanks.Global.Assembly.derivationLocalizationExtensionLinear p θ1 - Foliation.AllRanks.Global.Assembly.derivationLocalizationExtensionLinear p θ2 = Foliation.AllRanks.Global.Assembly.derivationLocalizationExtensionLinear p (θ1 - θ2)
      exact (map_sub _ _ _).symm
    rw [hsub] at h
    obtain ⟨s, Z, hZ, hext⟩ := Foliation.AllRanks.Local.GoodLocus.exists_primeCompl_smul_isExtensionOf_of_mem_localizeDerivationModule p T h
    have h2 : Foliation.AllRanks.Local.GoodLocus.IsExtensionOf (algebraMap B (Localization.AtPrime p) s • Foliation.AllRanks.Global.Assembly.derivationLocalizationExtension p (θ1 - θ2)) ((s : B) • (θ1 - θ2)) :=
      (Foliation.AllRanks.Global.Assembly.derivationLocalizationExtension_isExtensionOf p (θ1 - θ2)).smul (s : B)
    have hZeq : (s : B) • (θ1 - θ2) = Z := Foliation.AllRanks.Global.Assembly.isExtensionOf_localization_injective p h2 hext
    refine ⟨s, ?_⟩
    show (s : B) • (Submodule.Quotient.mk θ1 : Derivation k B B ⧸ T) = (s : B) • Submodule.Quotient.mk θ2
    rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, ← smul_sub, hZeq]
    exact hZ

end Loc

section Compl

variable {O M : Type u} [CommRing O] [IsLocalRing O] [AddCommGroup M] [Module O M]

theorem free_quotient_of_isCompl [IsNoetherianRing O] [Module.Free O M] [Module.Finite O M] {T C : Submodule O M}
    (h : IsCompl T C) : Module.Free O (M ⧸ T) := by
  let e : (M ⧸ T) ≃ₗ[O] C := Submodule.quotientEquivOfIsCompl T C h
  let p := Submodule.projectionOnto C T h.symm
  have hp : Function.Surjective p := fun y => ⟨y, Submodule.projectionOnto_apply_left h.symm y⟩
  haveI : Module.Finite O C := Module.Finite.of_surjective p hp
  haveI : Module.Projective O C :=
    Module.Projective.of_split C.subtype p (Submodule.projectionOnto_comp_subtype h.symm)
  haveI : Module.FinitePresentation O C := Module.finitePresentation_of_finite ..
  haveI : Module.Free O C := Module.free_of_flat_of_isLocalRing
  exact Module.Free.of_equiv e.symm

theorem exists_isCompl_of_projective_quotient {T : Submodule O M} [Module.Projective O (M ⧸ T)] :
    ∃ C : Submodule O M, IsCompl T C := by
  obtain ⟨s, hs⟩ := Module.projective_lifting_property T.mkQ (LinearMap.id) (Submodule.mkQ_surjective T)
  refine ⟨LinearMap.range s, ?_, ?_⟩
  · rw [Submodule.disjoint_def]
    rintro v hvT ⟨w, rfl⟩
    have h1 : T.mkQ (s w) = w := by rw [← LinearMap.comp_apply, hs, LinearMap.id_apply]
    have h0 : w = 0 := by rw [← h1]; exact (Submodule.Quotient.mk_eq_zero T).2 hvT
    rw [h0, map_zero]
  · rw [codisjoint_iff, eq_top_iff]
    intro v _
    have hv : v = (v - s (T.mkQ v)) + s (T.mkQ v) := by abel
    rw [hv]
    refine Submodule.add_mem_sup ?_ ⟨T.mkQ v, rfl⟩
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub]
    have h1 : T.mkQ (s (T.mkQ v)) = T.mkQ v := by rw [← LinearMap.comp_apply, hs, LinearMap.id_apply]
    simp only [Submodule.mkQ_apply] at h1 ⊢
    rw [h1, sub_self]

end Compl

section Spread

variable {k B : Type u} [Field k] [CommRing B] [IsDomain B] [Algebra k B] [Algebra.FiniteType k B]

theorem derivation_module_finite_of_finiteType :
    Module.Finite B (Derivation k B B) := by
  haveI : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k B
  exact Module.Finite.equiv (KaehlerDifferential.linearMapEquivDerivation k B)

theorem exists_basicOpen_isCompl_localizeDerivationModule (T : Submodule B (Derivation k B B)) (q : Ideal B) [q.IsPrime]
    [Module.Free (Localization.AtPrime q) (KaehlerDifferential k (Localization.AtPrime q))]
    [Module.Finite (Localization.AtPrime q) (KaehlerDifferential k (Localization.AtPrime q))]
    (h : ∃ C, IsCompl (localizeDerivationModule T q) C) :
    ∃ g : B, g ∉ q ∧ ∀ (q' : Ideal B) [q'.IsPrime], g ∉ q' → ∃ C, IsCompl (localizeDerivationModule T q') C := by
  haveI : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k B
  haveI := Foliation.AllRanks.Global.Assembly.derivation_module_finite_of_finiteType (k := k) (B := B)
  haveI : Module.FinitePresentation B (Derivation k B B ⧸ T) := Module.finitePresentation_of_finite ..
  have hmem : ∀ (q' : Ideal B) [q'.IsPrime], (⟨q', inferInstance⟩ : PrimeSpectrum B) ∈ Module.freeLocus B
      (Derivation k B B ⧸ T) ↔ Module.Free (Localization.AtPrime q')
        (Derivation k (Localization.AtPrime q') (Localization.AtPrime q') ⧸ localizeDerivationModule T q') := by
    intro q' _
    haveI := Foliation.AllRanks.Global.Assembly.isLocalizedModule_derivationQuotientToLocalizedQuotient q' T
    exact Module.mem_freeLocus_of_isLocalization ⟨q', inferInstance⟩ (Localization.AtPrime q') _ (Foliation.AllRanks.Global.Assembly.derivationQuotientToLocalizedQuotient q' T)
  obtain ⟨C, hC⟩ := h
  let e : (KaehlerDifferential k (Localization.AtPrime q) →ₗ[Localization.AtPrime q] Localization.AtPrime q) ≃ₗ[Localization.AtPrime q]
      Derivation k (Localization.AtPrime q) (Localization.AtPrime q) := KaehlerDifferential.linearMapEquivDerivation k _
  haveI : Module.Free (Localization.AtPrime q) (Derivation k (Localization.AtPrime q) (Localization.AtPrime q)) :=
    Module.Free.of_equiv e
  haveI : Module.Finite (Localization.AtPrime q) (Derivation k (Localization.AtPrime q) (Localization.AtPrime q)) :=
    Module.Finite.equiv e
  have hq : (⟨q, inferInstance⟩ : PrimeSpectrum B) ∈ Module.freeLocus B (Derivation k B B ⧸ T) :=
    (hmem q).2 (Foliation.AllRanks.Global.Assembly.free_quotient_of_isCompl hC)
  obtain ⟨_, ⟨g, rfl⟩, hgq, hsub⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hq
    (Module.isOpen_freeLocus (R := B) (M := Derivation k B B ⧸ T))
  refine ⟨g, hgq, fun q' _ hq' => ?_⟩
  have h1 : (⟨q', inferInstance⟩ : PrimeSpectrum B) ∈ Module.freeLocus B (Derivation k B B ⧸ T) := hsub hq'
  haveI := (hmem q').1 h1
  exact Foliation.AllRanks.Global.Assembly.exists_isCompl_of_projective_quotient

end Spread

end Foliation.AllRanks.Global.Assembly
