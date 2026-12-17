import Foliation.AllRanks.Global.Assembly.SchemeSectionBridge
import Foliation.AllRanks.Global.Assembly.TangentSGOffBoundary

open Foliation.Statement.RationalCharts Foliation.Statement Foliation.AllRanks.Local.GoodLocus Foliation.AllRanks.Global.Assembly

set_option linter.style.haveILetI false

universe u

namespace Foliation.AllRanks.Global.Assembly

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

noncomputable def localizationAtPrimeEquivSubalgebraLocalization (S : Subalgebra k K) (Q : Ideal S) [Q.IsPrime] :
    Localization.AtPrime Q ≃ₐ[k] localizationAt S Q :=
  (AlgEquiv.ofInjective (localizationEmbedding S Q) (localizationEmbedding_injective S Q)).trans
    (Subalgebra.equivOfEq _ _ (SetLike.coe_injective (localizationEmbedding_range S Q)))

theorem localizationAtPrimeEquivSubalgebraLocalization_apply (S : Subalgebra k K) (Q : Ideal S) [Q.IsPrime] (y : Localization.AtPrime Q) :
    ((localizationAtPrimeEquivSubalgebraLocalization S Q y : localizationAt S Q) : K) = localizationEmbedding S Q y := rfl

theorem localizationAtPrimeEquivSubalgebraLocalization_symm_apply (S : Subalgebra k K) (Q : Ideal S) [Q.IsPrime] (z : localizationAt S Q) :
    localizationEmbedding S Q ((localizationAtPrimeEquivSubalgebraLocalization S Q).symm z) = (z : K) := by
  rw [← localizationAtPrimeEquivSubalgebraLocalization_apply, AlgEquiv.apply_symm_apply]

instance instIsLocalRingSubalgebraLocalization (S : Subalgebra k K) (Q : Ideal S) [Q.IsPrime] : IsLocalRing (localizationAt S Q) :=
  IsLocalRing.of_surjective' ((localizationAtPrimeEquivSubalgebraLocalization S Q : Localization.AtPrime Q →+* localizationAt S Q)) (localizationAtPrimeEquivSubalgebraLocalization S Q).surjective

variable (F : Submodule K (Derivation k K K))

theorem exists_mem_restrict_eq_of_mem_localizeDerivationModule (S : Subalgebra k K) (Q : Ideal S) [Q.IsPrime]
    (δ : Derivation k (Localization.AtPrime Q) (Localization.AtPrime Q)) (hδ : δ ∈ localizeDerivationModule (foliationTangentSubmodule F S) Q) :
    ∃ D ∈ F, ∀ y, D (localizationEmbedding S Q y) = localizationEmbedding S Q (δ y) := by
  unfold localizeDerivationModule at hδ
  induction hδ using Submodule.span_induction with
  | mem δ hδ =>
    obtain ⟨V, ⟨D, hD, hVD⟩, hVδ⟩ := hδ
    refine ⟨D, hD, localizationEmbedding_derivation_eq S Q δ D (fun s => ?_)⟩
    rw [hVδ, localizationEmbedding_algebraMap]
    exact (hVD s).symm
  | zero => exact ⟨0, Submodule.zero_mem _, fun y => by simp⟩
  | add δ η _ _ h1 h2 =>
    obtain ⟨D, hD, h⟩ := h1
    obtain ⟨D', hD', h'⟩ := h2
    exact ⟨D + D', Submodule.add_mem _ hD hD', fun y => by simp [h, h']⟩
  | smul c δ _ h =>
    obtain ⟨D, hD, h⟩ := h
    exact ⟨localizationEmbedding S Q c • D, Submodule.smul_mem _ _ hD, fun y => by simp [h]⟩

theorem mem_localizeDerivationModule_of_restrict_eq (S : Subalgebra k K) (hS : S.FG) (Q : Ideal S) [Q.IsPrime]
    (δ : Derivation k (Localization.AtPrime Q) (Localization.AtPrime Q)) (D : Derivation k K K)
    (hD : D ∈ F) (h : ∀ y, D (localizationEmbedding S Q y) = localizationEmbedding S Q (δ y)) : δ ∈ localizeDerivationModule (foliationTangentSubmodule F S) Q := by
  classical
  obtain ⟨G, hG⟩ := hS
  have hGS : ∀ g ∈ G, g ∈ S := fun g hg => hG ▸ Algebra.subset_adjoin (Finset.mem_coe.2 hg)
  have hden : ∀ s : S, ∃ a : S, ∃ t : Q.primeCompl, ((t : S) : K) * D (s : K) = (a : K) := by
    intro s
    obtain ⟨⟨a, t⟩, hy⟩ := IsLocalization.surj Q.primeCompl (δ (algebraMap S (Localization.AtPrime Q) s))
    refine ⟨a, t, ?_⟩
    have hy : δ (algebraMap S (Localization.AtPrime Q) s) * algebraMap S (Localization.AtPrime Q) (t : S) =
      algebraMap S (Localization.AtPrime Q) a := hy
    have := congrArg (localizationEmbedding S Q) hy
    rw [map_mul, localizationEmbedding_algebraMap, localizationEmbedding_algebraMap, ← h, localizationEmbedding_algebraMap] at this
    linear_combination this
  obtain ⟨t0, ht0⟩ := exists_derivation_clear_denominators S Q D hden G hGS
  have key : ∀ z ∈ Algebra.adjoin k (G : Set K), ((t0 : S) : K) * D z ∈ S := by
    intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem g hg => exact ht0 g hg
    | algebraMap c => rw [Derivation.map_algebraMap, mul_zero]; exact S.zero_mem
    | add a b _ _ ha hb => rw [map_add, mul_add]; exact S.add_mem ha hb
    | mul a b ha' hb' ha hb =>
      have haS : a ∈ S := hG ▸ ha'
      have hbS : b ∈ S := hG ▸ hb'
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul,
        show ((t0 : S) : K) * (a * D b + b * D a) = a * (((t0 : S) : K) * D b) + b * (((t0 : S) : K) * D a) by ring]
      exact S.add_mem (S.mul_mem haS hb) (S.mul_mem hbS ha)
  have hW : ∀ s : S, ((t0 : S) : K) * D (s : K) ∈ S := fun s => key s (hG.symm ▸ s.2)
  let Wl : S →ₗ[k] S :=
    { toFun := fun s => ⟨((t0 : S) : K) * D (s : K), hW s⟩
      map_add' := fun a b => Subtype.ext (by simp [mul_add])
      map_smul' := fun c a => Subtype.ext (by simp) }
  let W : Derivation k S S := Derivation.mk' Wl (fun a b => Subtype.ext (by
    simp only [Wl, LinearMap.coe_mk, AddHom.coe_mk, Subalgebra.coe_mul, Derivation.leibniz, smul_eq_mul,
      Subalgebra.coe_add]
    ring))
  have hWapp : ∀ s : S, ((W s : S) : K) = ((t0 : S) : K) * D (s : K) := fun s => rfl
  have hWTT : W ∈ foliationTangentSubmodule F S := ⟨((t0 : S) : K) • D, Submodule.smul_mem _ _ hD, fun s => by
    rw [hWapp, Derivation.smul_apply, smul_eq_mul]⟩
  have hgen : algebraMap S (Localization.AtPrime Q) t0 • δ ∈ localizeDerivationModule (foliationTangentSubmodule F S) Q := by
    unfold localizeDerivationModule
    refine Submodule.subset_span ⟨W, hWTT, fun b => localizationEmbedding_injective S Q ?_⟩
    rw [Derivation.smul_apply, smul_eq_mul, map_mul, localizationEmbedding_algebraMap, ← h, localizationEmbedding_algebraMap, localizationEmbedding_algebraMap,
      hWapp]
  have hu : IsUnit (algebraMap S (Localization.AtPrime Q) t0) :=
    (IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime Q) Q t0).2 t0.2
  obtain ⟨u, hu⟩ := hu
  have hδ : δ = ((u⁻¹ : (Localization.AtPrime Q)ˣ) : Localization.AtPrime Q) •
      (algebraMap S (Localization.AtPrime Q) t0 • δ) := by
    rw [← hu, smul_smul, Units.inv_mul, one_smul]
  rw [hδ]
  exact Submodule.smul_mem _ _ hgen

theorem conj_localizeDerivationModule_mem_subringTangent_localization (S : Subalgebra k K) (Q : Ideal S) [Q.IsPrime] :
    ∀ δ ∈ localizeDerivationModule (foliationTangentSubmodule F S) Q, conjDerivation (localizationAtPrimeEquivSubalgebraLocalization S Q) δ ∈ foliationTangentSubmodule F (localizationAt S Q) := by
  intro δ hδ
  obtain ⟨D, hD, h⟩ := exists_mem_restrict_eq_of_mem_localizeDerivationModule F S Q δ hδ
  refine ⟨D, hD, fun a => ?_⟩
  obtain ⟨y, rfl⟩ := (localizationAtPrimeEquivSubalgebraLocalization S Q).surjective a
  rw [conjDerivation_apply_map, localizationAtPrimeEquivSubalgebraLocalization_apply, localizationAtPrimeEquivSubalgebraLocalization_apply]
  exact (h y).symm

theorem conj_subringTangent_localization_mem_localizeDerivationModule (S : Subalgebra k K) (hS : S.FG) (Q : Ideal S) [Q.IsPrime] :
    ∀ δ' ∈ foliationTangentSubmodule F (localizationAt S Q), conjDerivation (localizationAtPrimeEquivSubalgebraLocalization S Q).symm δ' ∈ localizeDerivationModule (foliationTangentSubmodule F S) Q := by
  rintro δ' ⟨D, hD, hδ'⟩
  refine mem_localizeDerivationModule_of_restrict_eq F S hS Q _ D hD (fun y => ?_)
  rw [conjDerivation_apply, AlgEquiv.symm_symm, localizationAtPrimeEquivSubalgebraLocalization_symm_apply, ← localizationAtPrimeEquivSubalgebraLocalization_apply]
  exact (hδ' _).symm

theorem conj_symm_symm_localizeDerivationModule_mem_subringTangent_localization (S : Subalgebra k K) (Q : Ideal S) [Q.IsPrime] :
    ∀ δ ∈ localizeDerivationModule (foliationTangentSubmodule F S) Q, conjDerivation (localizationAtPrimeEquivSubalgebraLocalization S Q).symm.symm δ ∈ foliationTangentSubmodule F (localizationAt S Q) := by
  intro δ hδ; rw [AlgEquiv.symm_symm]; exact conj_localizeDerivationModule_mem_subringTangent_localization F S Q δ hδ

theorem isFreeStronglyGoodAtSubring_subalgebraLocalization_iff_localizeDerivationModule (S : Subalgebra k K) (hS : S.FG) (Q : Ideal S) [Q.IsPrime] :
    IsFreeStronglyGoodAtSubring F (localizationAt S Q) ↔
      Module.Free (Localization.AtPrime Q) (localizeDerivationModule (foliationTangentSubmodule F S) Q) ∧
      Module.Finite (Localization.AtPrime Q) (localizeDerivationModule (foliationTangentSubmodule F S) Q) ∧ IsStronglyGood (localizeDerivationModule (foliationTangentSubmodule F S) Q) := by
  have h1 := conj_localizeDerivationModule_mem_subringTangent_localization F S Q
  have h2 := conj_subringTangent_localization_mem_localizeDerivationModule F S hS Q
  have h1' := conj_symm_symm_localizeDerivationModule_mem_subringTangent_localization F S Q
  constructor
  · rintro ⟨_, hfr, hfi, hsg⟩
    exact ⟨(free_finite_of_conjDerivation _ h2 h1').1 hfr, (free_finite_of_conjDerivation _ h2 h1').2 hfi,
      isStronglyGood_of_conjDerivation _ h2 h1' hsg⟩
  · rintro ⟨hfr, hfi, hsg⟩
    exact ⟨inferInstance, (free_finite_of_conjDerivation _ h1 h2).1 hfr, (free_finite_of_conjDerivation _ h1 h2).2 hfi,
      isStronglyGood_of_conjDerivation _ h1 h2 hsg⟩

theorem isRegularLocalRing_subalgebraLocalization_iff (S : Subalgebra k K) (Q : Ideal S) [Q.IsPrime] :
    IsRegularLocalRing (localizationAt S Q) ↔ IsRegularLocalRing (Localization.AtPrime Q) :=
  ⟨fun _ => IsRegularLocalRing.of_ringEquiv (localizationAtPrimeEquivSubalgebraLocalization S Q).toRingEquiv.symm,
   fun _ => IsRegularLocalRing.of_ringEquiv (localizationAtPrimeEquivSubalgebraLocalization S Q).toRingEquiv⟩

theorem subringTangent_finite_of_fg (S : Subalgebra k K) (hS : S.FG) : Module.Finite S (foliationTangentSubmodule F S) := by
  classical
  haveI : Algebra.FiniteType k S := (Subalgebra.fg_iff_finiteType S).mp hS
  haveI : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing k S
  obtain ⟨s, hs⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra k S).FG)
  let ev : foliationTangentSubmodule F S →ₗ[S] (s → S) :=
    { toFun := fun θ g => (θ : Derivation k S S) g
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective ev := by
    intro θ θ' h
    apply Subtype.ext
    apply Derivation.ext_of_adjoin_eq_top (s : Set S) hs
    intro g hg
    exact congrFun h ⟨g, hg⟩
  haveI := isNoetherian_of_injective ev hinj
  exact Module.IsNoetherian.finite S _

theorem derivation_ext_of_eq_on_fraction_generators (S : Subalgebra k K)
    (hfrac : ∀ z : K, ∃ a ∈ S, ∃ b ∈ S, b ≠ 0 ∧ z = a / b) (D E : Derivation k K K)
    (h : ∀ a ∈ S, D a = E a) : D = E := by
  ext z
  obtain ⟨a, ha, b, hb, -, rfl⟩ := hfrac z
  rw [Derivation.leibniz_div, Derivation.leibniz_div, h a ha, h b hb]

end Foliation.AllRanks.Global.Assembly
