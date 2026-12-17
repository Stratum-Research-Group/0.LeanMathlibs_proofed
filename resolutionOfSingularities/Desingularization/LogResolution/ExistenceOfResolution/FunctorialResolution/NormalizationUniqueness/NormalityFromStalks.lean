import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.NormalSchemeSections
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.NormalizationEquivIntegralClosure
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.NormalizationSectionsComparison.DenseOpenIsomorphism
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.NormalizationSectionsComparison.InjectiveSections
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.NormalizationSectionsComparison.IntegralEquationSections
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.NormalizationSectionsComparison.NonZeroDivisorIdeal
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.NormalizationSectionsComparison.NormalizationSectionsComparison
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.BlowupIsoOverDenseOpen
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.BlowupIsoOverDenseOpenSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizationUniqueness.NormalityFromStalks
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizationUniqueness.normal_stalk_source_of_isIso_stalkMap {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) [IsIso (f.stalkMap x)]
    (h : IsDomain (Y.presheaf.stalk (f x)) ∧ IsIntegrallyClosed (Y.presheaf.stalk (f x))) :
    IsDomain (X.presheaf.stalk x) ∧ IsIntegrallyClosed (X.presheaf.stalk x) := by
  obtain ⟨h1, h2⟩ := h
  let φ : Y.presheaf.stalk (f x) ≃+* X.presheaf.stalk x :=
    (asIso (f.stalkMap x)).commRingCatIsoToRingEquiv
  exact ⟨φ.symm.toMulEquiv.isDomain, IsIntegrallyClosed.of_equiv φ⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizationUniqueness.normal_stalk_target_of_isIso_stalkMap {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) [IsIso (f.stalkMap x)]
    (h : IsDomain (X.presheaf.stalk x) ∧ IsIntegrallyClosed (X.presheaf.stalk x)) :
    IsDomain (Y.presheaf.stalk (f x)) ∧ IsIntegrallyClosed (Y.presheaf.stalk (f x)) := by
  obtain ⟨h1, h2⟩ := h
  let φ : Y.presheaf.stalk (f x) ≃+* X.presheaf.stalk x :=
    (asIso (f.stalkMap x)).commRingCatIsoToRingEquiv
  exact ⟨φ.toMulEquiv.isDomain, IsIntegrallyClosed.of_equiv φ.symm⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizationUniqueness.normal_stalk_of_isIso_restrict {X Y : Scheme.{u}} (π : Y ⟶ X) (S' : X.Opens) [IsIso (π ∣_ S')]
    (hY : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalScheme Y) {x : X} (hx : x ∈ S') :
    IsDomain (X.presheaf.stalk x) ∧ IsIntegrallyClosed (X.presheaf.stalk x) := by
  obtain ⟨y, hy, rfl⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.exists_mem_preimage_eq_of_isIso_restrict π S' hx
  haveI := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.NormalizationSectionsComparison.isIso_stalkMap_of_isIso_restrict π S' y hy
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizationUniqueness.normal_stalk_target_of_isIso_stalkMap π y (hY y)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizationUniqueness.isNormal_opens_of_stalks {X : Scheme.{u}} (U : X.Opens)
    (h : ∀ x ∈ U, IsDomain (X.presheaf.stalk x) ∧ IsIntegrallyClosed (X.presheaf.stalk x)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalScheme U := fun y => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizationUniqueness.normal_stalk_source_of_isIso_stalkMap U.ι y (h _ y.2)

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizationUniqueness.isIso_opens_ι_restrict {X : Scheme.{u}} (U : X.Opens) : IsIso (U.ι ∣_ U) := by
  rw [isIso_iff_isOpenImmersion_and_surjective]
  refine ⟨inferInstance, ⟨fun y => ⟨⟨y, by simp⟩, Subtype.ext ?_⟩⟩⟩
  exact morphismRestrict_base_coe U.ι U _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizationUniqueness.exists_nonZeroDivisor_basicOpen_le {S : Scheme.{u}} [IsLocallyNoetherian S] [IsReduced S] (U : S.affineOpens) (S' : S.Opens)
    (hS' : Dense (S' : Set S)) :
    ∃ a ∈ nonZeroDivisors Γ(S, U.1), S.basicOpen a ≤ S' := by
  classical
  haveI : IsNoetherianRing Γ(S, U.1) := IsLocallyNoetherian.component_noetherian U
  have hfin := minimalPrimes.finite_of_isNoetherianRing Γ(S, U.1)
  set s := hfin.toFinset with hs
  have hrad : (⊥ : Ideal Γ(S, U.1)).radical = ⊥ := by
    have := nilradical_eq_zero Γ(S, U.1)
    exact this
  have key : ∀ p ∈ s, ¬ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.NormalizationSectionsComparison.basicOpenLeIdeal U.1 S' ≤ p) := by
    intro p hps hJp
    have hp : p ∈ minimalPrimes Γ(S, U.1) := hfin.mem_toFinset.mp hps
    have hpprime : p.IsPrime := hp.1.1
    obtain ⟨g, hg, hgp⟩ : ∃ g ∈ (s.erase p).inf id, g ∉ p := by
      by_contra hcon
      push Not at hcon
      obtain ⟨q, hq, hqp⟩ := (hpprime.inf_le' (s := s.erase p) (f := id)).mp (fun g hg => hcon g hg)
      obtain ⟨hqne, hqs⟩ := Finset.mem_erase.mp hq
      have hqm : q ∈ minimalPrimes Γ(S, U.1) := hfin.mem_toFinset.mp hqs
      exact hqne (le_antisymm hqp (hp.2 ⟨hqm.1.1, bot_le⟩ hqp))
    have hg0 : g ≠ 0 := fun h => hgp (h ▸ p.zero_mem)
    have hne : ((S.basicOpen g : S.Opens) : Set S).Nonempty := by
      by_contra h
      exact hg0 ((basicOpen_eq_bot_iff g).mp
        ((TopologicalSpace.Opens.not_nonempty_iff_eq_bot _).mp h))
    obtain ⟨x, hxg, hxS⟩ := hS'.inter_open_nonempty _ (S.basicOpen g).isOpen hne
    have hxU : x ∈ U.1 := S.basicOpen_le g hxg
    obtain ⟨f, hfle, hxf⟩ := U.2.exists_basicOpen_le (V := S' ⊓ S.basicOpen g) ⟨x, ⟨hxS, hxg⟩⟩ hxU
    have hfJ : f * g ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.NormalizationSectionsComparison.basicOpenLeIdeal U.1 S' := by
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.NormalizationSectionsComparison.mem_basicOpenLeIdeal, Scheme.basicOpen_mul]
      exact inf_le_left.trans (hfle.trans inf_le_left)
    have hmem : f * g ∈ sInf (minimalPrimes Γ(S, U.1)) := by
      rw [Ideal.mem_sInf]
      intro q hq
      by_cases hqp : q = p
      · exact hqp ▸ hJp hfJ
      · exact q.mul_mem_left f
          (Finset.inf_le (f := id) (Finset.mem_erase.mpr ⟨hqp, hfin.mem_toFinset.mpr hq⟩) hg)
    have h0 : f * g = 0 := by
      have e : sInf (minimalPrimes Γ(S, U.1)) = ⊥ := by
        rw [minimalPrimes, Ideal.sInf_minimalPrimes, hrad]
      rw [e] at hmem
      exact hmem
    have hx : x ∈ S.basicOpen (f * g) := by
      rw [Scheme.basicOpen_mul]; exact ⟨hxf, (hfle hxf).2⟩
    rw [h0, Scheme.basicOpen_zero] at hx
    exact hx
  have hnot : ¬ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.NormalizationSectionsComparison.basicOpenLeIdeal U.1 S' : Set Γ(S, U.1)) ⊆
      ⋃ i ∈ (↑s : Set (Ideal Γ(S, U.1))), ((id i : Ideal Γ(S, U.1)) : Set Γ(S, U.1))) := fun h => by
    obtain ⟨p, hp, hle⟩ := (Ideal.subset_union_prime (f := id) ⊥ ⊥
      (fun p hp _ _ => (hfin.mem_toFinset.mp hp).1.1)).mp h
    exact key p hp hle
  obtain ⟨a, haJ, ha⟩ := Set.not_subset.mp hnot
  refine ⟨a, ?_, haJ⟩
  have hkey : ∀ y : Γ(S, U.1), a * y = 0 → y = 0 := by
    intro y hy
    by_contra hy0
    apply ha
    have hu := Ideal.iUnion_minimalPrimes (I := (⊥ : Ideal Γ(S, U.1)))
    have hmem : a ∈ ⋃ p ∈ (⊥ : Ideal Γ(S, U.1)).minimalPrimes, p := by
      rw [hu]
      refine ⟨y, ?_, ?_⟩
      · rw [hrad]; exact hy0
      · rw [hrad, hy]; exact Ideal.zero_mem _
    rw [hs, Set.Finite.coe_toFinset]
    simpa only [id] using hmem
  rw [mem_nonZeroDivisors_iff]
  exact ⟨hkey, fun z hz => hkey z ((mul_comm _ _).trans hz)⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizationUniqueness.normal_sections_integralClosure {S X : Scheme.{u}} [IsLocallyNoetherian S] [IsReduced S] (π : X ⟶ S)
    [QuasiCompact π] [QuasiSeparated π] (hX : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalScheme X) (S' : S.Opens) (hS'd : Dense (S' : Set S))
    (hXd : Dense ((π ⁻¹ᵁ S' : X.Opens) : Set X)) [IsIso (π ∣_ S')] (U : S.affineOpens) :
    letI := (π.app U.1).hom.toAlgebra
    Nonempty (integralClosure Γ(S, U.1) Γ(X, π ⁻¹ᵁ U.1) ≃ₐ[Γ(S, U.1)]
      integralClosure Γ(S, U.1) (FractionRing Γ(S, U.1))) := by
  have happ : ∀ V : S.Opens, V ≤ S' → IsIso (π.app V) := fun V hV => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.NormalizationSectionsComparison.isIso_app_of_le π S' V hV
  have hst : ∀ x : X, π x ∈ S' → IsIso (π.stalkMap x) := fun x hx => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.NormalizationSectionsComparison.isIso_stalkMap_of_isIso_restrict π S' x hx
  haveI : IsReduced X := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.isReduced_of_isNormalScheme hX
  obtain ⟨a, ha, haS⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizationUniqueness.exists_nonZeroDivisor_basicOpen_le U S' hS'd
  letI := (π.app U.1).hom.toAlgebra
  have hnzd : ∀ x ∈ nonZeroDivisors Γ(S, U.1),
      algebraMap Γ(S, U.1) Γ(X, π ⁻¹ᵁ U.1) x ∈ nonZeroDivisors Γ(X, π ⁻¹ᵁ U.1) := by
    intro x hx
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.NormalizationSectionsComparison.appLE_mem_nonZeroDivisors π S' hXd hst U (π ⁻¹ᵁ U.1) le_rfl x hx
    rw [Scheme.Hom.appLE_eq_app] at this
    exact this
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.NormalizationSectionsComparison.integralClosureEquiv_of_birational (A := Γ(S, U.1)) (B := Γ(X, π ⁻¹ᵁ U.1))
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.NormalizationSectionsComparison.app_injective π S' happ U a ha haS) hnzd
    (fun b => by
      obtain ⟨n, c, hc⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.NormalizationSectionsComparison.exists_mul_eq_app π S' happ U a (hnzd a ha) haS b
      exact ⟨a ^ n, pow_mem ha n, c, hc⟩)
    (fun x hx c m r h => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.NormalizationSectionsComparison.exists_eq_app_of_integral_equation π hX S' hXd hst U x hx c m r h)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizationUniqueness.normalization_sections_integralClosure {S X : Scheme.{u}} [IsLocallyNoetherian S] [IsReduced S] (π : X ⟶ S)
    [QuasiCompact π] [QuasiSeparated π] (hX : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalScheme X) (S' : S.Opens) (hS'd : Dense (S' : Set S))
    (hXd : Dense ((π ⁻¹ᵁ S' : X.Opens) : Set X)) [IsIso (π ∣_ S')] (U : S.affineOpens)
    (q : π.normalization ⟶ S) (hq : q = π.fromNormalization) :
    letI := (q.app U.1).hom.toAlgebra
    Nonempty (Γ(π.normalization, q ⁻¹ᵁ U.1) ≃ₐ[Γ(S, U.1)]
      integralClosure Γ(S, U.1) (FractionRing Γ(S, U.1))) := by
  subst hq
  obtain ⟨e⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizationUniqueness.normal_sections_integralClosure π hX S' hS'd hXd U
  letI := (π.app U.1).hom.toAlgebra
  letI := (π.fromNormalization.app U.1).hom.toAlgebra
  let f : Γ(π.normalization, π.fromNormalization ⁻¹ᵁ U.1) ≃+*
      integralClosure Γ(S, U.1) Γ(X, π ⁻¹ᵁ U.1) :=
    (π.normalizationObjIso U.2).commRingCatIsoToRingEquiv
  have hf : ∀ x, f (algebraMap Γ(S, U.1) _ x) = algebraMap Γ(S, U.1) _ x := by
    intro x
    have h2 : (π.fromNormalization.app U.1).hom x = (π.normalizationObjIso U.2).inv.hom
        (algebraMap Γ(S, U.1) (integralClosure Γ(S, U.1) Γ(X, π ⁻¹ᵁ U.1)) x) := by
      rw [Scheme.Hom.fromNormalization_app π U.2]
      rfl
    change (π.normalizationObjIso U.2).hom.hom ((π.fromNormalization.app U.1).hom x) = _
    rw [h2, ← CommRingCat.comp_apply, Iso.inv_hom_id, CommRingCat.id_apply]
  exact ⟨(AlgEquiv.ofRingEquiv (f := f) hf).trans e⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizationUniqueness.finite_normal_sections_integralClosure {S X : Scheme.{u}} [IsLocallyNoetherian S] [IsReduced S] (π : X ⟶ S)
    [IsFinite π] (hX : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalScheme X) (S' : S.Opens) (hS'd : Dense (S' : Set S))
    (hXd : Dense ((π ⁻¹ᵁ S' : X.Opens) : Set X)) [IsIso (π ∣_ S')] (U : S.affineOpens) :
    letI := (π.app U.1).hom.toAlgebra
    Nonempty (Γ(X, π ⁻¹ᵁ U.1) ≃ₐ[Γ(S, U.1)] integralClosure Γ(S, U.1) (FractionRing Γ(S, U.1))) := by
  obtain ⟨e⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizationUniqueness.normal_sections_integralClosure π hX S' hS'd hXd U
  letI := (π.app U.1).hom.toAlgebra
  have hi : (π.app U.1).hom.IsIntegral := IsIntegralHom.isIntegral_app π U.1 U.2
  have hint : Algebra.IsIntegral Γ(S, U.1) Γ(X, π ⁻¹ᵁ U.1) := ⟨fun y => hi y⟩
  have htop : integralClosure Γ(S, U.1) Γ(X, π ⁻¹ᵁ U.1) = ⊤ := integralClosure_eq_top_iff.mpr hint
  exact ⟨(Subalgebra.topEquiv.symm.trans (Subalgebra.equivOfEq _ _ htop.symm)).trans e⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizationUniqueness.integralClosure_algHom_eq_self {A : Type u} [CommRing A]
    (h : integralClosure A (FractionRing A) →ₐ[A] integralClosure A (FractionRing A))
    (x : integralClosure A (FractionRing A)) : h x = x := by
  obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (nonZeroDivisors A) (x : FractionRing A)
  have h1 : x * algebraMap A _ (s : A) = algebraMap A _ a := Subtype.ext (by simpa using hs)
  have h2 : h x * algebraMap A _ (s : A) = algebraMap A _ a := by
    rw [← AlgHom.commutes h a, ← h1, map_mul, AlgHom.commutes]
  have hu : IsUnit (algebraMap A (FractionRing A) (s : A)) := IsLocalization.map_units _ s
  apply Subtype.ext
  have h3 := congrArg (fun y : integralClosure A (FractionRing A) => (y : FractionRing A)) (h2.trans h1.symm)
  simp only [MulMemClass.coe_mul] at h3
  have h4 : (((h x : integralClosure A (FractionRing A)) : FractionRing A) - x) *
      algebraMap A (FractionRing A) (s : A) = 0 := by
    rw [sub_mul]
    simpa [sub_eq_zero] using h3
  exact sub_eq_zero.mp ((hu.mul_left_eq_zero).mp h4)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizationUniqueness.bijective_of_integralClosure_equiv {A B C : Type u} [CommRing A] [CommRing B] [CommRing C] [Algebra A B] [Algebra A C]
    (eB : B ≃ₐ[A] integralClosure A (FractionRing A)) (eC : C ≃ₐ[A] integralClosure A (FractionRing A))
    (g : B →ₐ[A] C) : Function.Bijective g := by
  have key : ∀ b, g b = eC.symm (eB b) := by
    intro b
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizationUniqueness.integralClosure_algHom_eq_self (((eC : C →ₐ[A] _).comp g).comp (eB.symm : _ →ₐ[A] B)) (eB b)
    change eC (g (eB.symm (eB b))) = eB b at this
    rw [AlgEquiv.symm_apply_apply] at this
    rw [← this, AlgEquiv.symm_apply_apply]
  have : (g : B → C) = eC.symm ∘ eB := funext key
  rw [this]
  exact eC.symm.bijective.comp eB.bijective

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizationUniqueness.NormalityFromStalks
