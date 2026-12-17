import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.NormalSchemeSections
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.NormalizedBlowupBaseChange
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.NormalizationSectionsComparison.NonZeroDivisorIdeal
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

universe u

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.NormalizationSectionsComparison.basicOpenLeIdeal {S : Scheme.{u}} (U : S.Opens) (S' : S.Opens) : Ideal Γ(S, U) where
  carrier := {f | S.basicOpen f ≤ S'}
  add_mem' {f g} hf hg := fun x hx =>
    (S.basicOpen_add_le f g hx).elim (fun h => hf h) (fun h => hg h)
  zero_mem' := by
    show S.basicOpen (0 : Γ(S, U)) ≤ S'
    rw [Scheme.basicOpen_zero]; exact bot_le
  smul_mem' c f hf := by
    show S.basicOpen (c * f) ≤ S'
    rw [Scheme.basicOpen_mul]; exact inf_le_right.trans hf

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.NormalizationSectionsComparison.mem_basicOpenLeIdeal {S : Scheme.{u}} {U S' : S.Opens} (f : Γ(S, U)) :
    f ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.NormalizationSectionsComparison.basicOpenLeIdeal U S' ↔ S.basicOpen f ≤ S' := Iff.rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.NormalizationSectionsComparison.exists_nonZeroDivisor_basicOpen_le {S : Scheme.{u}} [IsNoetherian S] [IsReduced S] (U : S.affineOpens) (S' : S.Opens)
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

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.NormalizationSectionsComparison.appLE_mem_nonZeroDivisors {S X : Scheme.{u}} [IsReduced X] (π : X ⟶ S) (S' : S.Opens)
    (hXd : Dense ((π ⁻¹ᵁ S' : X.Opens) : Set X)) (hst : ∀ x : X, π x ∈ S' → IsIso (π.stalkMap x))
    (U : S.affineOpens) (V : X.Opens) (hV : V ≤ π ⁻¹ᵁ U.1) (a : Γ(S, U.1))
    (ha : a ∈ nonZeroDivisors Γ(S, U.1)) :
    π.appLE U.1 V hV a ∈ nonZeroDivisors Γ(X, V) := by
  have key : ∀ g : Γ(X, V), π.appLE U.1 V hV a * g = 0 → g = 0 := by
    intro g hfg
    by_contra hg
    have hbot : X.basicOpen g ≠ ⊥ := (basicOpen_eq_bot_iff g).not.mpr hg
    have hne : ((X.basicOpen g : X.Opens) : Set X).Nonempty := by
      by_contra h
      exact hbot ((TopologicalSpace.Opens.not_nonempty_iff_eq_bot _).mp h)
    obtain ⟨w, hwg, hwS⟩ := hXd.inter_open_nonempty _ (X.basicOpen g).isOpen hne
    have hwV : w ∈ V := X.basicOpen_le g hwg
    have hwU : π w ∈ U.1 := hV hwV
    have hunit : IsUnit (X.presheaf.germ V w hwV g) := (X.mem_basicOpen g w hwV).mp hwg
    have h0 : X.presheaf.germ V w hwV (π.appLE U.1 V hV a) = 0 := by
      have := congrArg (X.presheaf.germ V w hwV) hfg
      rw [map_mul, map_zero] at this
      exact (hunit.mul_left_eq_zero).mp this
    have hst' : π.stalkMap w (S.presheaf.germ U.1 (π w) hwU a) = 0 := by
      rw [Scheme.Hom.germ_stalkMap_apply, ← h0]
      have e : π.appLE U.1 V hV a = X.presheaf.map (homOfLE hV).op (π.app U.1 a) := rfl
      rw [e, TopCat.Presheaf.germ_res_apply]
    have hiso := hst w hwS
    have hinj := (asIso (π.stalkMap w)).commRingCatIsoToRingEquiv.injective
    have hgerm : S.presheaf.germ U.1 (π w) hwU a = 0 := by
      apply hinj
      change π.stalkMap w (S.presheaf.germ U.1 (π w) hwU a) = π.stalkMap w 0
      rw [hst', map_zero]
    let _ := TopCat.Presheaf.algebra_section_stalk S.presheaf (⟨π w, hwU⟩ : U.1)
    have hl : IsLocalization.AtPrime (S.presheaf.stalk (π w)) (U.2.primeIdealOf ⟨π w, hwU⟩).asIdeal :=
      U.2.isLocalization_stalk ⟨π w, hwU⟩
    obtain ⟨t, ht⟩ := (IsLocalization.map_eq_zero_iff
      (U.2.primeIdealOf ⟨π w, hwU⟩).asIdeal.primeCompl (S.presheaf.stalk (π w)) a).mp hgerm
    have ht0 : (t : Γ(S, U.1)) = 0 := (mem_nonZeroDivisors_iff.mp ha).1 _ ((mul_comm _ _).trans ht)
    exact t.2 (ht0 ▸ Ideal.zero_mem _)
  rw [mem_nonZeroDivisors_iff]
  exact ⟨key, fun z hz => key z ((mul_comm _ z).trans hz)⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.NormalizationSectionsComparison.NonZeroDivisorIdeal
