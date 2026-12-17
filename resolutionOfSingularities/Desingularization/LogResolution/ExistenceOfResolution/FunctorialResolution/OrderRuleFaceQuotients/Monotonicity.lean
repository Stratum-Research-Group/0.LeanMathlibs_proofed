import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.MonoidalRules
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.OrderRules
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderRuleFaceQuotients.BoundedDecomposition
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderRuleFaceQuotients.FaceElements
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderRuleFaceQuotients.Monotonicity
universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderRuleFaceQuotients.mem_image_of_face_quotient (O : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.OrderRule.{u}) (hO : O.IsAdmissible) (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.MonoidClass.{u}) (M M' : Type u) [CommMonoid M] [CommMonoid M']
    (hT : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.HasFinitelyManyTypes T) (hM : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.IsToricMonoid M) (hM' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.IsToricMonoid M') (hTM : T M) (hTM' : T M') (q : M →* M') (hq : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.IsFaceQuotient q)
    (m' : M') (hm' : m' ∈ O.toMonoidalRule.centerSet T M') : m' ∈ q '' O.toMonoidalRule.centerSet T M := by
  classical
  obtain ⟨m₀, rfl⟩ := hq.1 m'
  obtain ⟨c, hqc, hc⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderRuleFaceQuotients.exists_face_element hM.2.2.1 (q := q) hM'.2.1
  obtain ⟨L, -, hL⟩ := hO.2.2.2.1 T M hT hM hTM
  obtain ⟨D, hD⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderRuleFaceQuotients.exists_bounded_decomposition hM.2.2.1 c (L.image Prod.fst)
  refine ⟨m₀ * c ^ D, ?_, by rw [map_mul, map_pow, hqc, one_pow, mul_one]⟩
  intro u
  obtain ⟨u₁, w, rfl, hu₁c, hw⟩ := hD u
  obtain ⟨u', hu'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderRuleFaceQuotients.exists_factor_through_face_quotient hq u₁ (hc u₁ hu₁c)
  have hface := hO.2.2.1 T M M' hT hM hM' hTM hTM' q hq u'
  rw [hu'] at hface
  have h1 : O.order T M u₁ ≤ Multiplicative.toAdd (u₁ m₀) := by
    have := hm' u'
    rw [hface] at this
    rwa [← MonoidHom.comp_apply, hu'] at this
  obtain ⟨p, hp, hpeq⟩ := (hL u₁).2
  have h2 := (hL (u₁ * w)).1 p hp
  have h3 := hw p.1 (Finset.mem_image_of_mem _ hp)
  simp only [MonoidHom.mul_apply, toAdd_mul, map_mul, map_pow, toAdd_pow, smul_eq_mul, hu₁c, zero_add] at h2 h3 ⊢
  push_cast at h2 hpeq
  zify at h1 h3 ⊢
  linarith

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderRuleFaceQuotients.order_rule_monotone : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.MonoidalRuleOfOrderRuleAdmissible.{u} := by
  intro O hO
  obtain ⟨hiso, hzero, hface, hpl, hfg, hchart⟩ := hO
  refine ⟨?_, ?_, ?_, hfg, ?_, hchart⟩
  · intro T M M' _ _ hM hM' hTM hTM' e
    ext m'
    constructor
    · intro hm'
      refine ⟨e.symm m', fun u => ?_, e.apply_symm_apply m'⟩
      have h := hiso T M M' hM hM' hTM hTM' e (u.comp e.symm.toMonoidHom)
      have hc : (u.comp e.symm.toMonoidHom).comp e.toMonoidHom = u := by
        ext m; simp
      rw [hc] at h
      have := hm' (u.comp e.symm.toMonoidHom)
      rw [h] at this
      simpa using this
    · rintro ⟨m, hm, rfl⟩ u'
      rw [hiso T M M' hM hM' hTM hTM' e u']
      simpa using hm (u'.comp e.toMonoidHom)
  · intro T M _ a ha b u
    have := ha u
    rw [map_mul, toAdd_mul]
    omega
  · intro T M _ ⟨z, hz⟩ u
    have hu : u = 1 := by
      refine MonoidHom.ext fun m => ?_
      have h := congrArg (fun x => Multiplicative.toAdd (u x)) (hz m)
      simp only [map_mul, toAdd_mul] at h
      have h0 : Multiplicative.toAdd (u m) = 0 := by omega
      rw [MonoidHom.one_apply]
      exact Multiplicative.toAdd.injective (h0.trans toAdd_one.symm)
    rw [hu, hzero]
    exact Nat.zero_le _
  · intro T M M' _ _ hT hM hM' hTM hTM' q hq
    ext m'
    constructor
    · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderRuleFaceQuotients.mem_image_of_face_quotient O ⟨hiso, hzero, hface, hpl, hfg, hchart⟩ T M M' hT hM hM' hTM hTM' q hq m'
    · rintro ⟨m, hm, rfl⟩ u'
      rw [hface T M M' hT hM hM' hTM hTM' q hq u']
      simpa using hm (u'.comp q)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderRuleFaceQuotients.Monotonicity
