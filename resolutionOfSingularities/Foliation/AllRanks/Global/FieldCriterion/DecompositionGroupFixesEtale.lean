import Foliation.AllRanks.Global.FieldCriterion.UnramifiedRigidityDecompositionRing

noncomputable section
universe u
namespace Foliation.AllRanks.Global.FieldCriterion
open Desingularization.LogRegularModels Compat.Torification Classical
variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem algEquiv_mem_localizationAt_of_stable {K : IntermediateField k E} {R : Subalgebra k E} {P : Ideal R} (hP : P.IsPrime)
    (σ : E ≃ₐ[K] E) (hσR : ∀ y ∈ R, σ y ∈ R) (hσP : ∀ y ∈ R, (σ y ∈ Stages.idealSet P ↔ y ∈ Stages.idealSet P))
    {y : E} (hy : y ∈ localizationAt R P) : σ y ∈ localizationAt R P := by
  obtain ⟨a, b, hb, rfl⟩ := (InvariantIdeals.mem_localizationAt_iff_div hP).1 hy
  refine (InvariantIdeals.mem_localizationAt_iff_div hP).2 ⟨⟨σ a, hσR _ a.2⟩, ⟨σ b, hσR _ b.2⟩, ?_, by simp [map_div₀]⟩
  intro hσb
  have : (σ b : E) ∈ Stages.idealSet P := mem_idealSet_iff_exists_mem_ideal.2 ⟨hσR _ b.2, hσb⟩
  exact hb (mem_idealSet_iff_exists_mem_ideal.1 ((hσP _ b.2).1 this) |>.2)

theorem algEquiv_apply_algebraMap_base {K : IntermediateField k E} (σ : E ≃ₐ[K] E) (c : k) : σ (algebraMap k E c) = algebraMap k E c := by
  have : algebraMap k E c = ((algebraMap k K c : K) : E) := rfl
  rw [this]; exact σ.commutes (algebraMap k K c)

theorem eq_self_on_isEtaleOver_of_decomposition {K : IntermediateField k E} {C S R : Subalgebra k E} (hE : Stages.IsEtaleOver C S)
    (P : Ideal R) (hP : P.IsPrime) (hres : ∀ y ∈ R, ∃ c : k, y - algebraMap k E c ∈ Stages.idealSet P)
    (σ : E ≃ₐ[K] E) (hσR : ∀ y ∈ R, σ y ∈ R) (hσP : ∀ y ∈ R, (σ y ∈ Stages.idealSet P ↔ y ∈ Stages.idealSet P))
    (hσC : ∀ c ∈ C, σ c = c) (hSV : S ≤ localizationAt R P) : ∀ s ∈ S, σ s = s := by
  obtain ⟨hCS, he⟩ := hE
  letI : Algebra C S := (Subalgebra.inclusion hCS).toRingHom.toAlgebra
  haveI : Algebra.Etale C S := he
  let V : Subring E := (localizationAt R P).toSubring
  haveI : IsLocalRing V := isLocalRing_localizationAt' hP
  have hσV : ∀ y ∈ localizationAt R P, σ y ∈ localizationAt R P := fun y hy => algEquiv_mem_localizationAt_of_stable hP σ hσR hσP hy
  let ι : C →+* V :=
    { toFun := fun c => ⟨c, hSV (hCS c.2)⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  letI : Algebra C V := ι.toAlgebra
  let f : S →ₐ[C] V :=
    { toFun := fun s => ⟨s, hSV s.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl, commutes' := fun _ => rfl }
  let g : S →ₐ[C] V :=
    { toFun := fun s => ⟨σ s, hσV _ (hSV s.2)⟩,
      map_one' := by ext; simp,
      map_mul' := fun _ _ => by ext; simp,
      map_zero' := by ext; simp,
      map_add' := fun _ _ => by ext; simp,
      commutes' := fun c => by
        ext
        show σ (c : E) = (c : E)
        exact hσC _ c.2 }
  have hdiff : ∀ s, f s - g s ∈ IsLocalRing.maximalIdeal V := by
    intro s
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    have hs := hSV s.2
    obtain ⟨a, u, hu, hsau⟩ := (InvariantIdeals.mem_localizationAt_iff_div hP).1 hs
    have hu' : (u : E) ∉ Stages.idealSet P := fun h => hu (mem_idealSet_iff_exists_mem_ideal.1 h).2
    have hσu' : σ u ∉ Stages.idealSet P := fun h => hu' ((hσP _ u.2).1 h)
    have hσuR : σ u ∈ R := hσR _ u.2
    have hσaR : σ a ∈ R := hσR _ a.2
    obtain ⟨ca, hca⟩ := hres a a.2
    obtain ⟨cu, hcu⟩ := hres u u.2
    have hσa : σ a - algebraMap k E ca ∈ Stages.idealSet P := by
      rw [← algEquiv_apply_algebraMap_base σ ca, ← map_sub]; exact (hσP _ (R.sub_mem a.2 (R.algebraMap_mem ca))).2 hca
    have hσu : σ u - algebraMap k E cu ∈ Stages.idealSet P := by
      rw [← algEquiv_apply_algebraMap_base σ cu, ← map_sub]; exact (hσP _ (R.sub_mem u.2 (R.algebraMap_mem cu))).2 hcu
    have hn : (a : E) * σ u - σ a * u ∈ Stages.idealSet P := by
      have e : (a : E) * σ u - σ a * u = σ u * (a - algebraMap k E ca) + algebraMap k E ca * (σ u - algebraMap k E cu)
          - (u * (σ a - algebraMap k E ca) + algebraMap k E ca * (u - algebraMap k E cu)) := by ring
      rw [e]
      exact idealSet_sub_mem (idealSet_add_mem (mul_mem_idealSet_of_mem hσuR hca) (mul_mem_idealSet_of_mem (R.algebraMap_mem ca) hσu))
        (idealSet_add_mem (mul_mem_idealSet_of_mem u.2 hσa) (mul_mem_idealSet_of_mem (R.algebraMap_mem ca) hcu))
    have hnR : (a : E) * σ u - σ a * u ∈ R := coe_mem_of_mem_idealSet hn
    have hden : (u : E) * σ u ∉ Stages.idealSet P := mul_not_mem_idealSet_of_isPrime hP u.2 hσuR hu' hσu'
    have hdenR : (u : E) * σ u ∈ R := R.mul_mem u.2 hσuR
    have hN := div_mem_nonUnits_localizationAt' hP (a := ⟨_, hnR⟩) (b := ⟨_, hdenR⟩) (mem_idealSet_iff_exists_mem_ideal.1 hn).2
      (fun h => hden (mem_idealSet_iff_exists_mem_ideal.2 ⟨hdenR, h⟩))
    have hu0 : (u : E) ≠ 0 := ne_zero_of_not_mem_idealSet hu'
    have hσu0 : σ u ≠ 0 := ne_zero_of_not_mem_idealSet hσu'
    have hval : ((f s - g s : V) : E) = ((a : E) * σ u - σ a * u) / ((u : E) * σ u) := by
      show (s : E) - σ s = _
      rw [hsau, map_div₀, div_sub_div _ _ hu0 hσu0]; ring
    intro hU
    obtain ⟨h0, hi⟩ := (isUnit_subring_mk_iff_inv_mem (f s - g s).2).1 hU
    rw [hval] at h0 hi
    exact hN.2 ⟨hN.1, h0, hi⟩
  have hfg := algHom_eq_of_formallyUnramified_of_sub_mem f g (IsLocalRing.maximalIdeal V) (Ideal.IsMaximal.ne_top inferInstance) hdiff
  intro s hs
  have := congrArg (fun φ : S →ₐ[C] V => ((φ ⟨s, hs⟩ : V) : E)) hfg
  exact this.symm

end Foliation.AllRanks.Global.FieldCriterion
