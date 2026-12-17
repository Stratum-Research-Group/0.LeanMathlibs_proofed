import Desingularization.SemistableReduction.StrictSemistability.StrictlySemistableModels
import Desingularization.HironakaResolution.Schemes.IdealSheafData
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
universe u
namespace Desingularization.SemistableReduction.SemistableCharts.StrictSemistableLocus

theorem radical_iInf_eq_iInf_radical {X : Scheme.{u}} {m : ℕ} (q : Fin m → X.IdealSheafData) :
    (⨅ i, q i).radical = ⨅ i, (q i).radical := by
  rw [← Finset.inf_univ_eq_iInf, ← Finset.inf_univ_eq_iInf]
  exact Finset.apply_inf_eq_inf_comp _ (fun _ _ => Scheme.IdealSheafData.radical_inf)
    Scheme.IdealSheafData.radical_top

theorem exists_mem_support_of_iInf_eq_bot {X : Scheme.{u}} {m : ℕ} (q : Fin m → X.IdealSheafData)
    (h : (⨅ i, q i) = ⊥) (x : X) : ∃ i, x ∈ (q i).support := by
  let C : Closeds X :=
    ⟨⋃ i, ((q i).support : Set X), isClosed_iUnion_of_finite fun i => (q i).support.isClosed⟩
  have hle : Scheme.IdealSheafData.vanishingIdeal C ≤ (⊥ : X.IdealSheafData).radical := by
    rw [← h, radical_iInf_eq_iInf_radical]
    refine le_iInf fun i => ?_
    rw [← Scheme.IdealSheafData.vanishingIdeal_support]
    exact Scheme.IdealSheafData.vanishingIdeal_antimono
      (show ((q i).support : Set X) ⊆ C from fun z hz => Set.mem_iUnion.mpr ⟨i, hz⟩)
  have h2 : x ∈ (Scheme.IdealSheafData.vanishingIdeal C).support := by
    refine Scheme.IdealSheafData.support_antitone hle ?_
    rw [← Scheme.IdealSheafData.vanishingIdeal_support, ← SetLike.mem_coe,
      Scheme.IdealSheafData.coe_support_vanishingIdeal, Scheme.IdealSheafData.support_bot]
    trivial
  rw [← SetLike.mem_coe, Scheme.IdealSheafData.coe_support_vanishingIdeal] at h2
  simpa [C] using h2

def IsStrictSemistableAt {W S : Scheme.{u}} (g : W ⟶ S) (w : W) : Prop :=
  IsRegularLocalRing (W.presheaf.stalk w) ∧
    ∀ ϖ : S.presheaf.stalk (g w), Irreducible ϖ →
      ∃ (m : ℕ) (z : Fin m → W.presheaf.stalk w) (I : Finset (Fin m)) (e : (W.presheaf.stalk w)ˣ),
        I.Nonempty ∧ Ideal.span (Set.range z) = IsLocalRing.maximalIdeal (W.presheaf.stalk w) ∧
        ringKrullDim (W.presheaf.stalk w) = m ∧
        (g.stalkMap w).hom ϖ = (e : W.presheaf.stalk w) * ∏ i ∈ I, z i

theorem isStrictlySemistable_iff_forall_isStrictSemistableAt {W S : Scheme.{u}} (g : W ⟶ S) : Desingularization.SemistableReduction.KnudsenMumfordWaterman.IsStrictlySemistable g ↔ ∀ w, IsStrictSemistableAt g w :=
  Iff.rfl

theorem isStrictSemistableAt_of_isOpenImmersion_comp {W W' S : Scheme.{u}} (j : W' ⟶ W) [IsOpenImmersion j] (g : W ⟶ S) (w : W')
    (h : IsStrictSemistableAt (j ≫ g) w) : IsStrictSemistableAt g (j w) := by
  obtain ⟨hreg, hp⟩ := h
  let e : W.presheaf.stalk (j w) ≃+* W'.presheaf.stalk w :=
    (asIso (j.stalkMap w)).commRingCatIsoToRingEquiv
  refine ⟨IsRegularLocalRing.of_ringEquiv e.symm, fun ϖ hϖ => ?_⟩
  obtain ⟨m, z, I, u, hI, hspan, hdim, heq⟩ := hp ϖ hϖ
  refine ⟨m, fun i => e.symm (z i), I, Units.map e.symm.toMonoidHom u, hI, ?_, ?_, ?_⟩
  · have h1 : Ideal.map e.symm (Ideal.span (Set.range z)) =
        Ideal.span (Set.range fun i => e.symm (z i)) := by
      rw [Ideal.map_span, ← Set.range_comp]; rfl
    rw [← h1, hspan]
    ext a
    rw [Ideal.map_symm, Ideal.mem_comap, IsLocalRing.mem_maximalIdeal,
      IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, mem_nonunits_iff, isUnit_map_iff]
  · rw [ringKrullDim_eq_of_ringEquiv e, hdim]
  · have h1 : e ((g.stalkMap (j w)).hom ϖ) = ((j ≫ g).stalkMap w).hom ϖ := by
      rw [Scheme.Hom.stalkMap_comp]; rfl
    apply e.injective
    rw [h1, heq, map_mul, map_prod]
    simp [Units.coe_map, e]

end Desingularization.SemistableReduction.SemistableCharts.StrictSemistableLocus
