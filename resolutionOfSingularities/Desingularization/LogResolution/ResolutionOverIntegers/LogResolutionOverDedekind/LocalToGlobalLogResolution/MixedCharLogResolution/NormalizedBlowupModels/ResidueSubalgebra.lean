import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupModels.IntegralClosedSubscheme
open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties.ClosureModel

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization

section
variable {k K KH : Type u} [CommRing k] [Field K] [Algebra k K] [Field KH] [Algebra k KH]
variable {O : Subalgebra k K} (ρ : O →ₐ[k] KH)

theorem mem_residueSubalgebra {R : Subalgebra k K} {t : KH} : t ∈ residueSubalgebra O ρ R ↔ ∃ a : O, (a : K) ∈ R ∧ ρ a = t := by
  unfold residueSubalgebra
  rw [Subalgebra.mem_map]
  exact Iff.rfl

theorem residueSubalgebra_mono {R R' : Subalgebra k K} (h : R ≤ R') : residueSubalgebra O ρ R ≤ residueSubalgebra O ρ R' := by
  intro t ht
  obtain ⟨a, ha, rfl⟩ := (mem_residueSubalgebra ρ).1 ht
  exact (mem_residueSubalgebra ρ).2 ⟨a, h ha, rfl⟩

theorem ne_zero_and_map_inv (a : O) (h0 : (a : K) ≠ 0) (hi : (a : K)⁻¹ ∈ O) : ρ a ≠ 0 ∧ ρ ⟨(a : K)⁻¹, hi⟩ = (ρ a)⁻¹ := by
  have hab : a * ⟨(a : K)⁻¹, hi⟩ = 1 := Subtype.ext (mul_inv_cancel₀ h0)
  have hm : ρ a * ρ ⟨(a : K)⁻¹, hi⟩ = 1 := by rw [← map_mul, hab, map_one]
  exact ⟨left_ne_zero_of_mul_eq_one hm, eq_inv_of_mul_eq_one_right hm⟩

theorem isUnitIn_residueSubalgebra {R : Subalgebra k K} (hRO : R ≤ O) (a : O) (ha : IsUnitIn R (a : K)) : IsUnitIn (residueSubalgebra O ρ R) (ρ a) := by
  obtain ⟨h1, h2, h3⟩ := ha
  obtain ⟨hne, hinv⟩ := ne_zero_and_map_inv ρ a h2 (hRO h3)
  exact ⟨(mem_residueSubalgebra ρ).2 ⟨a, h1, rfl⟩, hne, (mem_residueSubalgebra ρ).2 ⟨_, h3, hinv⟩⟩

theorem residueSubalgebra_mem_spec {A R : Subalgebra k K} (hR : R ∈ spec A) (hRO : R ≤ O) : residueSubalgebra O ρ R ∈ spec (residueSubalgebra O ρ A) := by
  obtain ⟨hl, hAR, hloc⟩ := NormalizedBlowupHypotheses.LocalSubalgebra.mem_spec_iff.1 hR
  refine NormalizedBlowupHypotheses.LocalSubalgebra.mem_spec_iff.2 ⟨?_, residueSubalgebra_mono ρ hAR, ?_⟩
  · intro t ht
    obtain ⟨a, ha, rfl⟩ := (mem_residueSubalgebra ρ).1 ht
    rcases hl _ ha with h | h
    · exact Or.inl (isUnitIn_residueSubalgebra ρ hRO a h)
    · right
      have := isUnitIn_residueSubalgebra ρ hRO (1 - a) h
      rwa [map_sub, map_one] at this
  · intro t ht
    obtain ⟨a, ha, rfl⟩ := (mem_residueSubalgebra ρ).1 ht
    obtain ⟨c, hc, b, hb, hbU, e⟩ := hloc _ ha
    let c' : O := ⟨c, hRO (hAR hc)⟩
    let b' : O := ⟨b, hRO (hAR hb)⟩
    have hU := isUnitIn_residueSubalgebra ρ hRO b' hbU
    refine ⟨ρ c', (mem_residueSubalgebra ρ).2 ⟨c', hc, rfl⟩, ρ b', (mem_residueSubalgebra ρ).2 ⟨b', hb, rfl⟩, hU, ?_⟩
    rw [eq_div_iff hU.2.1, ← map_mul]
    congr 1
    apply Subtype.ext
    show (a : K) * b = c
    rw [e, div_mul_cancel₀ _ hbU.2.1]

def preimageSubalgebra (T : Subalgebra k KH) : Subalgebra k K := (T.comap ρ).map O.val

theorem mem_preimageSubalgebra {T : Subalgebra k KH} {z : K} : z ∈ preimageSubalgebra ρ T ↔ ∃ a : O, ρ a ∈ T ∧ (a : K) = z := by
  unfold preimageSubalgebra
  rw [Subalgebra.mem_map]
  exact Iff.rfl

theorem preimageSubalgebra_le (T : Subalgebra k KH) : preimageSubalgebra ρ T ≤ O := by
  intro z hz
  obtain ⟨a, -, rfl⟩ := (mem_preimageSubalgebra ρ).1 hz
  exact a.2

variable {ρ}

theorem isUnitIn_preimageSubalgebra (hρ : IsResidueMap O ρ) {T : Subalgebra k KH} (a : O) (h : IsUnitIn T (ρ a)) : IsUnitIn (preimageSubalgebra ρ T) (a : K) := by
  have hU : IsUnitIn O (a : K) := by
    by_contra hn
    exact h.2.1 ((hρ.2 a).2 hn)
  obtain ⟨-, hinv⟩ := ne_zero_and_map_inv ρ a hU.2.1 hU.2.2
  exact ⟨(mem_preimageSubalgebra ρ).2 ⟨a, h.1, rfl⟩, hU.2.1, (mem_preimageSubalgebra ρ).2 ⟨⟨_, hU.2.2⟩, hinv ▸ h.2.2, rfl⟩⟩

theorem isLocalSubalgebra_preimageSubalgebra (hρ : IsResidueMap O ρ) {T : Subalgebra k KH} (hT : IsLocalSubalgebra T) : IsLocalSubalgebra (preimageSubalgebra ρ T) := by
  intro z hz
  obtain ⟨a, ha, rfl⟩ := (mem_preimageSubalgebra ρ).1 hz
  rcases hT _ ha with h | h
  · exact Or.inl (isUnitIn_preimageSubalgebra hρ a h)
  · right
    have h' : IsUnitIn T (ρ (1 - a)) := by rwa [map_sub, map_one]
    exact isUnitIn_preimageSubalgebra hρ (1 - a) h'

theorem exists_mem_spec_residueSubalgebra_eq (hρ : IsResidueMap O ρ) {A : Subalgebra k K} (hAO : A ≤ O) {T : Subalgebra k KH}
    (hT : T ∈ spec (residueSubalgebra O ρ A)) : ∃ R ∈ spec A, R ≤ O ∧ residueSubalgebra O ρ R = T := by
  obtain ⟨hl, hAT, hloc⟩ := NormalizedBlowupHypotheses.LocalSubalgebra.mem_spec_iff.1 hT
  have hAp : A ≤ preimageSubalgebra ρ T := fun a ha => (mem_preimageSubalgebra ρ).2 ⟨⟨a, hAO ha⟩, hAT ((mem_residueSubalgebra ρ).2 ⟨_, ha, rfl⟩), rfl⟩
  obtain ⟨R, ⟨hRA, hRd⟩, -⟩ := NormalizedBlowupHypotheses.LocalSubalgebra.existsUnique_mem_spec_dominates (isLocalSubalgebra_preimageSubalgebra hρ hl) hAp
  have hRO : R ≤ O := hRd.1.trans (preimageSubalgebra_le ρ T)
  refine ⟨R, hRA, hRO, le_antisymm ?_ ?_⟩
  · intro t ht
    obtain ⟨a, ha, rfl⟩ := (mem_residueSubalgebra ρ).1 ht
    obtain ⟨a', ha', e⟩ := (mem_preimageSubalgebra ρ).1 (hRd.1 ha)
    rwa [Subtype.ext e] at ha'
  · intro t ht
    obtain ⟨c, hc, b, hb, hbU, rfl⟩ := hloc _ ht
    obtain ⟨c', hc', rfl⟩ := (mem_residueSubalgebra ρ).1 hc
    obtain ⟨b', hb', rfl⟩ := (mem_residueSubalgebra ρ).1 hb
    have hAR : A ≤ R := NormalizedBlowupHypotheses.LocalSubalgebra.le_of_mem_spec hRA
    have hbR : IsUnitIn R (b' : K) := by
      by_contra hn
      exact (hRd.2 ⟨hAR hb', hn⟩).2 (isUnitIn_preimageSubalgebra hρ b' hbU)
    obtain ⟨-, hinv⟩ := ne_zero_and_map_inv ρ b' hbR.2.1 (hRO hbR.2.2)
    refine (mem_residueSubalgebra ρ).2 ⟨c' * ⟨_, hRO hbR.2.2⟩, R.mul_mem (hAR hc') hbR.2.2, ?_⟩
    rw [map_mul, hinv, div_eq_mul_inv]

end

section
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.AffineCharts
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : FunctionFieldModel S k K)

theorem stalkToField_stalkSpecializes {x z : S} (h : x ⤳ z) (a : S.presheaf.stalk z) :
    stalkToField M x ((S.presheaf.stalkSpecializes h).hom a) = stalkToField M z a := by
  simp only [stalkToField, RingHom.comp_apply, stalkToFunctionField]
  rw [← ConcreteCategory.comp_apply, TopCat.Presheaf.stalkSpecializes_comp]

theorem point_le_of_specializes {x z : S} (h : x ⤳ z) : M.point z ≤ M.point x := by
  intro w hw
  obtain ⟨a, rfl⟩ := (FunctionFieldModels.PullbackIdeal.mem_point_iff M).1 hw
  exact (FunctionFieldModels.PullbackIdeal.mem_point_iff M).2 ⟨_, stalkToField_stalkSpecializes M h a⟩

theorem specializes_of_point_le {x z : S} (h : M.point z ≤ M.point x) : x ⤳ z := by
  rw [specializes_iff_forall_open]
  intro V hV hz
  obtain ⟨U, hU, hzU, hUV⟩ := AlgebraicGeometry.exists_isAffineOpen_mem_and_subset (U := ⟨V, hV⟩) (x := z) hz
  apply hUV
  have hle : FunctionFieldModels.AffineSectionSubalgebra.sectionImageSubalgebra M U (FunctionFieldModels.AffineSectionSubalgebra.genericPoint_mem_of_mem hzU) ≤ M.point x := (FunctionFieldModels.AffineSectionSubalgebra.sectionImageSubalgebra_le_point M U z hzU).trans h
  have hloc : IsLocalSubalgebra (M.point x) := NormalizedBlowupHypotheses.LocalSubalgebra.isLocalSubalgebra_iff_isLocalRing.2 (LocalPoints.instIsLocalRingPoint M x)
  obtain ⟨R, ⟨hRA, hRd⟩, -⟩ := NormalizedBlowupHypotheses.LocalSubalgebra.existsUnique_mem_spec_dominates hloc hle
  obtain ⟨x', hx', rfl⟩ := FunctionFieldModels.AffineSectionSubalgebra.exists_mem_eq_point_of_mem_spec M hU _ R hRA
  obtain rfl := FunctionFieldModels.PullbackIdeal.eq_of_dominates_point_of_mem_spec M (M.point x) x' x (pointIsLocal k K S M x) hRd (LocalPoints.dominates_refl _)
  exact hx'

theorem map_stalkIdeal_le_of_specializes (I : S.IdealSheafData) {x z : S} (h : x ⤳ z) :
    Ideal.map (S.presheaf.stalkSpecializes h).hom (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.stalkIdeal I z) ≤ Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.stalkIdeal I x := by
  unfold Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.stalkIdeal
  rw [Ideal.map_iSup]
  refine iSup_le fun U => ?_
  rw [Ideal.map_iSup]
  refine iSup_le fun hz => ?_
  rw [Ideal.map_map, ← CommRingCat.hom_comp, TopCat.Presheaf.germ_stalkSpecializes]
  exact le_iSup₂_of_le U (h.mem_open U.1.isOpen hz) le_rfl

theorem idealOfSheaf_point_subset_of_specializes (I : S.IdealSheafData) {x z : S} (h : x ⤳ z) : M.idealOfSheaf I (M.point z) ⊆ M.idealOfSheaf I (M.point x) := by
  rw [FunctionFieldModels.PullbackIdeal.idealOfSheaf_point, FunctionFieldModels.PullbackIdeal.idealOfSheaf_point]
  rintro _ ⟨a, ha, rfl⟩
  exact ⟨_, map_stalkIdeal_le_of_specializes I h (Ideal.mem_map_of_mem _ ha), stalkToField_stalkSpecializes M h a⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties.ClosureModel
