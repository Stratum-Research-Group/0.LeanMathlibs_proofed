import Foliation.CodimOne.CurvesInputs.StandardRingHypotheses

universe u

namespace Foliation.Statement

open Curves.LocalToGlobal StrictHenselianSetting

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E] {S : StrictHenselianSetting k Ω E}

theorem IsStandardLocalSetting.O_subset_K (h : IsStandardLocalSetting S) : (S.localRing : Set E) ⊆ S.functionField := by
  intro z hz
  have : z ∈ (S.localRing : Set E) := hz
  rw [h.localRing_eq] at this
  obtain ⟨a, b, -, rfl⟩ := this
  exact S.functionField.div_mem (h.affineRing_le a.2) (h.affineRing_le b.2)

theorem IsStandardLocalSetting.A_le_O (h : IsStandardLocalSetting S) : S.affineRing ≤ S.localRing := by
  intro a ha
  have : a ∈ (S.localRing : Set E) := by
    rw [h.localRing_eq]
    refine ⟨⟨a, ha⟩, 1, fun h1 => h.centrePrime_isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1), ?_⟩
    simp
  exact this

theorem IsStandardLocalSetting.n_mem_O (h : IsStandardLocalSetting S) (i : Fin S.dim) : S.regularParams i ∈ S.localRing := by
  have := h.regularParams_mem i
  rw [h.kummerNormalization_eq_localRing] at this
  exact this

theorem IsStandardLocalSetting.mem_O_of_mem_K_of_isIntegral (h : IsStandardLocalSetting S) {z : E} (hzK : z ∈ S.functionField) (hz : IsIntegral S.localRing z) : z ∈ S.localRing := by
  haveI : IsIntegrallyClosed S.localRing := h.localRing_normal
  have hOK : S.localRing ≤ S.functionField.toSubalgebra := fun x hx => h.O_subset_K hx
  let K := S.functionField
  letI algOK : Algebra S.localRing K := (Subalgebra.inclusion hOK).toRingHom.toAlgebra
  haveI : FaithfulSMul S.localRing K :=
    (faithfulSMul_iff_algebraMap_injective S.localRing K).2 (Subalgebra.inclusion_injective hOK)
  haveI : IsFractionRing S.localRing K := by
    refine IsFractionRing.of_field S.localRing K fun w => ?_
    obtain ⟨a, ha, b, hb, _, he⟩ := h.affineRing_fraction w w.2
    refine ⟨⟨a, h.A_le_O ha⟩, ⟨b, h.A_le_O hb⟩, Subtype.ext ?_⟩
    rw [he, IntermediateField.coe_div]; rfl
  let jK : K →ₐ[S.localRing] E := { (IntermediateField.val K).toRingHom with commutes' := fun _ => rfl }
  have hzK' : IsIntegral S.localRing (⟨z, hzK⟩ : K) :=
    (isIntegral_algHom_iff jK (fun a b hab => Subtype.ext hab)).1 (by exact hz)
  obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := S.localRing) (K := K)).1 hzK'
  have hyz : (y : E) = z := congrArg (fun w : K => (w : E)) hy
  exact hyz ▸ y.2

theorem IsStandardLocalSetting.coe_Osharp_eq_integral_adjoin_n (h : IsStandardLocalSetting S) : (S.kummerNormalization : Set E) =
    {x | x ∈ IntermediateField.adjoin S.functionField {v | ∃ i : Fin S.dim, (i : ℕ) < S.numRoots ∧ v = S.regularParams i} ∧
      IsIntegral S.localRing x} := by
  have hbot : IntermediateField.adjoin S.functionField {v | ∃ i : Fin S.dim, (i : ℕ) < S.numRoots ∧ v = S.regularParams i} = ⊥ := by
    rw [IntermediateField.adjoin_eq_bot_iff]
    rintro _ ⟨i, -, rfl⟩
    rw [SetLike.mem_coe, IntermediateField.mem_bot]
    exact ⟨⟨S.regularParams i, h.O_subset_K (h.n_mem_O i)⟩, rfl⟩
  rw [hbot, h.kummerNormalization_eq_localRing]
  ext x
  simp only [Set.mem_setOf_eq, SetLike.mem_coe, IntermediateField.mem_bot]
  constructor
  · intro hx
    exact ⟨⟨⟨x, h.O_subset_K hx⟩, rfl⟩, by exact isIntegral_algebraMap (R := S.localRing) (x := (⟨x, hx⟩ : S.localRing))⟩
  · rintro ⟨⟨y, rfl⟩, hi⟩
    exact h.mem_O_of_mem_K_of_isIntegral y.2 hi

theorem IsStandardLocalSetting.isStdRg (h : IsStandardLocalSetting S) : S.IsStandardRings where
  charZero := h.charZero
  frame_standard := h.frame_standard
  extendedTower_spec := h.extendedTower_spec
  isAlgClosed := h.isAlgClosed
  isAlgebraic := h.isAlgebraic
  functionField_fg := h.functionField_fg
  affineRing_le := h.affineRing_le
  affineRing_fg := h.affineRing_fg
  affineRing_fraction := h.affineRing_fraction
  centrePrime_isPrime := h.centrePrime_isPrime
  localRing_eq := h.localRing_eq
  localRing_normal := h.localRing_normal
  localRing_dim := h.localRing_dim
  residueMap_mem := h.residueMap_mem
  residueMap_surj := h.residueMap_surj
  residueMap_add := h.residueMap_add
  residueMap_mul := h.residueMap_mul
  residueMap_algebraMap := h.residueMap_algebraMap
  residueMap_eq_zero_iff := h.residueMap_eq_zero_iff
  numRoots_le := h.numRoots_le
  rootDegree_pos := by rw [h.rootDegree_eq_one]; exact Nat.one_pos
  regularParams_pow_mem := fun i _ => by rw [h.rootDegree_eq_one, pow_one]; exact h.n_mem_O i
  kummerNormalization_eq := h.coe_Osharp_eq_integral_adjoin_n
  regularParams_mem := h.regularParams_mem
  kummerNormalization_regular := h.kummerNormalization_regular
  residueEval_mem_residueField := h.residueEval_mem_residueField
  kummerNormalization_le := h.kummerNormalization_le
  strictHenselization_henselian := h.strictHenselization_henselian
  strictHenselization_indEtale := h.strictHenselization_indEtale
  residueEval_add := h.residueEval_add
  residueEval_mul := h.residueEval_mul
  residueEval_algebraMap := h.residueEval_algebraMap
  residueEval_mem := h.residueEval_mem
  residueEval_surj := h.residueEval_surj
  residueEval_eq_residueMap := h.residueEval_eq_residueMap
  residueCoordLift_fraction := h.residueCoordLift_fraction
  residueMap_residueCoordLift := h.residueMap_residueCoordLift
  residueValuation_nonneg_of_mem_affineRing := h.residueValuation_nonneg_of_mem_affineRing

end Foliation.Statement
