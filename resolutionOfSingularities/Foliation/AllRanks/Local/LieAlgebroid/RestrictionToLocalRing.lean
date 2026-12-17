import Foliation.AllRanks.Local.LieAlgebroid.HomogeneousDerivationComponent

universe u

namespace Foliation.AllRanks.Local.LieAlgebroid

open IsLocalRing Statement.RationalCharts Slicing LieAlgebroid TerminalCase

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {D : UniformizationData k Ω E}

def restrictToLocalRing (D : UniformizationData k Ω E) (Y : Derivation k E E) (hY : ∀ z ∈ D.boundaryNormalization, Y z ∈ D.boundaryNormalization) :
    Derivation k D.boundaryNormalization D.boundaryNormalization :=
  Derivation.mk'
    { toFun := fun z => ⟨Y z, hY z z.2⟩
      map_add' := fun a b => Subtype.ext (by simp)
      map_smul' := fun c a => Subtype.ext (by simp) }
    (fun a b => Subtype.ext (by simp [Derivation.leibniz]))

theorem restrictToLocalRing_apply (Y : Derivation k E E) (hY : ∀ z ∈ D.boundaryNormalization, Y z ∈ D.boundaryNormalization) (z : D.boundaryNormalization) :
    ((restrictToLocalRing D Y hY z : D.boundaryNormalization) : E) = Y z := rfl

theorem restrictToLocalRing_smul (c : D.boundaryNormalization) (Y : Derivation k E E) (hY : ∀ z ∈ D.boundaryNormalization, Y z ∈ D.boundaryNormalization)
    (h' : ∀ z ∈ D.boundaryNormalization, ((c : E) • Y) z ∈ D.boundaryNormalization) : restrictToLocalRing D ((c : E) • Y) h' = c • restrictToLocalRing D Y hY := by
  ext z; simp [restrictToLocalRing_apply]

theorem restrictToLocalRing_sum {ι : Type*} [Fintype ι] (Y : ι → Derivation k E E) (h : ∀ i, ∀ z ∈ D.boundaryNormalization, Y i z ∈ D.boundaryNormalization)
    (h' : ∀ z ∈ D.boundaryNormalization, (∑ i, Y i) z ∈ D.boundaryNormalization) : restrictToLocalRing D (∑ i, Y i) h' = ∑ i, restrictToLocalRing D (Y i) (h i) := by
  ext z
  rw [restrictToLocalRing_apply, RuleLists.FrameDerivation.derivation_finsetSum_apply, RuleLists.FrameDerivation.derivation_finsetSum_apply]
  simp [restrictToLocalRing_apply]

section Frac

variable [CharZero k] {n ρ : ℕ} (hv : D.IsValidWithoutGoodOrDensity n ρ)
include hv

theorem boundaryCoord_mem_boundaryNormalization (i : Fin D.numBoundary) : D.n i ∈ D.boundaryNormalization := by
  have hm : 0 < D.rootOrder := hv.isWeakKummerData.1
  refine ⟨?_, ?_⟩
  · show IsIntegral D.localRing (D.n i)
    refine IsIntegral.of_pow hm ?_
    rw [hv.isWeakKummerData.2.2.1 i]
    exact isIntegral_algebraMap (x := (⟨D.G i, hv.isWeakKummerData.2.1 i⟩ : D.localRing))
  · show D.n i ∈ D.adjoinBoundary
    exact IntermediateField.subset_adjoin D.K _ ⟨i, rfl⟩

theorem exists_mul_mem_boundaryNormalization_of_mem_Kn {z : E} (hz : z ∈ D.adjoinBoundary) : ∃ d ∈ D.boundaryNormalization, d ≠ 0 ∧ d * z ∈ D.boundaryNormalization := by
  have hm : 0 < D.rootOrder := hv.isWeakKummerData.1
  have halg : ∀ x ∈ Set.range D.n, IsAlgebraic D.K x := by
    rintro _ ⟨i, rfl⟩
    exact (IsIntegral.of_pow hm (isIntegral_algebraMap (x := (⟨D.n i ^ D.rootOrder, n_pow_m_mem_K hv i⟩ : D.K)))).isAlgebraic
  have hz' : z ∈ (IntermediateField.adjoin D.K (Set.range D.n)).toSubalgebra := hz
  rw [IntermediateField.adjoin_toSubalgebra_of_isAlgebraic halg] at hz'
  refine Algebra.adjoin_induction (p := fun x _ => ∃ d ∈ D.boundaryNormalization, d ≠ 0 ∧ d * x ∈ D.boundaryNormalization) ?_ ?_ ?_ ?_ hz'
  · rintro _ ⟨i, rfl⟩
    refine ⟨1, D.boundaryNormalization.one_mem, one_ne_zero, ?_⟩
    rw [one_mul]; exact boundaryCoord_mem_boundaryNormalization hv i
  · intro r
    obtain ⟨a, ha, b, hb, hb0, hab⟩ := hv.K_eq_fractions r r.2
    refine ⟨b, coe_A_mem_boundaryNormalization hv ⟨b, hb⟩, hb0, ?_⟩
    rw [show (algebraMap D.K E r) = (r : E) from rfl, hab, mul_div_cancel₀ _ hb0]
    exact coe_A_mem_boundaryNormalization hv ⟨a, ha⟩
  · rintro x y - - ⟨d1, hd1, hd10, hx⟩ ⟨d2, hd2, hd20, hy⟩
    refine ⟨d1 * d2, D.boundaryNormalization.mul_mem hd1 hd2, mul_ne_zero hd10 hd20, ?_⟩
    have : d1 * d2 * (x + y) = d2 * (d1 * x) + d1 * (d2 * y) := by ring
    rw [this]
    exact D.boundaryNormalization.add_mem (D.boundaryNormalization.mul_mem hd2 hx) (D.boundaryNormalization.mul_mem hd1 hy)
  · rintro x y - - ⟨d1, hd1, hd10, hx⟩ ⟨d2, hd2, hd20, hy⟩
    refine ⟨d1 * d2, D.boundaryNormalization.mul_mem hd1 hd2, mul_ne_zero hd10 hd20, ?_⟩
    have : d1 * d2 * (x * y) = (d1 * x) * (d2 * y) := by ring
    rw [this]
    exact D.boundaryNormalization.mul_mem hx hy

end Frac

end Foliation.AllRanks.Local.LieAlgebroid
