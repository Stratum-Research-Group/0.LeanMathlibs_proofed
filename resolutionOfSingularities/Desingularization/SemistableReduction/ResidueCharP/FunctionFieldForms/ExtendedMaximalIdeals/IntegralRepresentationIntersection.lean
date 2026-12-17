import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.HasFormMonotone
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
universe u
namespace Desingularization.SemistableReduction.LevelIdeals

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]
variable (L : FunctionFieldForm g K)

def IsSubmoduleSet {R₀ F : Type u} [CommSemiring R₀] [Field F] [Algebra R₀ F] (S : Subalgebra R₀ F) (X' : Set F) : Prop :=
  (0 : F) ∈ X' ∧ (∀ i ∈ X', ∀ j ∈ X', i + j ∈ X') ∧ ∀ s ∈ S, ∀ i ∈ X', s * i ∈ X'

theorem IsSubmoduleSet.sum_mem {R₀ F : Type u} [CommSemiring R₀] [Field F] [Algebra R₀ F] {S : Subalgebra R₀ F} {X' : Set F} (h : IsSubmoduleSet S X')
    {N : ℕ} (f : Fin N → F) (hf : ∀ i, f i ∈ X') : ∑ i, f i ∈ X' :=
  Finset.sum_induction f (· ∈ X') (fun a b ha hb => h.2.1 a ha b hb) h.1 fun i _ => hf i

theorem FunctionFieldForm.hasIntegralRepresentation_mono {X' Y' : Set L.FormField} (hXY : X' ⊆ Y') {z : K} (h : L.HasIntegralRepresentation X' z) : L.HasIntegralRepresentation Y' z := by
  obtain ⟨n, c, t, h1, h2, rfl⟩ := h
  exact ⟨n, c, t, h1, fun i => hXY (h2 i), rfl⟩

theorem FunctionFieldForm.hasIntegralRepresentation_inter (hS : IntegersSplitOverLevelIntegers.{u}) (hL : LinearIndepOverFieldFormOfLevelField.{u}) (S : Subalgebra L.valuation.integer L.FormField) (hO : L.integerImage ⊆ S)
    {X' Y' : Set L.FormField} (hX : IsSubmoduleSet S X') (hY : IsSubmoduleSet S Y') {z : K} (h1 : L.HasIntegralRepresentation X' z) (h2 : L.HasIntegralRepresentation Y' z) :
    L.HasIntegralRepresentation (X' ∩ Y') z := by
  obtain ⟨n1, c1, s1, hc1, hs1, hz1⟩ := h1
  obtain ⟨n2, c2, s2, hc2, hs2, hz2⟩ := h2
  have hC : ∀ i, g.vE (Fin.append c1 c2 i) ≤ 1 := fun i => by
    induction i using Fin.addCases with
    | left i => simpa using hc1 i
    | right i => simpa using hc2 i
  obtain ⟨m, e, a', α, he0, hele, hind, ha, hα, hcd, hdec⟩ := L.exists_sum_eq_sum_linearIndepOverLevelField hS (Fin.append c1 c2) hC
  have hαS : ∀ i j, α i j ∈ S := fun i j => hO (L.mem_integerImage_of_inclusion_eq_algebraMap (ha i j) (hα i j))
  have hA : z = ∑ j, algebraMap g.Eb K (e j) * L.incl (∑ i, α i j * Fin.append s1 (fun _ => 0) i) := by
    rw [← hdec, Fin.sum_univ_add, hz1]; simp
  have hB : z = ∑ j, algebraMap g.Eb K (e j) * L.incl (∑ i, α i j * Fin.append (fun _ => 0) s2 i) := by
    rw [← hdec, Fin.sum_univ_add, hz2]; simp
  have hy0 := hL kk g K L (m + 1) e (fun j => (∑ i, α i j * Fin.append s1 (fun _ => 0) i) -
      ∑ i, α i j * Fin.append (fun _ => 0) s2 i) hind (by
    simp only [map_sub, mul_sub, Finset.sum_sub_distrib]
    rw [← hA, ← hB, sub_self])
  refine ⟨m + 1, e, fun j => ∑ i, α i j * Fin.append s1 (fun _ => 0) i, hele, fun j => ⟨?_, ?_⟩, hA⟩
  · refine hX.sum_mem _ fun i => hX.2.2 _ (hαS i j) _ ?_
    induction i using Fin.addCases with
    | left i => simpa using hs1 i
    | right i => simpa using hX.1
  · show (∑ i, α i j * Fin.append s1 (fun _ => 0) i) ∈ Y'
    rw [sub_eq_zero.1 (hy0 j)]
    refine hY.sum_mem _ fun i => hY.2.2 _ (hαS i j) _ ?_
    induction i using Fin.addCases with
    | left i => simpa using hY.1
    | right i => simpa using hs2 i

theorem FunctionFieldForm.mem_span_of_hasIntegralRepresentation (R : Subalgebra g.vE.integer K) {X' : Set L.FormField} {z : K} (h : L.HasIntegralRepresentation X' z) :
    z ∈ Submodule.span R (L.incl '' X') := by
  obtain ⟨n, c, t, h1, h2, rfl⟩ := h
  refine Submodule.sum_mem _ fun i _ => ?_
  have := Submodule.smul_mem (Submodule.span R (L.incl '' X')) (⟨algebraMap g.Eb K (c i),
    R.algebraMap_mem (⟨c i, h1 i⟩ : g.vE.integer)⟩ : R) (Submodule.subset_span ⟨t i, h2 i, rfl⟩)
  simpa [Subalgebra.smul_def] using this

theorem FunctionFieldForm.exists_mul_hasIntegralRepresentation_of_mem_span (R : Subalgebra g.vE.integer K) (hP : IsPointDefinedOverForm L R) {X' : Set L.FormField}
    (hX : IsSubmoduleSet (L.restrictSubalgebra R) X') {x : K} (hx : x ∈ Submodule.span R (L.incl '' X')) :
    ∃ b : K, b ∈ L.baseChangeSubalgebra (L.restrictSubalgebra R) ∧ b ≠ 0 ∧ b⁻¹ ∈ R ∧ L.HasIntegralRepresentation X' (x * b) := by
  have e : ∀ y, y ∈ L.baseChangePoint (L.restrictSubalgebra R) → y ∈ R := fun y hy => by rw [hP]; exact hy
  have hx' : x ∈ Submodule.span (L.baseChangePoint (L.restrictSubalgebra R)) (L.incl '' X') := by rw [← hP]; exact hx
  by_cases htop : L.extendedMaxIdeal (L.restrictSubalgebra R) = ⊤
  · rw [L.baseChangePoint_eq_of_extendedMaxIdeal_eq_top _ htop] at hx'
    refine ⟨1, (L.baseChangeSubalgebra _).one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem, ?_⟩
    rw [mul_one]; exact L.hasIntegralRepresentation_of_mem_span _ hX.2.2 hx'
  · have hmax := L.extendedMaxIdeal_isMaximal_of_one_notMem _ fun h1 => htop ((Ideal.eq_top_iff_one _).2 h1)
    obtain ⟨b, hb, h⟩ := L.exists_not_mem_extendedMaxIdeal_hasIntegralRepresentation_mul _ hX.2.2 hmax hx'
    have hb0 : (b : K) ≠ 0 := fun h0 => hb (by rw [show b = 0 from Subtype.ext h0]; exact Ideal.zero_mem _)
    exact ⟨b, b.2, hb0, e _ (inv_mem_localizationAt_rankOneBase (p := L.extendedMaxIdeal (L.restrictSubalgebra R)) hb), h⟩

theorem FunctionFieldForm.isSubmoduleSet_restrictSet (R : Subalgebra g.vE.integer K) {I : Set K} (hI : IsIdealDefinedOverForm L R I) : IsSubmoduleSet (L.restrictSubalgebra R) (L.restrictSet I) := by
  have hI' : ∀ z, z ∈ I ↔ z ∈ Submodule.span R (L.incl '' L.restrictSet I) := fun z => by
    constructor
    · intro hz; rw [hI] at hz; exact hz
    · intro hz; have : z ∈ L.extendIdeal R (L.restrictSet I) := hz; rw [← hI] at this; exact this
  refine ⟨?_, fun i hi j hj => ?_, fun s hs i hi => ?_⟩
  · show L.incl 0 ∈ I; rw [map_zero, hI']; exact Submodule.zero_mem _
  · show L.incl (i + j) ∈ I
    rw [map_add, hI']; exact Submodule.add_mem _ ((hI' _).1 hi) ((hI' _).1 hj)
  · show L.incl (s * i) ∈ I
    rw [map_mul, hI']
    have := Submodule.smul_mem _ (⟨L.incl s, hs⟩ : R) ((hI' _).1 hi)
    simpa [Subalgebra.smul_def] using this

theorem FunctionFieldForm.isIdealDefinedOverForm_inter (hS : IntegersSplitOverLevelIntegers.{u}) (hL : LinearIndepOverFieldFormOfLevelField.{u}) (R : Subalgebra g.vE.integer K) (hP : IsPointDefinedOverForm L R)
    {I J : Set K} (hI : IsIdealDefinedOverForm L R I) (hJ : IsIdealDefinedOverForm L R J) : IsIdealDefinedOverForm L R (I ∩ J) := by
  have hO : L.integerImage ⊆ L.restrictSubalgebra R := by
    rintro y ⟨x, _, hle, hy⟩
    show L.incl y ∈ R
    rw [hy]; exact R.algebraMap_mem (⟨x, hle⟩ : g.vE.integer)
  have hXI := L.isSubmoduleSet_restrictSet R hI
  have hXJ := L.isSubmoduleSet_restrictSet R hJ
  refine Set.Subset.antisymm (fun x ⟨hx1, hx2⟩ => ?_) (fun x hx => ⟨?_, ?_⟩)
  · rw [hI] at hx1
    rw [hJ] at hx2
    obtain ⟨b1, hb1, hb10, hb1i, h1⟩ := L.exists_mul_hasIntegralRepresentation_of_mem_span R hP hXI hx1
    obtain ⟨b2, hb2, hb20, hb2i, h2⟩ := L.exists_mul_hasIntegralRepresentation_of_mem_span R hP hXJ hx2
    have k1 : L.HasIntegralRepresentation (L.restrictSet I) (x * b1 * b2) := by rw [mul_comm]; exact L.hasIntegralRepresentation_mul _ hXI.2.2 h1 hb2
    have k2 : L.HasIntegralRepresentation (L.restrictSet J) (x * b1 * b2) := by
      rw [mul_assoc, mul_comm b1, ← mul_assoc, mul_comm]; exact L.hasIntegralRepresentation_mul _ hXJ.2.2 h2 hb1
    have k := L.mem_span_of_hasIntegralRepresentation R (L.hasIntegralRepresentation_inter hS hL _ hO hXI hXJ k1 k2)
    have : x = (b1⁻¹ * b2⁻¹) * (x * b1 * b2) := by field_simp
    show x ∈ (Submodule.span R (L.incl '' (L.restrictSet I ∩ L.restrictSet J)) : Set K)
    rw [this]
    have := Submodule.smul_mem _ (⟨b1⁻¹ * b2⁻¹, R.mul_mem hb1i hb2i⟩ : R) k
    simpa [Subalgebra.smul_def] using this
  · rw [hI]; exact Submodule.span_mono (Set.image_mono (by intro y hy; exact hy.1)) hx
  · rw [hJ]; exact Submodule.span_mono (Set.image_mono (by intro y hy; exact hy.2)) hx
end

end Desingularization.SemistableReduction.LevelIdeals
