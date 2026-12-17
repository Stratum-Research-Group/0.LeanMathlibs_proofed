import Foliation.AllRanks.Local.LieAlgebroid.ResidueAlgebroidStatements
import Foliation.AllRanks.Local.LieAlgebroid.LieAlgebroidFrame
import Foliation.AllRanks.Local.LieAlgebroid.NonzeroDegreeInMaximalIdeal
import Foliation.AllRanks.Local.TerminalCase.HomogeneousDecompositionOfNormalisation
import Foliation.AllRanks.Local.TerminalCase.NewBoundaryCompletion

universe u

namespace Foliation.AllRanks.Local.LieAlgebroid

open IsLocalRing Curves.Local.Derivations Statement.RationalCharts Slicing LieAlgebroid Foliation.AllRanks.Local.LieAlgebroid

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {D : UniformizationData k Ω E}

theorem isHomogElem_zero (β : Fin D.numBoundary → ℤ) : IsHomogeneousOfDegree D β 0 := ⟨0, D.K.zero_mem, by simp⟩

theorem isHomogElem_add {β : Fin D.numBoundary → ℤ} {z w : E} (hz : IsHomogeneousOfDegree D β z) (hw : IsHomogeneousOfDegree D β w) : IsHomogeneousOfDegree D β (z + w) := by
  obtain ⟨a, ha, rfl⟩ := hz
  obtain ⟨b, hb, rfl⟩ := hw
  exact ⟨a + b, D.K.add_mem ha hb, by ring⟩

theorem isHomogElem_mul_of_mem_K {β : Fin D.numBoundary → ℤ} {c z : E} (hc : c ∈ D.K) (hz : IsHomogeneousOfDegree D β z) : IsHomogeneousOfDegree D β (c * z) := by
  obtain ⟨a, ha, rfl⟩ := hz
  exact ⟨c * a, D.K.mul_mem hc ha, by ring⟩

theorem isHomogElem_sum {β : Fin D.numBoundary → ℤ} {ι : Type*} (s : Finset ι) (f : ι → E) (h : ∀ j ∈ s, IsHomogeneousOfDegree D β (f j)) :
    IsHomogeneousOfDegree D β (∑ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isHomogElem_zero β
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isHomogElem_add (h a (Finset.mem_insert_self a s)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem isHomogElem_of_gradingDegree_eq {n ρ : ℕ} (hv : D.IsValidWithoutGoodOrDensity n ρ) {a b : Fin D.numBoundary → ℤ} (hab : gradingDegree D a = gradingDegree D b)
    {z : E} (hz : IsHomogeneousOfDegree D a z) : IsHomogeneousOfDegree D b z := by
  have hn0 : ∀ i, D.n i ≠ 0 := TerminalCase.n_ne_zero_of_isValidWithoutGoodOrDensity hv
  obtain ⟨c, hc, rfl⟩ := hz
  have hK := TerminalCase.laurentMonomial_sub_mem_K_of_gradingDegree_eq hn0 hab
  refine ⟨c * laurentMonomial D.n (a - b), D.K.mul_mem hc hK, ?_⟩
  have : laurentMonomial D.n a = laurentMonomial D.n (a - b) * laurentMonomial D.n b := by
    rw [← TerminalCase.laurentMonomial_add_eq_mul hn0]; congr 1; abel
  rw [this]; ring

theorem gradingDegree_add_exponents (a b : Fin D.numBoundary → ℤ) : gradingDegree D (a + b) = gradingDegree D a + gradingDegree D b := rfl

open Classical in

theorem gradedPart_sum_mem_maxIdeal [CharZero k] {n ρ : ℕ} (hv : D.IsValidWithoutGoodOrDensity n ρ) {N : ℕ} (al : Fin N → Fin D.numBoundary → ℤ)
    (c c0 w : Fin N → E) (hc : ∀ j, c j ∈ D.boundaryNormalization) (hc0 : ∀ j, c0 j ∈ D.localRing)
    (hdiff : ∀ j, IsInMaximalIdeal D.boundaryNormalization (c j - c0 j)) (hw : ∀ j, w j ∈ D.boundaryNormalization) (β : Fin D.numBoundary → ℤ)
    (hwh : ∀ j, IsHomogeneousOfDegree D (β + al j) (w j)) (hsum : IsInMaximalIdeal D.boundaryNormalization (∑ j, c j * w j)) (χ : KummerGradingGroup D) :
    IsInMaximalIdeal D.boundaryNormalization (∑ j ∈ Finset.univ.filter (fun j => gradingDegree D (al j) = χ), c0 j * w j) := by
  have := isLocalRing_boundaryNormalization hv
  set T : KummerGradingGroup D → E := fun ψ => ∑ j ∈ Finset.univ.filter (fun j => gradingDegree D (al j) = ψ), c0 j * w j with hT

  have hTmem : ∀ ψ, T ψ ∈ D.boundaryNormalization := fun ψ =>
    Subalgebra.sum_mem _ fun j _ => D.boundaryNormalization.mul_mem (mem_boundaryNormalization_of_mem_O hv (hc0 j)) (hw j)

  have hThom : ∀ ψ, ∀ b : Fin D.numBoundary → ℤ, gradingDegree D b = gradingDegree D β + ψ → IsHomogeneousOfDegree D b (T ψ) := by
    intro ψ b hb
    refine isHomogElem_sum _ _ fun j hj => ?_
    have hj' : gradingDegree D (al j) = ψ := (Finset.mem_filter.1 hj).2
    refine isHomogElem_mul_of_mem_K (mem_K_of_mem_O hv (hc0 j)) (isHomogElem_of_gradingDegree_eq hv ?_ (hwh j))
    rw [gradingDegree_add_exponents, hj', hb]

  have hTnz : ∀ ψ, gradingDegree D β + ψ ≠ 0 → IsInMaximalIdeal D.boundaryNormalization (T ψ) := by
    intro ψ hψ
    obtain ⟨b, hb⟩ := QuotientAddGroup.mk_surjective (gradingDegree D β + ψ)
    exact isInMaximalIdeal_of_isHomogeneousOfDegree_gradingDegree_ne_zero hv (hTmem ψ) (hThom ψ b hb) (by rw [gradingDegree, hb]; exact hψ)

  have hsum0 : IsInMaximalIdeal D.boundaryNormalization (∑ j, c0 j * w j) := by
    have he : ∑ j, c0 j * w j = ∑ j, c j * w j - ∑ j, (c j - c0 j) * w j := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [he]
    exact isInMaximalIdeal_sub hsum (isInMaximalIdeal_sum _ _ fun j _ => isInMaximalIdeal_mul_right (hw j) (hdiff j))

  set S : Finset (KummerGradingGroup D) := Finset.univ.image (fun j => gradingDegree D (al j)) with hS
  have hfib : ∑ j, c0 j * w j = ∑ ψ ∈ S, T ψ := by
    rw [hT]
    exact (Finset.sum_fiberwise_of_maps_to (fun j _ => Finset.mem_image_of_mem _ (Finset.mem_univ j)) _).symm
  by_cases hχ : gradingDegree D β + χ = 0
  · by_cases hχS : χ ∈ S
    · have hsplit : T χ = ∑ ψ ∈ S, T ψ - ∑ ψ ∈ S.erase χ, T ψ := by
        rw [← Finset.add_sum_erase S T hχS]; ring
      show IsInMaximalIdeal D.boundaryNormalization (T χ)
      rw [hsplit, ← hfib]
      refine isInMaximalIdeal_sub hsum0 (isInMaximalIdeal_sum _ _ fun ψ hψ => hTnz ψ ?_)
      intro h0
      apply (Finset.mem_erase.1 hψ).1
      have : gradingDegree D β + ψ = gradingDegree D β + χ := by rw [h0, hχ]
      exact add_left_cancel this
    · have : T χ = 0 := by
        rw [hT]
        refine Finset.sum_eq_zero fun j hj => absurd ?_ hχS
        rw [← (Finset.mem_filter.1 hj).2]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
      show IsInMaximalIdeal D.boundaryNormalization (T χ)
      rw [this]; exact isInMaximalIdeal_zero _
  · exact hTnz χ hχ

theorem isHomogElem_logDerivative_boundary {n ρ : ℕ} (hv : D.IsValidWithoutGoodOrDensity n ρ) {al : Fin D.numBoundary → ℤ} {X : Derivation k E E}
    (hX : IsHomogeneousDerivation D al X) (i : Fin D.numBoundary) : IsHomogeneousOfDegree D (0 + al) (X (D.n i) / D.n i) := by
  have hn : D.n i ≠ 0 := TerminalCase.n_ne_zero_of_isValidWithoutGoodOrDensity hv i
  have h1 : IsHomogeneousOfDegree D (Pi.single i 1) (D.n i) := ⟨1, D.K.one_mem, by rw [laurentMonomial_single, one_mul]⟩
  obtain ⟨c, hc, he⟩ := hX _ _ h1
  refine ⟨c, hc, ?_⟩
  rw [he, laurentMonomial_single_add hn, zero_add]
  field_simp

open Classical in

theorem exists_gradedPart_isInIsotropyIdeal [CharZero k] {n ρ : ℕ} (hv : D.IsValidWithoutGoodOrDensity n ρ) {N : ℕ} (X : Fin N → Derivation k E E)
    (al : Fin N → Fin D.numBoundary → ℤ) (hB : IsHomogeneousBasis D X al) (Y : Derivation k E E) (g : Fin N → Ω)
    (hY : HasResidueCoordinates D X Y g) (hI : IsInIsotropyIdeal D Y) (χ : KummerGradingGroup D) :
    ∃ Y' : Derivation k E E, HasResidueCoordinates D X Y' (fun j => if gradingDegree D (al j) = χ then g j else 0) ∧ IsInIsotropyIdeal D Y' := by
  have := isLocalRing_boundaryNormalization hv
  obtain ⟨c, hcO, hYe, hres⟩ := hY
  choose a b hb hmax hg using hres
  set c0 : Fin N → E := fun j => (a j : E) / (b j : E) with hc0
  have hc0O : ∀ j, c0 j ∈ D.localRing := fun j => fraction_mem_O (hb j)
  set d : Fin N → E := fun j => if gradingDegree D (al j) = χ then c0 j else 0 with hd
  have hdmem : ∀ j, d j ∈ D.boundaryNormalization := by
    intro j; simp only [hd]; split_ifs
    · exact mem_boundaryNormalization_of_mem_O hv (hc0O j)
    · exact D.boundaryNormalization.zero_mem
  have happ : ∀ z, (∑ j, d j • X j) z =
      ∑ j ∈ Finset.univ.filter (fun j => gradingDegree D (al j) = χ), c0 j * X j z := by
    intro z
    rw [Foliation.AllRanks.Local.LieAlgebroid.finset_sum_smul_derivation_apply, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hd]; split_ifs <;> simp
  refine ⟨∑ j, d j • X j, ⟨d, hdmem, rfl, fun j => ?_⟩, Foliation.AllRanks.Local.LieAlgebroid.isFoliationLogDerivation_sum _ _ fun j _ => Foliation.AllRanks.Local.LieAlgebroid.isFoliationLogDerivation_smul (hdmem j) (hB.inTTxi j),
    fun z hz => ?_, fun i => ?_⟩
  · simp only [hd]
    split_ifs
    · rw [hg j]; exact TerminalCase.isResidue_frac hv (a j) (b j) (hb j)
    · exact isResidue_zero hv
  · obtain ⟨s, f, hf, rfl⟩ := TerminalCase.exists_homogeneous_decomposition_boundaryNormalization hv z hz
    rw [map_sum]
    refine isInMaximalIdeal_sum _ _ fun β hβ => ?_
    rw [happ]
    refine gradedPart_sum_mem_maxIdeal hv al c c0 (fun j => X j (f β)) hcO hc0O hmax
      (fun j => (hB.inTTxi j).2.1 _ (hf β hβ).1) β (fun j => hB.isHomogeneous j β _ (hf β hβ).2) ?_ χ
    have h := hI.2.1 (f β) (hf β hβ).1
    rw [hYe, Foliation.AllRanks.Local.LieAlgebroid.finset_sum_smul_derivation_apply] at h
    exact h
  · have hq : (∑ j, d j • X j) (D.n i) / D.n i =
        ∑ j ∈ Finset.univ.filter (fun j => gradingDegree D (al j) = χ), c0 j * (X j (D.n i) / D.n i) := by
      rw [happ, Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hq]
    refine gradedPart_sum_mem_maxIdeal hv al c c0 (fun j => X j (D.n i) / D.n i) hcO hc0O hmax
      (fun j => Foliation.AllRanks.Local.LieAlgebroid.apply_boundary_div_mem_boundaryNormalization (hB.inTTxi j) i) 0 (fun j => isHomogElem_logDerivative_boundary hv (hB.isHomogeneous j) i) ?_ χ
    have h := hI.2.2 i
    rw [hYe, Foliation.AllRanks.Local.LieAlgebroid.finset_sum_smul_derivation_apply, Finset.sum_div] at h
    have he : ∑ j, c j * X j (D.n i) / D.n i = ∑ j, c j * (X j (D.n i) / D.n i) :=
      Finset.sum_congr rfl fun j _ => by ring
    rw [he] at h
    exact h

end Foliation.AllRanks.Local.LieAlgebroid
