import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.ClosedSubspaceAffineCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PassesToClosedSubspace
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PassesToOpenModel
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  {j : ℕ} {F : EquivariantBoundaryVariety k K j} {η' : Subalgebra k K} (ρ' : η' →ₐ[k] K') (Q : QuasiProjectiveSections F)

noncomputable def sectionRatio (i0 i : ChartIndex η' Q) : K' := ρ' ⟨Q.s i.1 / Q.s i0.1, i0.2 i.1⟩

noncomputable abbrev imageChart (i : ChartIndex η' Q) : Subalgebra k K' := specializationImage η' ρ' (affineChart Q i.1)

theorem isUnitIn_sections_div (a b : ChartIndex η' Q) : IsUnitIn η' (Q.s a.1 / Q.s b.1) :=
  ⟨b.2 a.1, div_ne_zero (Q.ne _) (Q.ne _), by rw [inv_div]; exact a.2 b.1⟩

variable (hker : ∀ x : η', ρ' x = 0 ↔ ¬ IsUnitIn η' (x : K))
include hker

theorem sectionRatio_ne_zero (i0 i : ChartIndex η' Q) : sectionRatio ρ' Q i0 i ≠ 0 := apply_ne_zero_of_isUnitIn ρ' hker (isUnitIn_sections_div Q i i0)

theorem sectionRatio_div_sectionRatio (i0 a b : ChartIndex η' Q) :
    sectionRatio ρ' Q i0 a / sectionRatio ρ' Q i0 b = ρ' ⟨Q.s a.1 / Q.s b.1, b.2 a.1⟩ := by
  rw [div_eq_iff (sectionRatio_ne_zero ρ' Q hker i0 b)]
  unfold sectionRatio
  rw [← map_mul]
  congr 1
  apply Subtype.ext
  show Q.s a.1 / Q.s i0.1 = Q.s a.1 / Q.s b.1 * (Q.s b.1 / Q.s i0.1)
  rw [div_mul_div_comm, mul_comm (Q.s b.1) (Q.s i0.1), mul_div_mul_right _ _ (Q.ne b.1)]

theorem sectionRatio_div_mem_imageChart (hB : ChartAxioms k) (i0 i l : ChartIndex η' Q) : sectionRatio ρ' Q i0 l / sectionRatio ρ' Q i0 i ∈ imageChart ρ' Q i := by
  rw [sectionRatio_div_sectionRatio ρ' Q hker]
  exact (mem_specializationImage ρ').2 ⟨_, sections_div_mem_affineChart Q hB i.1 l.1, rfl⟩

theorem exists_pow_sectionRatio_mul_mem_imageChart (hB : ChartAxioms k) (i0 a b : ChartIndex η' Q) :
    ∀ y ∈ imageChart ρ' Q a, ∃ n : ℕ, (sectionRatio ρ' Q i0 a / sectionRatio ρ' Q i0 b) ^ n * y ∈ imageChart ρ' Q b := by
  intro y hy
  obtain ⟨y₀, hy₀, rfl⟩ := (mem_specializationImage ρ').1 hy
  obtain ⟨n, hn⟩ := exists_pow_ratio_mul_mem_affineChart Q hB a.1 b.1 _ hy₀
  refine ⟨n, (mem_specializationImage ρ').2 ⟨⟨Q.s a.1 / Q.s b.1, b.2 a.1⟩ ^ n * y₀, by push_cast; exact hn, ?_⟩⟩
  rw [map_mul, map_pow, sectionRatio_div_sectionRatio ρ' Q hker]

theorem isFractionField_imageChart (hB : ChartAxioms k) (hη : η' ∈ F.X) (hsurj : Function.Surjective ρ') (i : ChartIndex η' Q) :
    IsFractionField (imageChart ρ' Q i) := by
  intro x
  obtain ⟨z, rfl⟩ := hsurj x
  have hsp : η' ∈ spec (affineChart Q i.1) := by
    rw [(affineChart_isNormalAffineChart_isHomogeneous_spec Q i.1).2.2]
    exact ⟨hη, i.2⟩
  obtain ⟨a, ha, b, hb, hbU, hz⟩ := ((hB.spec_iff).1 hsp).2.2 z z.2
  have hle := affineChart_le Q hB hη i
  refine ⟨ρ' ⟨a, hle ha⟩, (mem_specializationImage ρ').2 ⟨_, ha, rfl⟩, ρ' ⟨b, hle hb⟩, (mem_specializationImage ρ').2 ⟨_, hb, rfl⟩,
    apply_ne_zero_of_isUnitIn ρ' hker hbU, ?_⟩
  rw [eq_div_iff (apply_ne_zero_of_isUnitIn ρ' hker hbU), ← map_mul]
  congr 1
  apply Subtype.ext
  show (z : K) * b = a
  rw [hz, div_mul_cancel₀ _ hbU.2.1]

end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  {j : ℕ} {F : EquivariantBoundaryVariety k K j} {η' : Subalgebra k K} (ρ' : η' →ₐ[k] K') (Q : QuasiProjectiveSections F)

theorem fg_specializationImage {A : Subalgebra k K} (hle : A ≤ η') (hfg : A.FG) : (specializationImage η' ρ' A).FG := by
  have h : Subalgebra.comap η'.val A = (⊤ : Subalgebra k A).map (Subalgebra.inclusion hle) := by
    ext x
    simp only [Subalgebra.mem_comap, Subalgebra.mem_map, Algebra.mem_top, true_and]
    constructor
    · intro hx
      exact ⟨⟨x, hx⟩, rfl⟩
    · rintro ⟨y, rfl⟩
      exact y.2
  unfold specializationImage
  rw [h]
  exact (((Subalgebra.fg_top A).2 hfg).map _).map _

theorem isHomogeneous_imageChart (hB : ChartAxioms k) (hG : GradingProperties k) (hη : η' ∈ F.X) (G' : TorusGrading k K' j)
    (hpc : ∀ l, (G'.pc l : Set K') = ρ' '' {x : η' | (x : K) ∈ F.G.pc l}) (i : ChartIndex η' Q) : G'.IsHomogeneous (imageChart ρ' Q i) := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := (mem_specializationImage ρ').1 ((Subalgebra.mem_toSubmodule _).1 hx)
  obtain ⟨s, c, hc, hsum⟩ := hG.decomp (affineChart_isNormalAffineChart_isHomogeneous_spec Q i.1).2.1 hy
  have hle := affineChart_le Q hB hη i
  let c' : (Fin j → ℤ) → η' := fun l => ⟨c l, hle (hc l).2⟩
  have hy' : y = ∑ l ∈ s, c' l := by
    apply Subtype.ext
    rw [hsum]
    simp [c']
  rw [hy', map_sum]
  refine Submodule.sum_mem _ fun l _ => Submodule.mem_iSup_of_mem l (Submodule.mem_inf.2 ⟨?_, ?_⟩)
  · show ρ' (c' l) ∈ (G'.pc l : Set K')
    rw [hpc l]
    exact ⟨c' l, (hc l).1, rfl⟩
  · exact (Subalgebra.mem_toSubmodule _).2 ((mem_specializationImage ρ').2 ⟨c' l, (hc l).2, rfl⟩)

theorem isHomogeneous_sectionRatio (G' : TorusGrading k K' j)
    (hpc : ∀ l, (G'.pc l : Set K') = ρ' '' {x : η' | (x : K) ∈ F.G.pc l}) (i0 i : ChartIndex η' Q) :
    IsHomogeneous G' (sectionRatio ρ' Q i0 i) := by
  obtain ⟨li, hli⟩ := Q.hom i.1
  obtain ⟨l0, hl0⟩ := Q.hom i0.1
  refine ⟨li + -l0, ?_⟩
  show sectionRatio ρ' Q i0 i ∈ (G'.pc (li + -l0) : Set K')
  rw [hpc]
  refine ⟨_, ?_, rfl⟩
  show Q.s i.1 / Q.s i0.1 ∈ F.G.pc (li + -l0)
  rw [div_eq_mul_inv]
  exact F.G.mul _ _ _ _ hli (F.G.inv _ _ hl0)

end
end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PassesToClosedSubspace
