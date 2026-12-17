import Foliation.AllRanks.Local.Slicing.EssEtaleModIdeal
import Foliation.Curves.Local.Uniformization.SubalgebraInterField

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing Statement.RationalCharts Slicing

variable {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]
variable {D : UniformizationData k Ω E} (P : SliceChoices D) {EH : Type u} [Field EH] [Algebra k EH] (jH : P.chart.R →ₐ[k] EH)

def sliceImageSubalgebra {n ρ : ℕ} (hP : P.IsAdmissible n ρ) (hle : scaledBoundaryNormalization P.chart P.boundaryScale ≤ P.chart.R) (hOR : P.sliceScaledNormalization jH ≤ P.sliceRing jH)
    (S : @Subalgebra (scaledBoundaryNormalization P.chart P.boundaryScale) P.chart.R _ _ (Subalgebra.inclusion hle).toRingHom.toAlgebra) :
    @Subalgebra (P.sliceScaledNormalization jH) (P.sliceRing jH) _ _ (Subalgebra.inclusion hOR).toRingHom.toAlgebra :=
  letI : Algebra (scaledBoundaryNormalization P.chart P.boundaryScale) P.chart.R := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  letI : Algebra (P.sliceScaledNormalization jH) (P.sliceRing jH) := (Subalgebra.inclusion hOR).toRingHom.toAlgebra
  { carrier := jH.rangeRestrict '' (S : Set P.chart.R)
    mul_mem' := by
      rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
      exact ⟨a * b, S.mul_mem ha hb, map_mul _ _ _⟩
    add_mem' := by
      rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
      exact ⟨a + b, S.add_mem ha hb, map_add _ _ _⟩
    algebraMap_mem' := by
      intro b
      obtain ⟨a, rfl⟩ := sharpToSlice_surjective P jH hP b
      refine ⟨algebraMap (scaledBoundaryNormalization P.chart P.boundaryScale) P.chart.R a, S.algebraMap_mem a, Subtype.ext ?_⟩
      rfl }

theorem mem_sliceImageSubalgebra {n ρ : ℕ} (hP : P.IsAdmissible n ρ) (hle : scaledBoundaryNormalization P.chart P.boundaryScale ≤ P.chart.R) (hOR : P.sliceScaledNormalization jH ≤ P.sliceRing jH)
    (S : @Subalgebra (scaledBoundaryNormalization P.chart P.boundaryScale) P.chart.R _ _ (Subalgebra.inclusion hle).toRingHom.toAlgebra) (y : P.sliceRing jH) :
    y ∈ sliceImageSubalgebra P jH hP hle hOR S ↔ ∃ x ∈ S, jH.rangeRestrict x = y := Iff.rfl

set_option synthInstance.maxHeartbeats 100000 in
theorem isLocalIndEtaleOver_sliceScaledNormalization_RH {n ρ : ℕ} (hP : P.IsAdmissible n ρ) (hj : P.IsSliceMap jH) : IsLocalIndEtaleOver (P.sliceScaledNormalization jH) (P.sliceRing jH) := by
  classical
  obtain ⟨hle, hloc1, ι, Rα, hdir, hcov, hα⟩ := hP.2.2.2.1.2.2.1
  have hOR : P.sliceScaledNormalization jH ≤ P.sliceRing jH := fun x hx => by
    obtain ⟨a, -, rfl⟩ := (mem_sliceScaledNormalization_iff P jH).1 hx
    exact jH.mem_range_self a
  refine ⟨hOR, ?_⟩
  letI algAR : Algebra (scaledBoundaryNormalization P.chart P.boundaryScale) P.chart.R := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  letI algBT : Algebra (P.sliceScaledNormalization jH) (P.sliceRing jH) := (Subalgebra.inclusion hOR).toRingHom.toAlgebra
  let φA : scaledBoundaryNormalization P.chart P.boundaryScale →+* P.sliceScaledNormalization jH := (sharpToSlice P jH hP).toRingHom
  letI algAB : Algebra (scaledBoundaryNormalization P.chart P.boundaryScale) (P.sliceScaledNormalization jH) := φA.toAlgebra
  have hAB : Function.Surjective (algebraMap (scaledBoundaryNormalization P.chart P.boundaryScale) (P.sliceScaledNormalization jH)) := sharpToSlice_surjective P jH hP
  let j' : P.chart.R →+* P.sliceRing jH := jH.rangeRestrict.toRingHom
  have hj'surj : Function.Surjective j' := fun y => by
    obtain ⟨z, hz⟩ := y.2
    exact ⟨z, Subtype.ext hz⟩
  have hH := hP.1.isOfRationalType.1.isHenselizationAtOrigin
  haveI hRl : IsLocalRing P.chart.R := by obtain ⟨-, hHL, -⟩ := hH; exact hHL.toIsLocalRing
  haveI : Nontrivial (P.sliceRing jH) := inferInstance
  haveI hTl : IsLocalRing (P.sliceRing jH) := IsLocalRing.of_surjective' j' hj'surj
  have hutm : (⟨P.sliceElement, ut_mem_R P hP⟩ : P.chart.R) ∈ maximalIdeal P.chart.R := by
    obtain ⟨w, -, hut⟩ := exists_isUnit_ut_eq_mul_u P hP
    rw [hut]
    obtain ⟨-, hHL, hy, -⟩ := hH
    exact Ideal.mul_mem_left _ _ (hy (.inr (.inr P.sliceCoordinate)))

  have hmk : ∀ a : P.chart.R, ¬ IsUnit a → ¬ IsUnit (j' a) := by
    intro a ha hu
    obtain ⟨b, hb⟩ := hu.exists_right_inv
    obtain ⟨b', rfl⟩ := hj'surj b
    have h0 : jH (a * b' - 1) = 0 := by
      have := congrArg Subtype.val hb
      simp only [j', map_mul] at this
      rw [map_sub, map_mul, map_one]
      exact sub_eq_zero.2 this
    obtain ⟨w, hw, he⟩ := (hj.2.1 _).1 h0
    have h2 : a * b' - 1 ∈ maximalIdeal P.chart.R := by
      have e : a * b' - 1 = ⟨P.sliceElement, ut_mem_R P hP⟩ * ⟨w, hw⟩ := Subtype.ext he
      rw [e]; exact Ideal.mul_mem_right _ _ hutm
    have h1 : (1 : P.chart.R) ∈ maximalIdeal P.chart.R := by
      have := sub_mem (Ideal.mul_mem_right b' _ ((mem_maximalIdeal a).2 ha)) h2
      simpa using this
    exact (IsLocalRing.maximalIdeal.isMaximal P.chart.R).ne_top ((Ideal.eq_top_iff_one _).mpr h1)
  haveI hAl : IsLocalRing (scaledBoundaryNormalization P.chart P.boundaryScale) := by
    obtain ⟨hreg, -⟩ := hP.2.2.1.2.2.2.2.2.2.2.1
    exact hreg.toIsLocalRing
  have hindA : Algebra.LocalIndEtale (scaledBoundaryNormalization P.chart P.boundaryScale) P.chart.R := ⟨hloc1, ι, Rα, hdir, hcov, hα⟩
  refine ⟨⟨fun b hb => ?_⟩, ι, fun i => sliceImageSubalgebra P jH hP hle hOR (Rα i), ?_, ?_, fun i => ⟨?_, ?_⟩⟩
  ·
    obtain ⟨a, rfl⟩ := hAB b
    have hb' : IsUnit (j' (algebraMap (scaledBoundaryNormalization P.chart P.boundaryScale) P.chart.R a)) := by
      have e : j' (algebraMap (scaledBoundaryNormalization P.chart P.boundaryScale) P.chart.R a) = algebraMap (P.sliceScaledNormalization jH) (P.sliceRing jH) (algebraMap _ _ a) :=
        Subtype.ext rfl
      rw [e]; exact hb
    by_contra hna
    have hau : ¬ IsUnit a := fun h => hna (h.map _)
    exact hmk _ (fun h => hau (hloc1.map_nonunit a h)) hb'
  · intro i j
    obtain ⟨l, hil, hjl⟩ := hdir i j
    refine ⟨l, fun y hy => ?_, fun y hy => ?_⟩
    · obtain ⟨x, hx, rfl⟩ := hy; exact ⟨x, hil hx, rfl⟩
    · obtain ⟨x, hx, rfl⟩ := hy; exact ⟨x, hjl hx, rfl⟩
  · intro y
    obtain ⟨x, rfl⟩ := hj'surj y
    obtain ⟨i, hi⟩ := hcov x
    exact ⟨i, x, hi, rfl⟩
  ·
    refine ⟨fun y hy => ?_⟩
    obtain ⟨x, hx, hxy⟩ := y.2
    by_contra hna
    have hxu : ¬ IsUnit (⟨x, hx⟩ : Rα i) := fun h => hna (by
      have := h.map ((j'.comp (Rα i).val.toRingHom).codRestrict (sliceImageSubalgebra P jH hP hle hOR (Rα i))
        (fun z => ⟨z, z.2, rfl⟩))
      convert this using 1
      exact Subtype.ext hxy.symm)
    have hxR : ¬ IsUnit x := fun h => hxu ((hα i).1.map_nonunit ⟨x, hx⟩ h)
    exact hmk x hxR (by rw [show j' x = (sliceImageSubalgebra P jH hP hle hOR (Rα i)).val y from hxy]; exact hy)
  ·
    letI : CommRing (Rα i) := (Rα i).toCommRing
    haveI hSl : IsLocalRing (Rα i) := Curves.Local.Uniformization.isLocalRing_of_essentiallyEtale (hα i).2
    let T := sliceImageSubalgebra P jH hP hle hOR (Rα i)
    let fi : Rα i →+* T := (j'.comp (Rα i).val.toRingHom).codRestrict T (fun z => ⟨z, z.2, rfl⟩)
    have hfi : Function.Surjective fi := by
      rintro ⟨y, x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
    haveI : Nontrivial T := inferInstance
    haveI : IsLocalRing T := IsLocalRing.of_surjective' fi hfi
    haveI hlh : IsLocalHom (algebraMap (Rα i) P.chart.R) := ⟨fun a h => (hα i).1.map_nonunit a h⟩
    haveI hff : Module.FaithfullyFlat (Rα i) P.chart.R :=
      Algebra.faithfullyFlatLocalIndEtaleOverEssentiallyEtale (scaledBoundaryNormalization P.chart P.boundaryScale) (Rα i) P.chart.R (hα i).2 hindA hlh
    refine essentiallyEtale_quotient_of_surjective hAB (hα i).2 fi hfi (fun a => Subtype.ext (Subtype.ext rfl)) (fun s hs => ?_)
    have h0 : jH (s : P.chart.R) = 0 := by
      have := congrArg (fun z : T => ((z : P.sliceRing jH) : EH)) hs
      exact this
    obtain ⟨w, hw, he⟩ := (hj.2.1 _).1 h0
    let ut' : scaledBoundaryNormalization P.chart P.boundaryScale := ⟨P.sliceElement, ut_mem_scaledBoundaryNormalization P hP⟩
    let b0 : Rα i := algebraMap (scaledBoundaryNormalization P.chart P.boundaryScale) (Rα i) ut'
    let x0 : P.chart.R := ⟨w, hw⟩
    have hx0 : algebraMap (Rα i) P.chart.R b0 * x0 = algebraMap (Rα i) P.chart.R s := Subtype.ext he.symm
    obtain ⟨y, hy⟩ := dvd_of_dvd_algebraMap_of_faithfullyFlat s b0 x0 hx0
    refine ⟨ut', ?_, y, hy.symm⟩
    apply Subtype.ext
    show ((sharpToSlice P jH hP ut' : P.sliceScaledNormalization jH) : EH) = 0
    rw [sharpToSlice_apply P jH hP]
    exact sliceMapExtendByZero_ut_eq_zero P jH hj hP

end Foliation.AllRanks.Local.Slicing
