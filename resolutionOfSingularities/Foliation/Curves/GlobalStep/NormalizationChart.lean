import Foliation.Curves.GlobalStep.NormalizationInExtension

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Statement.CompleteModels Compat.Patching

universe u

section
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra K L] [Algebra k L]
  [IsScalarTower k K L]

def SubringLiesOver (R : Subalgebra k L) (y : Subalgebra k K) : Prop :=
  (∀ x ∈ y, algebraMap K L x ∈ R) ∧ ∀ x ∈ y, ¬ IsUnitIn y x → ¬ IsUnitIn R (algebraMap K L x)

theorem SubringLiesOver.isUnitIn_algebraMap {R : Subalgebra k L} {y : Subalgebra k K} (h : SubringLiesOver R y) {x : K} (hx : IsUnitIn y x) :
    IsUnitIn R (algebraMap K L x) :=
  ⟨h.1 x hx.1, (map_ne_zero _).2 hx.2.1, by rw [← map_inv₀]; exact h.1 _ hx.2.2⟩

theorem isUnitIn_algebraMap_of_subset {S : Subalgebra k K} {T : Subalgebra k L} (hT : ∀ x ∈ S, algebraMap K L x ∈ T) {x : K}
    (hx : IsUnitIn S x) : IsUnitIn T (algebraMap K L x) :=
  ⟨hT x hx.1, (map_ne_zero _).2 hx.2.1, by rw [← map_inv₀]; exact hT _ hx.2.2⟩

theorem isIntegral_of_coe_le {S : Subalgebra k L} {R' : Type*} [CommRing R'] [Algebra R' L] (T : Subalgebra R' L)
    (h : (S : Set L) ⊆ T) {x : L} (hx : IsIntegral S x) : IsIntegral T x := by
  obtain ⟨p, hp, hx⟩ := hx
  let ψ : S →+* T := (S.val.toRingHom).codRestrict T (fun z => h z.2)
  refine ⟨p.map ψ, hp.map ψ, ?_⟩
  rw [Polynomial.eval₂_map]
  exact hx

variable [CharZero k] [Desingularization.PerfectBaseField k]

theorem isChart_normalizationIn [FiniteDimensional K L] {A : Subalgebra k K} (hA : IsAffineChart A) : IsAffineChart (normalizationIn L A) := by
  classical
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  obtain ⟨hN, hF, hI, hT⟩ := (ChartProperties.subalgebraSpectrumProperties k).chart hA
  have := hN; have := hF; have := hI
  let C := integralClosure A L
  letI : CommRing A := A.toCommRing
  letI : CommRing C := C.toCommRing
  letI aAC : Algebra A C := C.algebra
  letI aCL : Algebra C L := C.toAlgebra
  let aAL : Algebra A L := inferInstance
  letI : @IsScalarTower A C L aAC.toSMul aCL.toSMul aAL.toSMul :=
    @IsScalarTower.of_algebraMap_eq A C L A.toCommSemiring C.toCommSemiring inferInstance
      aAC aCL aAL (fun _ => rfl)
  letI : IsIntegralClosure C A L := integralClosure.isIntegralClosure A L
  refine ⟨?_, ?_, ?_⟩
  ·
    haveI : Module.Finite A C := IsIntegralClosure.finite A K L C
    obtain ⟨TA, hTA⟩ := hA.1
    obtain ⟨T, hT⟩ := (Module.Finite.fg_top : (⊤ : Submodule A (integralClosure A L)).FG)
    refine ⟨TA.image (algebraMap K L) ∪ T.image (fun t : integralClosure A L => t.1), le_antisymm ?_ ?_⟩
    · rw [Algebra.adjoin_le_iff]
      intro z hz
      rw [Finset.coe_union, Finset.coe_image, Finset.coe_image] at hz
      rcases hz with ⟨a, ha, rfl⟩ | ⟨t, -, rfl⟩
      · have haA : a ∈ A := hTA ▸ Algebra.subset_adjoin ha
        exact mem_normalizationIn.2 (isIntegral_algebraMap_of_mem' haA)
      · exact mem_normalizationIn.2 t.2
    · intro z hz
      have hz' : (⟨z, mem_normalizationIn.1 hz⟩ : integralClosure A L) ∈ Submodule.span A (T : Set (integralClosure A L)) := by
        rw [hT]; trivial
      set S := Algebra.adjoin k ((TA.image (algebraMap K L) ∪ T.image (fun t : integralClosure A L => t.1) : Finset L) : Set L)
      have hAS : ∀ a ∈ A, algebraMap K L a ∈ S := by
        intro a ha
        rw [← hTA] at ha
        refine Algebra.adjoin_induction (fun x hx => ?_) (fun c => ?_) (fun x y _ _ hx hy => ?_)
          (fun x y _ _ hx hy => ?_) ha
        · exact Algebra.subset_adjoin (Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx)))
        · rw [← IsScalarTower.algebraMap_apply]; exact S.algebraMap_mem c
        · rw [map_add]; exact S.add_mem hx hy
        · rw [map_mul]; exact S.mul_mem hx hy
      have key : ∀ w ∈ Submodule.span A (T : Set (integralClosure A L)), ((w : integralClosure A L) : L) ∈ S := by
        intro w hw
        refine Submodule.span_induction (fun x hx => ?_) (by simp [S.zero_mem]) (fun x y _ _ hx hy => ?_)
          (fun a x _ hx => ?_) hw
        · exact Algebra.subset_adjoin (Finset.mem_coe.2 (Finset.mem_union_right _
            (Finset.mem_image_of_mem (fun t : integralClosure A L => t.1) hx)))
        · simpa using S.add_mem hx hy
        · rw [Subalgebra.coe_smul, Algebra.smul_def]
          exact S.mul_mem (hAS a a.2) hx
      exact key _ hz'
  ·
    intro z
    obtain ⟨d, hd, hdz⟩ := exists_integral_multiples A K {z}
    have hi := hdz z (Finset.mem_singleton_self z)
    have hd0 : algebraMap K L (d : K) ≠ 0 := by
      rw [map_ne_zero]; intro h; exact hd (Subtype.ext h)
    refine ⟨algebraMap K L d * z, mem_normalizationIn.2 ?_, algebraMap K L d, mem_normalizationIn.2 (isIntegral_algebraMap_of_mem' d.2), hd0, ?_⟩
    · rw [Algebra.smul_def] at hi; exact hi
    · field_simp
  ·
    intro x hx
    have h1 : IsIntegral (integralClosure A L) x :=
      isIntegral_of_coe_le (integralClosure A L) (fun z hz => hz) hx
    letI : Algebra.IsIntegral A C := integralClosure.algebraIsIntegral
    exact mem_normalizationIn.2 (isIntegral_trans (R := A) (A := C) x h1)

end

end Foliation.Curves.GlobalStep
