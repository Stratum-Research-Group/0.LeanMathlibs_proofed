import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.CharacterUnits
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationInvariant
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension DirectSum
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] {j : ℕ} (G : TorusGrading k K j)

instance instGradedMonoidPc : SetLike.GradedMonoid G.pc where
  one_mem := G.one
  mul_mem := fun i i' _ _ hx hy => G.mul i i' _ _ hx hy

abbrev HomogeneousDirectSum := ⨁ l, G.pc l

def coeRingHom : HomogeneousDirectSum G →+* K := DirectSum.coeRingHom G.pc

theorem coeRingHom_of (l : Fin j → ℤ) (y : G.pc l) : coeRingHom G (of (fun l => G.pc l) l y) = y :=
  DirectSum.coeRingHom_of _ _ _

theorem coeRingHom_injective : Function.Injective (coeRingHom G) := by
  have e : ∀ x, coeRingHom G x = DirectSum.coeLinearMap G.pc x := by
    intro x
    induction x using DirectSum.induction_on with
    | zero => simp
    | of l y => rw [coeRingHom_of, coeLinearMap_of]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  have hinj : Function.Injective (DirectSum.coeLinearMap G.pc) := G.indep.dfinsupp_lsum_injective
  intro x y h
  apply hinj
  rw [← e, ← e, h]

theorem exists_coeRingHom_eq_of_mem_iSup {x : K} (hx : x ∈ ⨆ l, G.pc l) : ∃ r, coeRingHom G r = x := by
  refine Submodule.iSup_induction G.pc (motive := fun x => ∃ r, coeRingHom G r = x) hx
    (fun l x hx => ⟨of (fun l => G.pc l) l ⟨x, hx⟩, coeRingHom_of _ _ _⟩) ⟨0, map_zero _⟩ ?_
  rintro x y ⟨a, rfl⟩ ⟨b, rfl⟩
  exact ⟨a + b, map_add _ _ _⟩

def twist (t : Fin j → kˣ) : HomogeneousDirectSum G →+* HomogeneousDirectSum G :=
  DirectSum.toSemiring (fun l => (of (fun l => G.pc l) l).comp (DistribSMul.toAddMonoidHom (G.pc l) (character l t)))
    (by
      rw [AddMonoidHom.comp_apply, DistribSMul.toAddMonoidHom_apply, character_apply, characterUnits_zero, Units.val_one,
        one_smul]
      rfl)
    (by
      intro i i' a b
      simp only [AddMonoidHom.comp_apply, DistribSMul.toAddMonoidHom_apply, DirectSum.of_mul_of]
      congr 1
      apply Subtype.ext
      simp only [SetLike.coe_gMul, SetLike.val_smul, character_apply, characterUnits_add, Units.val_mul]
      rw [smul_mul_smul_comm])

theorem twist_of (t : Fin j → kˣ) (l : Fin j → ℤ) (y : G.pc l) :
    twist G t (of (fun l => G.pc l) l y) = of (fun l => G.pc l) l (character l t • y) :=
  DirectSum.toSemiring_of _ _ _ _ _

theorem character_mul_character_inv (l : Fin j → ℤ) (t : Fin j → kˣ) : character l t * character l t⁻¹ = 1 := by
  rw [character_apply, character_apply, characterUnits_inv, ← Units.val_mul, mul_inv_cancel, Units.val_one]

theorem twist_comp_twist_inv (t : Fin j → kˣ) : (twist G t).comp (twist G t⁻¹) = RingHom.id _ := by
  apply DirectSum.ringHom_ext
  intro l y
  rw [RingHom.comp_apply, twist_of, twist_of, RingHom.id_apply, smul_smul, character_mul_character_inv, one_smul]

theorem twist_injective (t : Fin j → kˣ) : Function.Injective (twist G t) := by
  have h := twist_comp_twist_inv G t⁻¹
  rw [inv_inv] at h
  intro x y hxy
  have := congrArg (twist G t⁻¹) hxy
  rwa [← RingHom.comp_apply, h, ← RingHom.comp_apply, h, RingHom.id_apply, RingHom.id_apply] at this

instance instIsDomainHomogeneousDirectSum : IsDomain (HomogeneousDirectSum G) := Function.Injective.isDomain (coeRingHom G) (coeRingHom_injective G)

instance instAlgebraHomogeneousDirectSum : Algebra (HomogeneousDirectSum G) K := (coeRingHom G).toAlgebra

theorem algebraMap_eq : algebraMap (HomogeneousDirectSum G) K = coeRingHom G := rfl

instance instIsFractionRingHomogeneousDirectSum : IsFractionRing (HomogeneousDirectSum G) K := by
  refine (isLocalization_iff _ _).2 ⟨fun y => ?_, fun z => ?_, fun {x y} h => ⟨1, by rw [coeRingHom_injective G h]⟩⟩
  · have : (y : HomogeneousDirectSum G) ≠ 0 := nonZeroDivisors.ne_zero y.2
    exact IsUnit.mk0 _ (by rw [algebraMap_eq]; exact (map_ne_zero_iff _ (coeRingHom_injective G)).2 this)
  · obtain ⟨a, ha, b, hb, hb0, rfl⟩ := G.frac z
    obtain ⟨a', rfl⟩ := exists_coeRingHom_eq_of_mem_iSup G ha
    obtain ⟨b', rfl⟩ := exists_coeRingHom_eq_of_mem_iSup G hb
    have hb' : b' ≠ 0 := fun h => hb0 (by rw [h, map_zero])
    refine ⟨⟨a', ⟨b', mem_nonZeroDivisors_of_ne_zero hb'⟩⟩, ?_⟩
    simp only [algebraMap_eq]
    exact div_mul_cancel₀ _ hb0

noncomputable def fieldTwist (t : Fin j → kˣ) : K →+* K :=
  IsFractionRing.lift (A := HomogeneousDirectSum G) (K := K) (g := (coeRingHom G).comp (twist G t)) ((coeRingHom_injective G).comp (twist_injective G t))

theorem fieldTwist_coeRingHom (t : Fin j → kˣ) (r : HomogeneousDirectSum G) : fieldTwist G t (coeRingHom G r) = coeRingHom G (twist G t r) :=
  IsFractionRing.lift_algebraMap (A := HomogeneousDirectSum G) (K := K) _ r

theorem fieldTwist_of_mem_piece (t : Fin j → kˣ) {l : Fin j → ℤ} {y : K} (hy : y ∈ G.pc l) : fieldTwist G t y = character l t • y := by
  have := fieldTwist_coeRingHom G t (of (fun l => G.pc l) l ⟨y, hy⟩)
  rw [coeRingHom_of, twist_of, coeRingHom_of] at this
  rw [this]
  rfl

theorem fieldTwist_fieldTwist_inv (t : Fin j → kˣ) (x : K) : fieldTwist G t (fieldTwist G t⁻¹ x) = x := by
  have : (fieldTwist G t).comp (fieldTwist G t⁻¹) = RingHom.id K := by
    apply IsFractionRing.ringHom_ext (A := HomogeneousDirectSum G)
    intro r
    rw [algebraMap_eq, RingHom.comp_apply, fieldTwist_coeRingHom, fieldTwist_coeRingHom, ← RingHom.comp_apply (twist G t), twist_comp_twist_inv,
      RingHom.id_apply, RingHom.id_apply]
  exact congrArg (fun f : K →+* K => f x) this

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationInvariant
