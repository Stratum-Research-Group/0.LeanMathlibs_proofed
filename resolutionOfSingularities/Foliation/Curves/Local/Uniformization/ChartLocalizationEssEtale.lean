import Foliation.Curves.Local.Uniformization.ChartLocalizationNormOne
import Foliation.Algebra.UnramifiedOverNormalEtaleStatement

universe u

namespace Foliation.Curves.Local.Uniformization

open Derivations Uniformization Algebra
open scoped TensorProduct

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K} {T : BlockTower Ω}

noncomputable def paramFieldToChartLocalRing (hF : F.IsMonomialFrame) (c : TowerChart F T) : paramField F →+* chartLocalRing c where
  toFun x := ⟨x, mem_chartLocalRing_of_mem_paramField hF c x.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

section Struct

variable (hF : F.IsMonomialFrame) {c : TowerChart F T} (hc : c.IsTowerChart)

@[reducible] noncomputable def paramFieldAlgebraChartLocalRing : Algebra (paramField F) (chartLocalRing c) := (paramFieldToChartLocalRing hF c).toAlgebra

@[reducible] noncomputable def chartLocalRingAlgebraLocN : Algebra (chartLocalRing c) (localizationAtContraction (chartResiduePolyRing c)) :=
  (Subalgebra.inclusion (chartLocalRing_le_localizationAtContraction hc)).toRingHom.toAlgebra

end Struct

theorem isLocalHom_inclusion_of_isDominatedLocalSubring {S S' : Subalgebra k Ω} (h : S ≤ S') (hS : IsDominatedLocalSubring S)
    (hS' : IsDominatedLocalSubring S') :
    letI := (Subalgebra.inclusion h).toRingHom.toAlgebra
    IsLocalHom (algebraMap S S') := by
  letI := (Subalgebra.inclusion h).toRingHom.toAlgebra
  exact ⟨fun p hp => (isUnit_iff_norm_eq_one_of_isDominatedLocalSubring hS p).2 ((isUnit_iff_norm_eq_one_of_isDominatedLocalSubring hS' _).1 hp)⟩

theorem mem_localizationAtContraction_of_mem_kap {c : TowerChart F T} {x : Ω} (hx : x ∈ c.residueField) : x ∈ localizationAtContraction (chartResiduePolyRing c) :=
  mem_localizationAtContraction_of_mem _ (Algebra.subset_adjoin (Or.inl (Or.inl hx)))

set_option maxHeartbeats 850000 in
theorem essentiallyEtale_localizationAtContraction_chartResiduePolyRing (hE29 : UnramifiedOverNormalIsEssentiallyEtale.{u}) (hstd : IsStandardFramedSetup K F) (hC7 : ChartRingsRegularHenselisation K F)
    (hT : T.IsBlockTower F) {c : TowerChart F T} (hc : c.IsTowerChart)
    [IsRegularLocalRing (chartLocalRing c)] [IsIntegrallyClosed (chartLocalRing c)] :
    @EssentiallyEtale (chartLocalRing c) (localizationAtContraction (chartResiduePolyRing c)) _ _ (chartLocalRingAlgebraLocN hc) := by
  classical
  have hF := hstd.2
  have : CharZero k := hstd.1.1
  let C := localizationAtContraction (chartResiduePolyRing c)
  letI iFP : Algebra (paramField F) (chartLocalRing c) := paramFieldAlgebraChartLocalRing hF
  letI iPC : Algebra (chartLocalRing c) C := chartLocalRingAlgebraLocN hc
  letI iFC : Algebra (paramField F) C := ((algebraMap (chartLocalRing c) C).comp (algebraMap (paramField F) (chartLocalRing c))).toAlgebra
  have tFPC : IsScalarTower (paramField F) (chartLocalRing c) C := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hA1 : ∀ s ∈ chartResiduePolyRing c, ‖s‖ ≤ 1 := norm_le_one_of_mem_chartResiduePolyRing hC7 hT hc

  have : CharZero (paramField F) := charZero_of_injective_algebraMap (algebraMap k (paramField F)).injective
  have : FiniteDimensional (paramField F) (chartResidueField hc) := finiteDimensional_chartResidueField hc
  have : Algebra.IsSeparable (paramField F) (chartResidueField hc) := Algebra.IsSeparable.of_integral _ _
  have : Algebra.FormallyUnramified (paramField F) (chartResidueField hc) := Algebra.FormallyUnramified.of_isSeparable _ _

  let g : chartResidueField hc →ₐ[paramField F] C :=
    { toFun := fun x => ⟨x, mem_localizationAtContraction_of_mem_kap (c := c) x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  let φ : chartLocalRing c ⊗[paramField F] chartResidueField hc →ₐ[chartLocalRing c] C :=
    Algebra.TensorProduct.lift (Algebra.ofId (chartLocalRing c) C) g (fun _ _ => Commute.all _ _)

  have hA0P : ∀ x ∈ chartPolyRing c, x ∈ chartLocalRing c := fun x hx => mem_localizationAtContraction_of_mem _ hx
  have hrange : ∀ (a : Ω) (ha : a ∈ chartResiduePolyRing c), (⟨a, mem_localizationAtContraction_of_mem _ ha⟩ : C) ∈ φ.range := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with (hx | hx) | hx
      · refine (AlgHom.mem_range φ).2 ⟨1 ⊗ₜ ⟨x, (show x ∈ chartResidueField hc from hx)⟩, ?_⟩
        rw [Algebra.TensorProduct.lift_tmul, _root_.map_one, one_mul]
        rfl
      · have hx0 : x ∈ chartPolyRing c := by unfold chartPolyRing; exact Algebra.subset_adjoin (Or.inl (Or.inr hx))
        refine (AlgHom.mem_range φ).2 ⟨⟨x, hA0P x hx0⟩ ⊗ₜ 1, ?_⟩
        rw [Algebra.TensorProduct.lift_tmul, _root_.map_one, mul_one]
        rfl
      · have hx0 : x ∈ chartPolyRing c := by unfold chartPolyRing; exact Algebra.subset_adjoin (Or.inr hx)
        refine (AlgHom.mem_range φ).2 ⟨⟨x, hA0P x hx0⟩ ⊗ₜ 1, ?_⟩
        rw [Algebra.TensorProduct.lift_tmul, _root_.map_one, mul_one]
        rfl
    | algebraMap r =>
      have := φ.range.algebraMap_mem (algebraMap k (chartLocalRing c) r)
      exact this
    | add x y hx hy ihx ihy => exact φ.range.add_mem ihx ihy
    | mul x y hx hy ihx ihy => exact φ.range.mul_mem ihx ihy

  let B := φ.range
  let R := chartLocalRing c
  letI : CommRing B := B.toCommRing
  letI : CommRing C := C.toCommRing
  let aRB : Algebra R B := B.algebra
  let aBC : Algebra B C := B.toAlgebra
  let aRC : Algebra R C := inferInstance
  letI : @IsScalarTower R B C aRB.toSMul aBC.toSMul aRC.toSMul :=
    @IsScalarTower.of_algebraMap_eq R B C R.toCommSemiring B.toCommSemiring C.toSemiring
      aRB aBC aRC (fun _ => rfl)
  let M : Submonoid B :=
    { carrier := {b | ‖(((b : C) : Ω))‖ = 1}
      one_mem' := by simp
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_setOf_eq] at *
        rw [Subalgebra.coe_mul, Subalgebra.coe_mul, norm_mul, ha, hb, one_mul] }
  have hloc : IsLocalization M C := by
    refine ⟨fun y => ?_, fun z => ?_, fun {x y} hxy => ⟨1, ?_⟩⟩
    · exact isUnit_of_norm_eq_one_localizationAtContraction hA1 (algebraMap B C y) y.2
    · obtain ⟨a, ha, s, hs, hs1, hz⟩ := z.2
      refine ⟨(⟨_, hrange a ha⟩, ⟨⟨_, hrange s hs⟩, hs1⟩), Subtype.ext ?_⟩
      have hs0 : s ≠ 0 := fun h => by rw [h, norm_zero] at hs1; exact zero_ne_one hs1
      show (z : Ω) * s = a
      rw [hz, div_mul_cancel₀ _ hs0]
    · have : x = y := Subtype.ext hxy
      rw [this]
  have : Algebra.FormallyUnramified B C := Algebra.FormallyUnramified.of_isLocalization M
  have : Algebra.EssFiniteType B C := Algebra.EssFiniteType.of_isLocalization C M
  have : Algebra.FormallyUnramified (chartLocalRing c) B :=
    Algebra.FormallyUnramified.of_surjective φ.rangeRestrict φ.rangeRestrict_surjective
  have : Algebra.EssFiniteType (chartLocalRing c) B :=
    Algebra.EssFiniteType.of_surjective φ.rangeRestrict φ.rangeRestrict_surjective
  have hU : Algebra.FormallyUnramified (chartLocalRing c) C := Algebra.FormallyUnramified.comp (chartLocalRing c) B C
  have hE : Algebra.EssFiniteType (chartLocalRing c) C := Algebra.EssFiniteType.comp (chartLocalRing c) B C

  have : IsLocalRing C := isLocalRing_of_isDominatedLocalSubring (isDominatedLocalSubring_localizationAtContraction hA1)
  have hinj : Function.Injective (algebraMap (chartLocalRing c) C) := Subalgebra.inclusion_injective _
  have hA0 : ∀ s ∈ chartPolyRing c, ‖s‖ ≤ 1 := fun s hs => hA1 s (chartPolyRing_le_chartResiduePolyRing hc hs)
  have hlh : IsLocalHom (algebraMap (chartLocalRing c) C) :=
    isLocalHom_inclusion_of_isDominatedLocalSubring (chartLocalRing_le_localizationAtContraction hc) (isDominatedLocalSubring_localizationAtContraction hA0) (isDominatedLocalSubring_localizationAtContraction hA1)
  exact hE29 (chartLocalRing c) C hinj hlh hE hU

end Foliation.Curves.Local.Uniformization
