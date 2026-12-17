import Mathlib
import Foliation.AllRanks.Global.Stages.ChartInclusionNormalization

noncomputable section

namespace Foliation.AllRanks.Global.Stages

universe u

open Statement.RationalCharts Compat.Torification Resolution Stages

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 2000000 in
theorem ChartLocalization.exists_aut_map_eq_of_liesOver_integralClosureIn {k E : Type u} [Field k] [Field E] [Algebra k E] (K : IntermediateField k E)
    (A : Subalgebra k K) [IsIntegrallyClosed A] [IsFractionRing A K]
    (L : IntermediateField K E) [FiniteDimensional K L] [IsGalois K L] [Normal K E]
    (P1 P2 : Ideal (integralClosureIn K A (L.restrictScalars k))) [P1.IsPrime] [P2.IsPrime]
    (hunder : ∀ a : A, (⟨((a : K) : E), ⟨isIntegral_algebraMap (x := (⟨K.val a, ⟨a, a.2, rfl⟩⟩ : Statement.mapToExtension K A)),
      (L.algebraMap_mem (a : K) : ((a : K) : E) ∈ L)⟩⟩ : integralClosureIn K A (L.restrictScalars k)) ∈ P1 ↔
      (⟨((a : K) : E), ⟨isIntegral_algebraMap (x := (⟨K.val a, ⟨a, a.2, rfl⟩⟩ : Statement.mapToExtension K A)),
      (L.algebraMap_mem (a : K) : ((a : K) : E) ∈ L)⟩⟩ : integralClosureIn K A (L.restrictScalars k)) ∈ P2) :
    ∃ σ : E ≃ₐ[K] E, ∀ x : integralClosureIn K A (L.restrictScalars k), x ∈ P1 ↔ σ (x : E) ∈ idealSet P2 := by
  classical
  haveI : IsScalarTower A K E := inferInstance
  haveI : IsScalarTower A K L := inferInstance
  haveI : IsScalarTower A L E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hRE : ∀ r : A, algebraMap A E r = ((r : K) : E) := fun _ => rfl
  haveI := isInvariant_integralClosure_galois (R := A) (K := K) (N := L)
  have hψmem : ∀ y : integralClosure A L, ((y : L) : E) ∈ integralClosureIn K A (L.restrictScalars k) := by
    intro y
    refine ⟨?_, (y : L).2⟩
    have h1 : IsIntegral A ((y : L) : E) := (y.2 : IsIntegral A (y : L)).map (L.val.restrictScalars A)
    letI : Algebra A (Statement.mapToExtension K A) :=
      ({ toFun := fun r => ⟨K.val r, ⟨r, r.2, rfl⟩⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
         map_zero' := rfl, map_add' := fun _ _ => rfl } : A →+* Statement.mapToExtension K A).toAlgebra
    haveI : IsScalarTower A (Statement.mapToExtension K A) E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    exact h1.tower_top
  let ψ : integralClosure A L →+* integralClosureIn K A (L.restrictScalars k) :=
    { toFun := fun y => ⟨((y : L) : E), hψmem y⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hψs : ∀ x : integralClosureIn K A (L.restrictScalars k), ∃ y, ψ y = x := by
    intro x
    have hxL : (x : E) ∈ L := x.2.2
    have h1 : IsIntegral A (x : E) := isIntegral_of_isIntegral_toE K A hRE x.2.1
    have h2 : IsIntegral A (⟨x, hxL⟩ : L) :=
      (isIntegral_algHom_iff (L.val.restrictScalars A) Subtype.val_injective).1 h1
    exact ⟨⟨⟨x, hxL⟩, h2⟩, rfl⟩
  let Q1 := P1.comap ψ
  let Q2 := P2.comap ψ
  haveI : Q1.IsPrime := Ideal.comap_isPrime _ _
  haveI : Q2.IsPrime := Ideal.comap_isPrime _ _
  have hQ : Q1.under A = Q2.under A := by
    ext a
    show ψ (algebraMap A _ a) ∈ P1 ↔ ψ (algebraMap A _ a) ∈ P2
    exact hunder a
  obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq A (integralClosure A L) (L ≃ₐ[K] L) Q1 Q2 hQ
  refine ⟨g.liftNormal E, fun x => ?_⟩
  obtain ⟨y, rfl⟩ := hψs x
  have e1 : (g.liftNormal E) ((ψ y : integralClosureIn K A (L.restrictScalars k)) : E) = ((ψ (g • y) : integralClosureIn K A (L.restrictScalars k)) : E) :=
    AlgEquiv.liftNormal_commutes g E (y : L)
  rw [e1]
  constructor
  · intro h
    have h1 : y ∈ Q1 := h
    have h2 : g • y ∈ Q2 := by rw [hg]; exact Ideal.smul_mem_pointwise_smul_iff.2 h1
    exact ⟨_, h2, rfl⟩
  · rintro ⟨z, hz, hze⟩
    have hz' : z = ψ (g • y) := Subtype.ext hze
    rw [hz'] at hz
    have h2 : g • y ∈ Q2 := hz
    rw [hg, Ideal.smul_mem_pointwise_smul_iff] at h2
    exact h2

end Foliation.AllRanks.Global.Stages
