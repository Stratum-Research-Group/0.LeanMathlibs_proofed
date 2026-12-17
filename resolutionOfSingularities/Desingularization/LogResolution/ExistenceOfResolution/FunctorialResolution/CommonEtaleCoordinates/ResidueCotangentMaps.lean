import Mathlib
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CommonEtaleCoordinates.ResidueCotangentMaps
open TensorProduct

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CommonEtaleCoordinates.span_one_tmul_eq_top_of_span_eq_top {R k M ι : Type*} [CommRing R] [Field k] [Algebra R k] [AddCommGroup M]
    [Module R M] (v : ι → M) (hv : Submodule.span R (Set.range v) = ⊤) :
    Submodule.span k (Set.range fun i => (1 : k) ⊗ₜ[R] v i) = ⊤ := by
  rw [eq_top_iff]
  intro x hx
  clear hx
  induction x using TensorProduct.induction_on with
  | zero => exact Submodule.zero_mem _
  | tmul c m =>
    have h1 : (1 : k) ⊗ₜ[R] m ∈ Submodule.span k (Set.range fun i => (1 : k) ⊗ₜ[R] v i) := by
      have hm : m ∈ Submodule.span R (Set.range v) := hv ▸ Submodule.mem_top
      induction hm using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨i, rfl⟩ := hy
        exact Submodule.subset_span ⟨i, rfl⟩
      | zero => simp
      | add y z _ _ hy hz => rw [tmul_add]; exact add_mem hy hz
      | smul r y _ hy =>
        rw [tmul_smul, ← algebraMap_smul k r]
        exact Submodule.smul_mem _ _ hy
    have : c ⊗ₜ[R] m = c • ((1 : k) ⊗ₜ[R] m) := by rw [smul_tmul', smul_eq_mul, mul_one]
    rw [this]
    exact Submodule.smul_mem _ _ h1
  | add x y hx hy => exact add_mem hx hy

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] (q : Ideal B) [q.IsPrime]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CommonEtaleCoordinates.residueCotangentMap : IsLocalRing.ResidueField (Localization.AtPrime q) ⊗[Localization.AtPrime q]
      Ω[Localization.AtPrime q⁄ℤ] →ₗ[IsLocalRing.ResidueField (Localization.AtPrime q)]
    IsLocalRing.ResidueField (Localization.AtPrime q) ⊗[Localization.AtPrime q]
      Ω[Localization.AtPrime q⁄A] :=
  (KaehlerDifferential.map ℤ A (Localization.AtPrime q) (Localization.AtPrime q)).baseChange _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CommonEtaleCoordinates.residueCotangentMap_surjective : Function.Surjective (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CommonEtaleCoordinates.residueCotangentMap (A := A) q) :=
  LinearMap.lTensor_surjective _ (KaehlerDifferential.map_surjective ℤ A _)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CommonEtaleCoordinates.residueCotangentMap_tmul_D (x : Localization.AtPrime q) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CommonEtaleCoordinates.residueCotangentMap (A := A) q ((1 : IsLocalRing.ResidueField (Localization.AtPrime q)) ⊗ₜ
      KaehlerDifferential.D ℤ _ x) = 1 ⊗ₜ KaehlerDifferential.D A _ x := by
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CommonEtaleCoordinates.residueCotangentMap, KaehlerDifferential.map_D]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CommonEtaleCoordinates.baseChange_mapBaseChange_injective [Algebra.FormallySmooth A B] :
    Function.Injective ((KaehlerDifferential.mapBaseChange ℤ A (Localization.AtPrime q)).baseChange
      (IsLocalRing.ResidueField (Localization.AtPrime q))) := by
  let R := Localization.AtPrime q
  let f := KaehlerDifferential.mapBaseChange ℤ A R
  let g := KaehlerDifferential.map ℤ A R R
  have hex : Function.Exact f g := KaehlerDifferential.exact_mapBaseChange_map ℤ A R
  have hf : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨z, rfl⟩ := (Algebra.H1Cotangent.exact_δ_mapBaseChange ℤ A R x).mp hx
    rw [Subsingleton.elim z 0, map_zero]
  have hg : Function.Surjective g := KaehlerDifferential.map_surjective ℤ A R
  obtain ⟨l, hl⟩ := Module.projective_lifting_property g LinearMap.id hg
  have h01 : (Function.Injective f ∧ ∃ l, g ∘ₗ l = LinearMap.id) →
      (Function.Surjective g ∧ ∃ l, l ∘ₗ f = LinearMap.id) := (hex.split_tfae'.out 1 2).mp
  obtain ⟨-, r, hr⟩ := h01 ⟨hf, l, hl⟩
  have hid : (r.baseChange (IsLocalRing.ResidueField R)).comp (f.baseChange _) = LinearMap.id := by
    rw [← LinearMap.baseChange_comp, hr, LinearMap.baseChange_id]
  intro x y hxy
  have := congrArg (r.baseChange (IsLocalRing.ResidueField R)) hxy
  rwa [← LinearMap.comp_apply, ← LinearMap.comp_apply, hid, LinearMap.id_apply,
    LinearMap.id_apply] at this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CommonEtaleCoordinates.finrank_ker_residueCotangentMap [Algebra.FormallySmooth A B] (p : Ideal A) [p.IsPrime]
    (hp : p = q.comap (algebraMap A B)) :
    Module.finrank (IsLocalRing.ResidueField (Localization.AtPrime q)) (LinearMap.ker (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CommonEtaleCoordinates.residueCotangentMap (A := A) q)) =
      Module.finrank p.ResidueField (p.ResidueField ⊗[A] Ω[A⁄ℤ]) := by
  let R := Localization.AtPrime q
  let k := IsLocalRing.ResidueField R
  let f := KaehlerDifferential.mapBaseChange ℤ A R
  let g := KaehlerDifferential.map ℤ A R R
  have hex : Function.Exact f g := KaehlerDifferential.exact_mapBaseChange_map ℤ A R
  have hg : Function.Surjective g := KaehlerDifferential.map_surjective ℤ A R
  have hex' : Function.Exact (f.baseChange k) (g.baseChange k) := by
    rw [LinearMap.baseChange_eq_ltensor, LinearMap.baseChange_eq_ltensor]
    exact lTensor_exact k hex hg
  have hker : LinearMap.ker (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CommonEtaleCoordinates.residueCotangentMap (A := A) q) = LinearMap.range (f.baseChange k) :=
    LinearMap.exact_iff.mp hex'
  rw [hker, LinearMap.finrank_range_of_inj (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CommonEtaleCoordinates.baseChange_mapBaseChange_injective q)]
  rw [(AlgebraTensorModule.cancelBaseChange A R k k Ω[A⁄ℤ]).finrank_eq]
  let : Algebra p.ResidueField k := (Ideal.ResidueField.map p q (algebraMap A B) hp).toAlgebra
  have : IsScalarTower A p.ResidueField k := IsScalarTower.of_algebraMap_eq (fun x => by
    rw [RingHom.algebraMap_toAlgebra, Ideal.ResidueField.map_algebraMap,
      ← IsScalarTower.algebraMap_apply A B k])
  rw [(AlgebraTensorModule.cancelBaseChange A p.ResidueField k k Ω[A⁄ℤ]).symm.finrank_eq,
    Module.finrank_baseChange]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CommonEtaleCoordinates.ResidueCotangentMaps
