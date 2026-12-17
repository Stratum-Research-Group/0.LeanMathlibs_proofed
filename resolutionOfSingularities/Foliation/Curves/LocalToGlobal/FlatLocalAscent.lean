import Foliation.Curves.GlobalStep.KummerDescentStep
import Foliation.Curves.GlobalStep.KummerLocalFlatness
import Foliation.Curves.Local.Uniformization.DerivationCotangentLinearPart
import Foliation.Curves.LocalToGlobal.KummerTransport

namespace Foliation.Curves.LocalToGlobal
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Statement.CompleteModels IsLocalRing GlobalStep TensorProduct

universe u

set_option linter.style.haveILetI false

section Asc
variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] [IsLocalRing A] [IsLocalRing B]
  [IsLocalHom (algebraMap A B)] [Module.Flat A B]

theorem isRegularLocalRing_of_map_maximalIdeal_eq [hA : IsRegularLocalRing A] [IsNoetherianRing B]
    (hm : (maximalIdeal A).map (algebraMap A B) = maximalIdeal B) : IsRegularLocalRing B := by
  have e := Local.Uniformization.cotangentBaseChangeEquiv (S := A) (R := B) hm
  have hfr : Module.finrank (ResidueField B) (CotangentSpace B) =
      Module.finrank (ResidueField A) (CotangentSpace A) := by
    rw [← e.finrank_eq, Module.finrank_baseChange]
  have hdim : ringKrullDim A ≤ ringKrullDim B := by
    have h := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (maximalIdeal A) (maximalIdeal B)
    rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim, ← IsLocalRing.maximalIdeal_height_eq_ringKrullDim, h]
    exact_mod_cast le_self_add
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  rw [spanFinrank_maximalIdeal_eq_finrank_cotangentSpace, hfr]
  have := (IsRegularLocalRing.iff_finrank_cotangentSpace A).mp hA
  rw [this]; exact hdim

theorem coeffs_mem_maximalIdeal_of_sum_mem_sq_ascend (hm : (maximalIdeal A).map (algebraMap A B) = maximalIdeal B) {r : ℕ} (u : Fin r → A)
    (hu : ∀ i, u i ∈ maximalIdeal A)
    (hcrit : ∀ c : Fin r → A, (∑ i, c i * u i) ∈ maximalIdeal A ^ 2 → ∀ i, c i ∈ maximalIdeal A) :
    ∀ c : Fin r → B, (∑ i, c i * algebraMap A B (u i)) ∈ maximalIdeal B ^ 2 → ∀ i, c i ∈ maximalIdeal B := by
  classical
  intro c hc j
  have hli := linearIndependent_cotangent_of_coeff_mem_maximalIdeal u hu hcrit
  set v : Fin r → CotangentSpace A := fun i => (maximalIdeal A).toCotangent ⟨u i, hu i⟩ with hv
  obtain ⟨f, hf⟩ := LinearMap.exists_extend ((Finsupp.lapply j).comp hli.repr)
  have hfv : ∀ i, f (v i) = if i = j then 1 else 0 := by
    intro i
    have e1 : f (v i) = ((Finsupp.lapply j).comp hli.repr) ⟨v i, Submodule.subset_span ⟨i, rfl⟩⟩ := by
      rw [← hf]; rfl
    rw [e1, LinearMap.comp_apply, hli.repr_eq_single i _ rfl, Finsupp.lapply_apply, Finsupp.single_apply]
  have hub : ∀ i, algebraMap A B (u i) ∈ maximalIdeal B := fun i => Local.Uniformization.algebraMap_mem_maximalIdeal_of_mem (hu i)
  have h0 : ∑ i, residue B (c i) • (maximalIdeal B).toCotangent ⟨algebraMap A B (u i), hub i⟩ = 0 := by
    rw [← toCotangent_sum_smul (fun i => algebraMap A B (u i)) hub c, Ideal.toCotangent_eq_zero]
    have : ((∑ i, c i • (⟨algebraMap A B (u i), hub i⟩ : maximalIdeal B) : maximalIdeal B) : B) =
        ∑ i, c i * algebraMap A B (u i) := by simp [smul_eq_mul]
    rw [this]; exact hc
  set e := Local.Uniformization.cotangentBaseChangeEquiv (S := A) (R := B) hm with he
  have hev : ∀ i, e (1 ⊗ₜ v i) = (maximalIdeal B).toCotangent ⟨algebraMap A B (u i), hub i⟩ := by
    intro i
    show Local.Uniformization.cotangentBaseChangeMap A B (1 ⊗ₜ v i) = _
    rw [Local.Uniformization.cotangentBaseChangeMap_tmul, _root_.one_smul, Local.Uniformization.cotangentSpaceMap_toCotangent]
  have h1 : ∑ i, residue B (c i) • ((1 : ResidueField B) ⊗ₜ[ResidueField A] v i) = 0 := by
    apply e.injective
    rw [map_sum, map_zero]
    simp_rw [map_smul, hev]
    exact h0
  let g : ResidueField B ⊗[ResidueField A] CotangentSpace A →ₗ[ResidueField B] ResidueField B :=
    (TensorProduct.AlgebraTensorModule.rid (ResidueField A) (ResidueField B) (ResidueField B)).toLinearMap ∘ₗ
      f.baseChange (ResidueField B)
  have hg : ∀ i, g ((1 : ResidueField B) ⊗ₜ[ResidueField A] v i) =
      algebraMap (ResidueField A) (ResidueField B) (if i = j then 1 else 0) := by
    intro i
    simp only [g, LinearMap.comp_apply, LinearMap.baseChange_tmul, LinearEquiv.coe_coe,
      TensorProduct.AlgebraTensorModule.rid_tmul, hfv, _root_.Algebra.smul_def, mul_one]
  have h2 := congrArg g h1
  rw [map_sum, map_zero] at h2
  simp_rw [map_smul, hg, apply_ite (algebraMap (ResidueField A) (ResidueField B)), _root_.map_one, map_zero,
    smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h2
  exact (residue_eq_zero_iff _).1 h2

end Asc

section GoodAsc
variable {k F L : Type u} [Field k] [CharZero k] [Field F] [Field L] [Algebra k F] [Algebra k L]
  (ι : F →ₐ[k] L) (A : Subalgebra k F) (B : Subalgebra k L) (φ : A →+* B) (hφ : ∀ a : A, (φ a : L) = ι a)
include hφ

theorem isLogCanonicalAt_of_flat_local_map [IsLocalRing A] [IsLocalRing B] [IsLocalHom φ]
    (hfl : letI := φ.toAlgebra; Module.Flat A B)
    (hm : (maximalIdeal A).map φ = maximalIdeal B)
    (halg : letI := φ.toAlgebra; Algebra.IsAlgebraic (ResidueField A) (ResidueField B))
    (θF : Derivation k F F) (θL : Derivation k L L) (hθ : ∀ x, θL (ι x) = ι (θF x))
    (hA : ∀ x ∈ A, θF x ∈ A) (hB : ∀ x ∈ B, θL x ∈ B) (hg : IsLogCanonicalAt k A θF) : IsLogCanonicalAt k B θL := by
  letI := φ.toAlgebra
  haveI : IsLocalHom (algebraMap A B) := ‹IsLocalHom φ›
  rw [isLogCanonicalAt_iff_isGood_restrictDerivationToSubalgebra B θL hB]
  rw [isLogCanonicalAt_iff_isGood_restrictDerivationToSubalgebra A θF hA] at hg
  refine (isGood_iff_of_flat_unramified hm halg (restrictDerivationToSubalgebra B θL hB)
    (restrictDerivationToSubalgebra A θF hA) (fun s => ?_)).1 hg
  apply Subtype.ext
  show θL ((φ s : B) : L) = ((φ (restrictDerivationToSubalgebra A θF hA s) : B) : L)
  rw [hφ, hφ, restrictDerivationToSubalgebra_apply, hθ]

end GoodAsc

section Loc
attribute [local instance] isScalarTower_subalgebra

variable {k K E : Type u} [Field k] [CharZero k] [Field K] [Algebra k K] [Field E] [Algebra K E] [Algebra k E]
  [IsScalarTower k K E] [FiniteDimensional K E] (y : Subalgebra k K) [IsLocalRing y] [IsNoetherianRing y]
  [IsIntegrallyClosed y] [IsFractionRing y K]

theorem isNoetherianRing_localizationAt_integralClosureSubalgebra (M : Ideal (integralClosureSubalgebra y E)) [hMp : M.IsPrime] : IsNoetherianRing (Desingularization.LogRegularModels.localizationAt (integralClosureSubalgebra y E) M) := by
  have := perfectBaseField_of_charZero' k
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have hBase := ChartProperties.subalgebraSpectrumProperties k
  have hle : integralClosureSubalgebra y E ≤ Desingularization.LogRegularModels.localizationAt (integralClosureSubalgebra y E) M := fun x hx => mem_localizationAt_of_mem _ _ hx
  obtain ⟨p, hp, hpU, hAp, hlocA⟩ := hBase.atPrime hle ⟨M, hMp, rfl⟩
  letI iA : Algebra (integralClosureSubalgebra y E) (Desingularization.LogRegularModels.localizationAt (integralClosureSubalgebra y E) M) := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  haveI := hlocA
  haveI : FiniteDimensional K (⊤ : IntermediateField K E) :=
    IntermediateField.topEquiv.symm.toLinearEquiv.finiteDimensional
  have hfin := Algebra.integralClosureFiniteCharZero y K E ⊤
  haveI : IsNoetherianRing (Algebra.integralClosureIn y (⊤ : IntermediateField K E)) := IsNoetherianRing.of_finite y _
  let eqv : integralClosureSubalgebra y E ≃+* Algebra.integralClosureIn y (⊤ : IntermediateField K E) :=
    { toFun := fun x => ⟨x, Algebra.mem_integralClosureIn.2 ⟨(mem_integralClosureSubalgebra y E).1 x.2, IntermediateField.mem_top⟩⟩
      invFun := fun z => ⟨z, (mem_integralClosureSubalgebra y E).2 (Algebra.mem_integralClosureIn.1 z.2).1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  haveI hOno : IsNoetherianRing (integralClosureSubalgebra y E) := isNoetherianRing_of_ringEquiv _ eqv.symm
  exact IsLocalization.isNoetherianRing p.primeCompl _ hOno

theorem mem_localizationAt_integralClosureSubalgebra_of_isIntegral (M : Ideal (integralClosureSubalgebra y E)) [hMp : M.IsPrime] :
    ∀ x : E, IsIntegral (Desingularization.LogRegularModels.localizationAt (integralClosureSubalgebra y E) M) x → x ∈ Desingularization.LogRegularModels.localizationAt (integralClosureSubalgebra y E) M := by
  have := perfectBaseField_of_charZero' k
  have hBase := ChartProperties.subalgebraSpectrumProperties k
  have hle : integralClosureSubalgebra y E ≤ Desingularization.LogRegularModels.localizationAt (integralClosureSubalgebra y E) M := fun x hx => mem_localizationAt_of_mem _ _ hx
  obtain ⟨p, hp, hpU, hAp, hlocA⟩ := hBase.atPrime hle ⟨M, hMp, rfl⟩
  letI iA : Algebra (integralClosureSubalgebra y E) (Desingularization.LogRegularModels.localizationAt (integralClosureSubalgebra y E) M) := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  haveI := hlocA
  letI iy : Algebra y (integralClosureSubalgebra y E) := (baseToIntegralClosure y (integralClosureSubalgebra y E) (coe_integralClosureSubalgebra y E)).toAlgebra
  haveI := algebra_isIntegral_baseToIntegralClosure y (integralClosureSubalgebra y E) (coe_integralClosureSubalgebra y E)
  haveI : IsScalarTower y (integralClosureSubalgebra y E) E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower (integralClosureSubalgebra y E) (Desingularization.LogRegularModels.localizationAt (integralClosureSubalgebra y E) M) E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  intro x hx
  obtain ⟨⟨c, hc⟩, hcx⟩ := IsIntegral.exists_multiple_integral_of_isLocalization p.primeCompl x hx
  rw [Submonoid.mk_smul, _root_.Algebra.smul_def] at hcx
  have hcx' : IsIntegral y ((c : E) * x) := isIntegral_trans _ hcx
  have hmem : (c : E) * x ∈ integralClosureSubalgebra y E := (mem_integralClosureSubalgebra y E).2 hcx'
  have hcU : IsUnitIn (Desingularization.LogRegularModels.localizationAt _ M) (c : E) := by
    by_contra h; exact hc ((hpU c).2 h)
  have : x = ((c : E) * x) * (c : E)⁻¹ := by field_simp [hcU.2.1]
  rw [this]; exact mul_mem (mem_localizationAt_of_mem _ _ hmem) hcU.2.2

end Loc

end Foliation.Curves.LocalToGlobal
