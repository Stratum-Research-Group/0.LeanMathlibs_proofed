import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.QuotSMulTopProjectiveDimension
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.UniqueFactorizationRegularLocal.AuslanderBuchsbaum.SerreRegularityCriterion

universe u

open CategoryTheory IsLocalRing Pointwise

variable {R : Type u} [CommRing R] [IsLocalRing R] (x : R)

lemma mk_mem_maximalIdeal [IsLocalRing (R ⧸ Ideal.span {x})] (hxm : x ∈ maximalIdeal R) {a : R}
    (ha : a ∈ maximalIdeal R) :
    Ideal.Quotient.mk (Ideal.span {x}) a ∈ maximalIdeal (R ⧸ Ideal.span {x}) := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  rintro ⟨u, hu⟩
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (↑u⁻¹ : R ⧸ Ideal.span {x})
  have h1 : Ideal.Quotient.mk (Ideal.span {x}) (a * b - 1) = 0 := by
    rw [map_sub, map_mul, map_one, hb, ← hu, Units.mul_inv, sub_self]
  have h2 : a * b - 1 ∈ maximalIdeal R := by
    have := (Ideal.Quotient.eq_zero_iff_mem).mp h1
    exact (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hxm)) this
  have h3 : (1 : R) ∈ maximalIdeal R := by
    have := Ideal.sub_mem _ (Ideal.mul_mem_right b _ ha) h2
    simpa using this
  exact (maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).mpr h3)

lemma mem_maximalIdeal_of_mk_mem_maximalIdeal [IsLocalRing (R ⧸ Ideal.span {x})] {a : R}
    (ha : Ideal.Quotient.mk (Ideal.span {x}) a ∈ maximalIdeal (R ⧸ Ideal.span {x})) :
    a ∈ maximalIdeal R := by
  by_contra h
  rw [IsLocalRing.notMem_maximalIdeal] at h
  exact (IsLocalRing.mem_maximalIdeal _).mp ha (h.map _)

noncomputable def residueFieldMap [IsLocalRing (R ⧸ Ideal.span {x})] (hxm : x ∈ maximalIdeal R) :
    ResidueField R →+* ResidueField (R ⧸ Ideal.span {x}) :=
  Ideal.Quotient.lift (maximalIdeal R)
    ((residue (R ⧸ Ideal.span {x})).comp (Ideal.Quotient.mk _)) fun a ha => by
      rw [RingHom.comp_apply, residue_eq_zero_iff]
      exact mk_mem_maximalIdeal x hxm ha

noncomputable def residueFieldLinearMap [IsLocalRing (R ⧸ Ideal.span {x})] (hxm : x ∈ maximalIdeal R) :
    ResidueField R →ₗ[R] ResidueField (R ⧸ Ideal.span {x}) where
  toFun := residueFieldMap x hxm
  map_add' := map_add _
  map_smul' r a := by
    rw [Algebra.smul_def, map_mul, RingHom.id_apply, Algebra.smul_def]
    congr 1

theorem nonempty_retract_residueField_quotSMulTop_maximalIdeal [IsLocalRing (R ⧸ Ideal.span {x})] (hxm : x ∈ maximalIdeal R)
    (hx2 : x ∉ maximalIdeal R ^ 2) :
    Nonempty (Retract (ModuleCat.of (R ⧸ Ideal.span {x}) (ResidueField (R ⧸ Ideal.span {x})))
      (ModuleCat.of (R ⧸ Ideal.span {x}) (QuotSMulTop x (maximalIdeal R)))) := by
  classical
  let S := R ⧸ Ideal.span {x}
  let ξ : maximalIdeal R := ⟨x, hxm⟩
  let q0 : QuotSMulTop x (maximalIdeal R) := Submodule.Quotient.mk ξ
  let iS : S →ₗ[S] QuotSMulTop x (maximalIdeal R) := LinearMap.toSpanSingleton S _ q0
  have hkill : ∀ r : R, r ∈ maximalIdeal R →
      (Submodule.Quotient.mk (r • ξ) : QuotSMulTop x (maximalIdeal R)) = 0 := by
    intro r hr
    rw [Submodule.Quotient.mk_eq_zero]
    have : r • ξ = x • (⟨r, hr⟩ : maximalIdeal R) := Subtype.ext (by simp [ξ, mul_comm])
    rw [this]
    exact Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top
  have hi : maximalIdeal S ≤ LinearMap.ker iS := by
    intro s hs
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective s
    have hr := mem_maximalIdeal_of_mk_mem_maximalIdeal x hs
    rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
    show algebraMap R S r • q0 = 0
    rw [algebraMap_smul]
    exact hkill r hr
  let i : ResidueField S →ₗ[S] QuotSMulTop x (maximalIdeal R) := (maximalIdeal S).liftQ iS hi
  let v : CotangentSpace R := (maximalIdeal R).toCotangent ξ
  have hv : v ≠ 0 := by
    rw [Ne, Ideal.toCotangent_eq_zero]
    exact hx2
  obtain ⟨f, hf⟩ : ∃ f : Module.Dual (ResidueField R) (CotangentSpace R), f v ≠ 0 := by
    by_contra h
    push Not at h
    exact hv ((Module.forall_dual_apply_eq_zero_iff (ResidueField R) v).mp h)
  let φ : Module.Dual (ResidueField R) (CotangentSpace R) := (f v)⁻¹ • f
  have hφ : φ v = 1 := by
    simp only [φ, LinearMap.smul_apply, smul_eq_mul]
    exact inv_mul_cancel₀ hf
  let ψ : maximalIdeal R →ₗ[R] ResidueField S :=
    residueFieldLinearMap x hxm ∘ₗ (φ.restrictScalars R) ∘ₗ (maximalIdeal R).toCotangent
  have hψ : x • (⊤ : Submodule R (maximalIdeal R)) ≤ LinearMap.ker ψ := by
    intro y hy
    obtain ⟨z, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hy
    rw [LinearMap.mem_ker, map_smul, Algebra.smul_def]
    have : algebraMap R (ResidueField S) x = 0 := by
      rw [IsScalarTower.algebraMap_apply R S]
      have : algebraMap R S x = 0 :=
        (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.mem_span_singleton_self x)
      rw [this, map_zero]
    rw [this, zero_mul]
  let ρ : QuotSMulTop x (maximalIdeal R) →ₗ[S] ResidueField S :=
    linearMapOfSurjectiveAlgebraMap (algebraMap_quotient_span_surjective x) ((x • (⊤ : Submodule R (maximalIdeal R))).liftQ ψ hψ)
  have hψξ : ψ ξ = 1 := by
    show residueFieldMap x hxm (φ v) = 1
    rw [hφ, map_one]
  have hret : ∀ t, ρ (i t) = t := by
    intro t
    obtain ⟨s, rfl⟩ := Submodule.Quotient.mk_surjective _ t
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective s
    show ρ (iS (Ideal.Quotient.mk _ r)) = _
    rw [LinearMap.toSpanSingleton_apply]
    show ρ (algebraMap R S r • q0) = _
    rw [algebraMap_smul]
    show ((x • (⊤ : Submodule R (maximalIdeal R))).liftQ ψ hψ) (r • q0) = _
    rw [map_smul]
    show r • ψ ξ = _
    rw [hψξ, Algebra.smul_def, mul_one, IsScalarTower.algebraMap_apply R S]
    rfl
  exact ⟨⟨ModuleCat.ofHom i, ModuleCat.ofHom ρ, ModuleCat.hom_ext (LinearMap.ext hret)⟩⟩

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.UniqueFactorizationRegularLocal.AuslanderBuchsbaum.SerreRegularityCriterion
