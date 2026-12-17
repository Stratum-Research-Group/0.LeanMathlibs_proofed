import Mathlib
import Foliation.AllRanks.Global.Assembly.DerivationNotionComparison
import Foliation.AllRanks.Local.GoodLocus.StronglyGoodTransport
import Foliation.CodimOne.PowerSeries.TranscendenceBasisDualDerivations

universe u

namespace Foliation.AllRanks.Global.Assembly

open Statement.RationalCharts Local.GoodLocus

section Transport

variable {k O O' : Type u} [Field k] [CommRing O] [Algebra k O] [IsLocalRing O] [CommRing O'] [Algebra k O']
  [IsLocalRing O']

theorem free_finite_of_conj_derivations (φ : O ≃ₐ[k] O') {TT : Submodule O (Derivation k O O)}
    {TT' : Submodule O' (Derivation k O' O')} (hT : ∀ δ ∈ TT, conjDerivation φ δ ∈ TT')
    (hT' : ∀ δ ∈ TT', conjDerivation φ.symm δ ∈ TT) :
    (Module.Free O TT → Module.Free O' TT') ∧ (Module.Finite O TT → Module.Finite O' TT') := by
  let σ : O →+* O' := φ.toRingEquiv.toRingHom
  let σ' : O' →+* O := φ.symm.toRingEquiv.toRingHom
  have i1 : RingHomInvPair σ σ' := ⟨by ext x; simp [σ, σ'], by ext x; simp [σ, σ']⟩
  have i2 : RingHomInvPair σ' σ := ⟨by ext x; simp [σ, σ'], by ext x; simp [σ, σ']⟩
  let e : TT ≃ₛₗ[σ] TT' :=
    { toFun := fun δ => ⟨conjDerivation φ δ, hT _ δ.2⟩
      invFun := fun δ => ⟨conjDerivation φ.symm δ, hT' _ δ.2⟩
      map_add' := fun a b => Subtype.ext (conjDerivation_add φ a b)
      map_smul' := fun c a => Subtype.ext (conjDerivation_smul φ c a)
      left_inv := fun a => Subtype.ext (conjDerivation_symm_conjDerivation φ a)
      right_inv := fun a => Subtype.ext (by
        have h := conjDerivation_symm_conjDerivation φ.symm (a : Derivation k O' O')
        rw [AlgEquiv.symm_symm] at h
        exact h) }
  refine ⟨fun hf => Module.Free.of_equiv e, fun hf => ?_⟩
  rw [Module.finite_def] at hf ⊢
  have h := hf.map (e : TT →ₛₗ[σ] TT')
  rw [Submodule.map_top, LinearMap.range_eq_top.mpr e.surjective] at h
  exact h

end Transport

section GK

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

noncomputable def subalgebraEquivToE (K : IntermediateField k E) (R : Subalgebra k K) : R ≃ₐ[k] Statement.mapToExtension K R :=
  Subalgebra.equivMapOfInjective R K.val K.val.injective

theorem subalgebraEquivToE_coe (K : IntermediateField k E) (R : Subalgebra k K) (r : R) :
    ((subalgebraEquivToE K R r : Statement.mapToExtension K R) : E) = ((r : K) : E) := rfl

theorem subalgebraEquivToE_symm_coe (K : IntermediateField k E) (R : Subalgebra k K) (s : Statement.mapToExtension K R) :
    ((((subalgebraEquivToE K R).symm s : R) : K) : E) = (s : E) := by
  conv_rhs => rw [← (subalgebraEquivToE K R).apply_symm_apply s]
  exact (subalgebraEquivToE_coe K R _).symm

theorem exists_linear_retraction_subfield (K : IntermediateField k E) : ∃ π : E →ₗ[K] K, ∀ c : K, π (c : E) = c := by
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap K E)
    (LinearMap.ker_eq_bot.mpr (algebraMap K E).injective)
  exact ⟨g, fun c => by simpa using LinearMap.congr_fun hg c⟩

theorem functional_comp_mem_of_mem_extendedFoliation (K : IntermediateField k E) (F : Submodule K (Derivation k K K))
    {θ : Derivation k E E} (hθ : θ ∈ extendedFoliation K F) :
    ∀ ψ : E →ₗ[K] K, ∃ D ∈ F, ∀ a : K, ψ (θ (a : E)) = D a := by
  induction hθ using Submodule.span_induction with
  | mem θ h =>
    obtain ⟨D, hD, hθD⟩ := h
    intro ψ
    refine ⟨ψ 1 • D, F.smul_mem _ hD, fun a => ?_⟩
    have h1 : ((D a : K) : E) = (D a) • (1 : E) := by rw [Algebra.smul_def, mul_one]; rfl
    rw [hθD a, h1, LinearMap.map_smul, smul_eq_mul, Derivation.smul_apply, smul_eq_mul, mul_comm]
  | zero => intro ψ; exact ⟨0, F.zero_mem, fun a => by simp⟩
  | add θ η _ _ h1 h2 =>
    intro ψ
    obtain ⟨D1, hD1, e1⟩ := h1 ψ
    obtain ⟨D2, hD2, e2⟩ := h2 ψ
    exact ⟨D1 + D2, F.add_mem hD1 hD2, fun a => by simp [e1, e2]⟩
  | smul e θ _ h =>
    intro ψ
    obtain ⟨D, hD, e1⟩ := h (ψ ∘ₗ LinearMap.mulLeft K e)
    exact ⟨D, hD, fun a => by rw [← e1 a]; simp [Derivation.smul_apply]⟩

theorem exists_derivation_extension_algebraic [CharZero k] (K : IntermediateField k E) (hK : Algebra.IsAlgebraic K E)
    (D : Derivation k K K) : ∃ θ : Derivation k E E, ∀ a : K, θ (a : E) = ((D a : K) : E) := by
  have := hK
  obtain ⟨θ, hθ⟩ := CodimOne.PowerSeries.exists_derivation_extend_of_isAlgebraic K ((Algebra.linearMap K E).compDer D)
  exact ⟨θ, fun a => hθ a⟩

theorem conj_subringTangent_mem_logTangent [CharZero k] (K : IntermediateField k E) (hK : Algebra.IsAlgebraic K E)
    (F : Submodule K (Derivation k K K)) (R : Subalgebra k K) [IsLocalRing R] [IsLocalRing (Statement.mapToExtension K R)]
    {V : Derivation k R R} (hV : V ∈ foliationTangentSubmodule F R) :
    conjDerivation (subalgebraEquivToE K R) V ∈ logFoliationOn K F (Statement.mapToExtension K R) (Fin.elim0 : Fin 0 → Statement.mapToExtension K R) := by
  obtain ⟨D, hD, hVD⟩ := hV
  obtain ⟨θ, hθ⟩ := exists_derivation_extension_algebraic K hK D
  refine Submodule.mem_inf.mpr ⟨fun i => Fin.elim0 i, θ, Submodule.subset_span ⟨D, hD, hθ⟩, fun s => ?_⟩
  rw [conjDerivation_apply, subalgebraEquivToE_coe, hVD, ← subalgebraEquivToE_symm_coe K R s]
  exact hθ _

theorem conj_logTangent_mem_subringTangent (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (R : Subalgebra k K)
    [IsLocalRing R] [IsLocalRing (Statement.mapToExtension K R)] {W : Derivation k (Statement.mapToExtension K R) (Statement.mapToExtension K R)}
    (hW : W ∈ logFoliationOn K F (Statement.mapToExtension K R) (Fin.elim0 : Fin 0 → Statement.mapToExtension K R)) :
    conjDerivation (subalgebraEquivToE K R).symm W ∈ foliationTangentSubmodule F R := by
  obtain ⟨-, θ, hθ, hθW⟩ := Submodule.mem_inf.mp hW
  obtain ⟨π, hπ⟩ := exists_linear_retraction_subfield K
  obtain ⟨D, hD, hψ⟩ := functional_comp_mem_of_mem_extendedFoliation K F hθ π
  refine ⟨D, hD, fun a => ?_⟩
  rw [← hψ]
  have h1 := hθW (subalgebraEquivToE K R a)
  rw [subalgebraEquivToE_coe] at h1
  rw [h1, conjDerivation_apply, AlgEquiv.symm_symm, ← subalgebraEquivToE_symm_coe K R (W (subalgebraEquivToE K R a)), hπ]

end GK

theorem isFreeSGTangentAtIffIsFreeStronglyGoodAt : IsFreeSGTangentAtIffIsFreeStronglyGoodAt.{u} := by
  intro k E _ _ _ _ K hK F R
  constructor
  · rintro ⟨hloc, hfree, hfin, hsg⟩
    have := hloc
    have : IsLocalRing (Statement.mapToExtension K R) :=
      IsLocalRing.of_surjective' (subalgebraEquivToE K R).toRingEquiv.toRingHom (subalgebraEquivToE K R).surjective
    have hT : ∀ δ ∈ foliationTangentSubmodule F R, conjDerivation (subalgebraEquivToE K R) δ ∈ logFoliationOn K F (Statement.mapToExtension K R) (Fin.elim0 : Fin 0 → Statement.mapToExtension K R) :=
      fun δ h => conj_subringTangent_mem_logTangent K hK F R h
    have hT' : ∀ δ ∈ logFoliationOn K F (Statement.mapToExtension K R) (Fin.elim0 : Fin 0 → Statement.mapToExtension K R),
        conjDerivation (subalgebraEquivToE K R).symm δ ∈ foliationTangentSubmodule F R :=
      fun δ h => conj_logTangent_mem_subringTangent K F R h
    obtain ⟨h1, h2⟩ := free_finite_of_conj_derivations (subalgebraEquivToE K R) hT hT'
    exact ⟨inferInstance, h1 hfree, h2 hfin, isStronglyGood_map_algEquiv (subalgebraEquivToE K R) hT hT' hsg⟩
  · rintro ⟨hloc, hfree, hfin, hsg⟩
    have := hloc
    have : IsLocalRing R :=
      IsLocalRing.of_surjective' (subalgebraEquivToE K R).symm.toRingEquiv.toRingHom (subalgebraEquivToE K R).symm.surjective
    have hT : ∀ δ ∈ logFoliationOn K F (Statement.mapToExtension K R) (Fin.elim0 : Fin 0 → Statement.mapToExtension K R),
        conjDerivation (subalgebraEquivToE K R).symm δ ∈ foliationTangentSubmodule F R :=
      fun δ h => conj_logTangent_mem_subringTangent K F R h
    have hT' : ∀ δ ∈ foliationTangentSubmodule F R, conjDerivation (subalgebraEquivToE K R).symm.symm δ ∈ logFoliationOn K F (Statement.mapToExtension K R) (Fin.elim0 : Fin 0 → Statement.mapToExtension K R) :=
      fun δ h => by rw [AlgEquiv.symm_symm]; exact conj_subringTangent_mem_logTangent K hK F R h
    obtain ⟨h1, h2⟩ := free_finite_of_conj_derivations (subalgebraEquivToE K R).symm hT hT'
    exact ⟨inferInstance, h1 hfree, h2 hfin, isStronglyGood_map_algEquiv (subalgebraEquivToE K R).symm hT hT' hsg⟩

end Foliation.AllRanks.Global.Assembly
