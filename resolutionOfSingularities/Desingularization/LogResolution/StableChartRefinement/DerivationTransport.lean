import Desingularization.LogResolution.StableChartRefinement.PushedBallLemmaSetup
import Desingularization.LogResolution.ValuationCharts.DualDerivations
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.DualDerivations
open IntermediateField
universe u
namespace Desingularization.LogResolution.PushedBall
namespace DerivationTransport

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω]

theorem exists_derivation_dual_pBasis_mem [Desingularization.LogResolution.IsPerfectPrimeField k] [Fact (ringExpChar Ω).Prime] [CharP Ω (ringExpChar Ω)] {ι : Type} [Fintype ι] [DecidableEq ι]
    {E : IntermediateField k Ω} {z : ι → Ω} (hzE : ∀ j, z j ∈ E)
    (hpb : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis (ringExpChar Ω) fun j => (⟨z j, hzE j⟩ : E)) (i : ι) (c : Ω) (hc : c ∈ E) :
    ∃ D : Derivation k E Ω, (∀ j (h : z j ∈ E), D ⟨z j, h⟩ = if j = i then c else 0) ∧ ∀ x, D x ∈ E := by
  haveI : CharP E (ringExpChar Ω) := (RingHom.charP_iff_charP (algebraMap E Ω) _).2 inferInstance
  obtain ⟨d₀, hd₀⟩ := Desingularization.LogResolution.ThickLocalUniformization.DualDerivations.existsDualDerivations (p := ringExpChar Ω) E _ hpb
  have : CharP k (ringExpChar Ω) := RingHom.charP (algebraMap k Ω) (algebraMap k Ω).injective _
  have h0 : ∀ c : k, d₀ i (algebraMap k E c) = 0 := fun c => by
    obtain ⟨c', rfl⟩ := surjective_frobenius k (ringExpChar Ω) c
    rw [frobenius_def, map_pow, Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.derivation_pow_char_eq_zero]
  refine ⟨Derivation.mk'
    { toFun := fun f => c * (d₀ i f : Ω)
      map_add' := fun a b => by rw [map_add]; push_cast; ring
      map_smul' := fun c' a => by
        rw [Algebra.smul_def, Derivation.leibniz, h0, smul_zero, add_zero, smul_eq_mul, RingHom.id_apply, Algebra.smul_def]
        have e : ((algebraMap k E c' : E) : Ω) = algebraMap k Ω c' := rfl
        rw [show ((algebraMap k E c' * d₀ i a : E) : Ω) = (algebraMap k E c' : E) * (d₀ i a : Ω) from rfl, e]; ring }
    fun a b => ?_, fun j h => ?_, fun x => mul_mem hc (d₀ i x).2⟩
  · simp only [LinearMap.coe_mk, AddHom.coe_mk, Derivation.leibniz, smul_eq_mul, Algebra.smul_def,
      IntermediateField.algebraMap_apply]
    push_cast; ring
  · show c * (d₀ i ⟨z j, h⟩ : Ω) = _
    rw [hd₀ i j]
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji, Ne.symm hji]

variable {E : IntermediateField k Ω}

theorem apply_equivFieldRange_symm (Q : E →ₐ[k] Ω) (y : Q.fieldRange) :
    Q ((AlgHom.equivFieldRange Q).symm y) = y := by
  conv_rhs => rw [← (AlgHom.equivFieldRange Q).apply_symm_apply y]
  rfl

theorem equivFieldRange_symm_mk (Q : E →ₐ[k] Ω) (x : E) :
    (AlgHom.equivFieldRange Q).symm ⟨Q x, x, rfl⟩ = x := by
  rw [AlgEquiv.symm_apply_eq]
  rfl

noncomputable def transportDerivation (Q : E →ₐ[k] Ω) (D : Derivation k E Ω) (hD : ∀ x, D x ∈ E) :
    Derivation k Q.fieldRange Ω :=
  Derivation.mk'
    { toFun := fun y => Q ⟨D ((AlgHom.equivFieldRange Q).symm y), hD _⟩
      map_add' := fun y₁ y₂ => by
        rw [← map_add]; congr 1; apply Subtype.ext; simp [map_add]
      map_smul' := fun c y => by
        rw [RingHom.id_apply, ← map_smul]; congr 1; apply Subtype.ext; simp [map_smul] }
    (fun y₁ y₂ => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul]
      have h1 := apply_equivFieldRange_symm Q y₁
      have h2 := apply_equivFieldRange_symm Q y₂
      set x₁ := (AlgHom.equivFieldRange Q).symm y₁
      set x₂ := (AlgHom.equivFieldRange Q).symm y₂
      have e : (⟨D (x₁ * x₂), hD _⟩ : E) = x₁ * ⟨D x₂, hD _⟩ + x₂ * ⟨D x₁, hD _⟩ := by
        apply Subtype.ext
        show D (x₁ * x₂) = _
        rw [D.leibniz]
        simp [Algebra.smul_def]
      rw [e, map_add, map_mul, map_mul, h1, h2]
      simp only [Algebra.smul_def, IntermediateField.algebraMap_apply]
      rfl)

theorem transportDerivation_apply (Q : E →ₐ[k] Ω) (D : Derivation k E Ω) (hD : ∀ x, D x ∈ E) (x : E)
    (y : Q.fieldRange) (hy : (y : Ω) = Q x) : transportDerivation Q D hD y = Q ⟨D x, hD x⟩ := by
  have : y = ⟨Q x, x, rfl⟩ := Subtype.ext hy
  subst this
  show Q ⟨D ((AlgHom.equivFieldRange Q).symm ⟨Q x, x, rfl⟩), hD _⟩ = _
  rw [equivFieldRange_symm_mk]

end DerivationTransport
end Desingularization.LogResolution.PushedBall
