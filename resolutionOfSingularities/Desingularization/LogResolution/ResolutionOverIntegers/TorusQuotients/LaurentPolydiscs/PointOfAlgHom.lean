import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.EvalAtUniqueness
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
universe u

section
variable {k K' : Type u} [CommRing k] [Field K'] [Algebra k K'] [FaithfulSMul k K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} [Algebra k (WittVector p O)]

noncomputable def ofAlgHom (ξ : WittVector p O) (hξ : IsDistinguished V ξ) [IsDomain (UntiltRing V ξ)] {A : Subalgebra k K'}
    (f : A →ₐ[k] UntiltField V ξ) : UntiltPoint V k K' :=
  ⟨ξ, hξ, localizationAt A (RingHom.ker f), (exists_algHom_localizationAt_ker f).choose, (exists_algHom_localizationAt_ker f).choose_spec.2⟩

variable (ξ : WittVector p O) (hξ : IsDistinguished V ξ) [IsDomain (UntiltRing V ξ)] {A : Subalgebra k K'} (f : A →ₐ[k] UntiltField V ξ)

theorem ofAlgHom_support : (ofAlgHom ξ hξ f).R = localizationAt A (RingHom.ker f) := rfl
end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K']

theorem comp_inclusion_apply {A A' : Subalgebra k K'} (hRL : A ≤ A') {L : Type u} [Semiring L] [Algebra k L]
    (e : A' →ₐ[k] L) (a : A) : (e.comp (Subalgebra.inclusion hRL)) a = e ⟨a, hRL a.2⟩ := rfl

noncomputable def mapToSubalgebra (A₀ : Subalgebra k K) (B : Subalgebra k K') (h : ∀ a ∈ A₀, algebraMap K K' a ∈ B) :
    A₀ →ₐ[k] B :=
  ((IsScalarTower.toAlgHom k K K').comp A₀.val).codRestrict B (fun a => h a a.2)

theorem coe_mapToSubalgebra (A₀ : Subalgebra k K) (B : Subalgebra k K') (h : ∀ a ∈ A₀, algebraMap K K' a ∈ B) (a : A₀) :
    (mapToSubalgebra A₀ B h a : K') = algebraMap K K' a := rfl

theorem dominates_comapBase_localizationAt {A₀ : Subalgebra k K} {B : Subalgebra k K'} (h : ∀ a ∈ A₀, algebraMap K K' a ∈ B)
    {q : Ideal B} (hq : q.IsPrime) :
    Dominates (comapBase (localizationAt B q)) (localizationAt A₀ (q.comap (mapToSubalgebra A₀ B h))) := by
  have h𝔭 : (q.comap (mapToSubalgebra A₀ B h)).IsPrime := Ideal.comap_isPrime _ _
  have hdown : ∀ x : K, IsUnitIn (comapBase (localizationAt B q)) x → IsUnitIn (localizationAt B q) (algebraMap K K' x) := fun x hU =>
    ⟨hU.1, (map_ne_zero _).2 hU.2.1, by rw [← map_inv₀]; exact hU.2.2⟩
  have hφU : ∀ b : A₀, b ∉ q.comap (mapToSubalgebra A₀ B h) → IsUnitIn (localizationAt B q) (algebraMap K K' b) := fun b hb => by
    rw [← coe_mapToSubalgebra A₀ B h b]; exact isUnitIn_localizationAt hb
  have hle₀ : localizationAt A₀ (q.comap (mapToSubalgebra A₀ B h)) ≤ comapBase (localizationAt B q) := by
    refine Algebra.adjoin_le fun x hx => ?_
    rcases hx with hx | ⟨b, hb, rfl⟩
    · show algebraMap K K' x ∈ localizationAt B q
      rw [← coe_mapToSubalgebra A₀ B h ⟨x, hx⟩]; exact le_localizationAt _ _ (mapToSubalgebra A₀ B h ⟨x, hx⟩).2
    · show algebraMap K K' (b : K)⁻¹ ∈ localizationAt B q
      rw [map_inv₀]; exact (hφU b hb).2.2
  refine ⟨hle₀, fun x ⟨hxR, hxU⟩ => ⟨hle₀ hxR, fun hU => hxU ?_⟩⟩
  obtain ⟨a, b, hb, rfl⟩ := (mem_localizationAt h𝔭).1 hxR
  rw [isUnitIn_div_iff (isUnitIn_localizationAt hb), AwayLocalization.isUnitIn_localizationAt_iff h𝔭]
  intro ha
  have h2 := hdown _ hU
  rw [map_div₀, isUnitIn_div_iff (hφU b hb), ← coe_mapToSubalgebra A₀ B h a] at h2
  exact (AwayLocalization.isUnitIn_localizationAt_iff hq _).1 h2 ha
end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints
