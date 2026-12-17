import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.WeightZeroCharacter
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart Desingularization.LogResolution.Torification
universe u

section
variable {k K' K'' : Type u} [CommRing k] [Field K'] [Algebra k K'] [Field K''] [Algebra k K''] [Algebra K' K'']
  [IsScalarTower k K' K''] [FaithfulSMul k K'] [FaithfulSMul k K'']

theorem comapBase_away (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (A : Subalgebra k K'') {s : K'} (hs : algebraMap K' K'' s ∈ A)
    (hs0 : s ≠ 0) : comapBase (K := K') (away A (algebraMap K' K'' s)) = away (comapBase (K := K') A) s := by
  have hs0' : algebraMap K' K'' s ≠ 0 := by
    rw [ne_eq, map_eq_zero_iff _ (algebraMap K' K'').injective]; exact hs0
  ext x
  have e1 : x ∈ comapBase (K := K') (away A (algebraMap K' K'' s)) ↔
      algebraMap K' K'' x ∈ away A (algebraMap K' K'' s) :=
    Iff.rfl
  rw [e1, hB.mem_away hs hs0', hB.mem_away (show s ∈ comapBase (K := K') A from hs) hs0]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    show algebraMap K' K'' (s ^ n * x) ∈ A
    rw [map_mul, map_pow]; exact hn
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have h : algebraMap K' K'' (s ^ n * x) ∈ A := hn
    rw [map_mul, map_pow] at h; exact h

theorem isNormal_comapBase (N : Subalgebra k K'') (hN : IsNormal N) : IsNormal (comapBase (K := K') N) := by
  intro x hx
  show IsScalarTower.toAlgHom k K' K'' x ∈ N
  apply hN
  let ψ : comapBase (K := K') N →ₐ[k] N :=
    ((IsScalarTower.toAlgHom k K' K'').comp (comapBase (K := K') N).val).codRestrict N (fun a => a.2)
  exact hx.map_of_comp_eq ψ.toRingHom (IsScalarTower.toAlgHom k K' K'').toRingHom (by ext; rfl)

theorem isIntegral_of_le {A B : Subalgebra k K'} (h : A ≤ B) {x : K'} (hx : IsIntegral A x) :
    IsIntegral B x :=
  hx.map_of_comp_eq (Subalgebra.inclusion h).toRingHom (RingHom.id K') (by ext; rfl)

theorem isIntegral_of_mem_normalization (A : Subalgebra k K'') {x : K''} (hx : x ∈ normalization A) :
    IsIntegral A x := by
  have h : normalization A ≤ (integralClosure A K'').restrictScalars k := Algebra.adjoin_le fun y hy => hy
  exact h hx

theorem comapBase_normalization_le {T : K''} (hT : Transcendental K' T) {A : Subalgebra k K''}
    (hA : IsWeightInvariant (K' := K') T A)
    {X : Subalgebra k K'} (hAX : comapBase (K := K') A ≤ X) (hX : IsNormal X) :
    comapBase (K := K') (normalization A) ≤ X := by
  intro x hx
  have h1 : IsIntegral A (algebraMap K' K'' x) := isIntegral_of_mem_normalization A hx
  exact hX x (isIntegral_of_le hAX (isIntegral_comapBase_of_isIntegral hT hA h1))

end
end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter
