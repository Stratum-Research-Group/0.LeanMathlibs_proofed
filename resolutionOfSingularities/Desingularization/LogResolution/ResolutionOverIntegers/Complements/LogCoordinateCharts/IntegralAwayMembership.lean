import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.TorsorGenericPointExistence
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PolynomialSubalgebraResidue
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Polynomial Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsZariskiChartOnPolynomialExtension
universe u

theorem mem_away_of_isIntegral {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (hB : ChartAxioms Λ)
    {A : Subalgebra Λ K} {f : K} (hf : f ∈ A) (h0 : f ≠ 0) (hA : ∀ x : K, IsIntegral A x → x ∈ A)
    (x : K) (hx : IsIntegral (away A f) x) : x ∈ away A f := by
  have hle : A ≤ away A f := fun y hy => Algebra.subset_adjoin (Or.inl hy)
  have hfi : f⁻¹ ∈ away A f := Algebra.subset_adjoin (Or.inr rfl)
  letI : Algebra A (away A f) := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  haveI : IsScalarTower A (away A f) K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsLocalization (Submonoid.powers (⟨f, hf⟩ : A)) (away A f) := by
    refine ⟨⟨fun y => ?_, fun z => ?_, fun {a b} h => ⟨1, ?_⟩⟩⟩
    · obtain ⟨n, hn⟩ := y.2
      have hy : ((y : A) : K) = f ^ n := by rw [← hn]; rfl
      refine IsUnit.of_mul_eq_one ⟨(f⁻¹) ^ n, pow_mem hfi n⟩ (Subtype.ext ?_)
      show ((y : A) : K) * (f⁻¹) ^ n = 1
      rw [hy, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ h0)]
    · obtain ⟨n, hn⟩ := (hB.mem_away hf h0).1 z.2
      refine ⟨(⟨_, hn⟩, ⟨⟨f, hf⟩ ^ n, n, rfl⟩), Subtype.ext ?_⟩
      show (z : K) * f ^ n = f ^ n * z
      ring
    · exact congrArg (fun t => _ * t) (Subtype.ext (congrArg Subtype.val h :))
  obtain ⟨⟨m, n, hn⟩, hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization
    (Submonoid.powers (⟨f, hf⟩ : A)) x hx
  have hm' := hA _ hm
  refine (hB.mem_away hf h0).2 ⟨n, ?_⟩
  have : ((m : A) : K) = f ^ n := by rw [← hn]; rfl
  have e : (m • x : K) = f ^ n * x := by rw [Submonoid.smul_def, Algebra.smul_def]; rw [← this]; rfl
  rw [← e]; exact hm'

section
variable {Λ : Type u} [CommRing Λ] {K K' L L₁ : Type u} [Field K] [Field K'] [Algebra Λ K] [Algebra Λ K']
  [Algebra K K'] [IsScalarTower Λ K K'] [Field L] [Field L₁] [Algebra Λ L] [Algebra Λ L₁] [Algebra L L₁]
  [IsScalarTower Λ L L₁] (η : Subalgebra Λ K) (T : K') (ρ : η →ₐ[Λ] L) (T₁ : L₁)

theorem evalAtT_mem_spanIn_image_nonUnitsIn (S : Subalgebra Λ K') (hTS : T ∈ S) (a : η[X]) (ha : ∀ i, ρ (a.coeff i) = 0)
    (hρ : ∀ x, ρ x = 0 ↔ ¬ IsUnitIn η (x : K)) :
    evalAtT η T a ∈ spanIn S ((algebraMap K K') '' nonUnitsIn η) := by
  rw [evalAtT, coe_eval₂RingHom, eval₂_eq_sum, Polynomial.sum_def]
  refine Submodule.sum_mem _ fun n _ => ?_
  have hm : (algebraMap K K') ((a.coeff n : η) : K) ∈ (algebraMap K K') '' nonUnitsIn η :=
    ⟨_, ⟨(a.coeff n).2, (hρ _).1 (ha n)⟩, rfl⟩
  have := Submodule.smul_mem (Submodule.span S ((algebraMap K K') '' nonUnitsIn η))
    (⟨T ^ n, pow_mem hTS n⟩ : S) (Submodule.subset_span hm)
  rw [Subalgebra.smul_def] at this
  simpa [mul_comm] using this

end
end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PolynomialSubalgebraResidue
