import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.AffineTorsorChartSpec
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.JouanolouTrick
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension MvPolynomial
universe u

section
variable {Λ K K₁ : Type u} [CommRing Λ] [Field K] [Field K₁] [Algebra Λ K] [Algebra K K₁] [Algebra Λ K₁]
  [IsScalarTower Λ K K₁] {M : ℕ}

theorem unitCombination_ne_zero (s : Fin (M + 1) → K) (z : Fin M → K₁) (hs : ∀ i, s i ≠ 0) (hz : AlgebraicIndependent K z)
    (i : Fin (M + 1)) : unitCombination s z i ≠ 0 := by
  classical
  have h0 : algebraMap K K₁ (s 0) ≠ 0 := (map_ne_zero _).2 (hs 0)
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [unitCombination, Fin.cases_zero]
    refine div_ne_zero ?_ h0
    let p : MvPolynomial (Fin M) K := 1 - ∑ j, MvPolynomial.C (s j.succ / s 0) * MvPolynomial.X j
    have hp : aeval z p = 1 - ∑ j, z j * algebraMap K K₁ (s j.succ / s 0) := by simp [p, mul_comm]
    have hp0 : p ≠ 0 := by
      intro h
      have := congrArg (MvPolynomial.coeff 0) h
      simp [p, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X] at this
    rw [← hp]
    intro h
    exact hp0 ((show Function.Injective (aeval z : MvPolynomial (Fin M) K →ₐ[K] K₁) from hz)
      (by rw [h, map_zero]))
  · simp only [unitCombination, Fin.cases_succ]
    exact div_ne_zero (hz.ne_zero j) h0

theorem affineTorsorCoord_ne_zero (s : Fin (M + 1) → K) (z : Fin M → K₁) (hs : ∀ i, s i ≠ 0) (hz : AlgebraicIndependent K z)
    (i a : Fin (M + 1)) : affineTorsorCoord s z i a ≠ 0 :=
  mul_ne_zero (unitCombination_ne_zero s z hs hz i) ((map_ne_zero _).2 (hs a))

variable [FaithfulSMul Λ K] [FaithfulSMul Λ K₁] {jj : ℕ}

theorem affineTorsorSpace_isUnitIn_eq_spec_away [IsNoetherianRing Λ] (hB : ChartAxioms Λ) (hV : VarietyProperties Λ) (F : EquivariantBoundaryVariety Λ K jj) (Q : QuasiProjectiveSections F) (z : Fin Q.M → K₁)
    (hz : AlgebraicIndependent K z) (hadj : IntermediateField.adjoin K (Set.range z) = ⊤) (i : Fin (Q.M + 1))
    (A : Subalgebra Λ K) (hAc : IsNormalAffineChart A) (hAeq : spec A = sectionBasicOpen F.X Q.s i) :
    {R₁ | R₁ ∈ affineTorsorSpace F.X Q.s z ∧ IsUnitIn R₁ (affineTorsorCoord Q.s z i i)} = spec (away (affineTorsorChart A Q.s z i) (affineTorsorCoord Q.s z i i)) := by
  have hs := Q.ne
  obtain ⟨hCc, hCeq⟩ := affineTorsorChartSpecEqPreimage_of_varietyProperties Λ hB hV K jj F Q K₁ z hz hadj i A hAc hAeq
  have hratio : ∀ (b : Fin (Q.M + 1)) (Ab : Subalgebra Λ K), spec Ab = sectionBasicOpen F.X Q.s b → ∀ l, Q.s l / Q.s b ∈ Ab :=
    fun b Ab hAb l => hB.mem_local.2 fun R hR => by rw [hAb] at hR; exact hR.2 l
  have heC : affineTorsorCoord Q.s z i i ∈ affineTorsorChart A Q.s z i := affineTorsorCoord_mem_adjoinCoords A Q.s z hs i (hratio i A hAeq) i
  have he0 := affineTorsorCoord_ne_zero Q.s z hs hz i i
  rw [(hB.away_chart hCc heC he0).2]
  ext R₁
  constructor
  · rintro ⟨⟨b, Ab, hAbc, hAbeq, hR₁b⟩, hU⟩
    refine ⟨?_, hU⟩
    rw [hCeq]
    refine ⟨⟨b, Ab, hAbc, hAbeq, hR₁b⟩, ?_⟩
    have hR₁loc : IsLocalSubalgebra R₁ := (hB.spec_iff.1 hR₁b).1
    have hAbR₁ : ∀ x ∈ Ab, algebraMap K K₁ x ∈ R₁ := fun x hx => CubeExtension.le_of_mem_spec hR₁b
      (Algebra.subset_adjoin (Or.inl (mem_mapToExtensionField.2 ⟨x, hx, rfl⟩)))
    obtain ⟨R, ⟨hRAb, hd⟩, _⟩ := hB.centre (isLocalSubalgebra_comapBase hR₁loc) (le_comapBase_iff.2 hAbR₁)
    rw [hAbeq] at hRAb
    have hq : Q.s i / Q.s b ∈ R := hRAb.2 i
    have hq0 : Q.s i / Q.s b ≠ 0 := div_ne_zero (hs i) (hs b)
    have hfib : affineTorsorCoord Q.s z i b ∈ R₁ := CubeExtension.le_of_mem_spec hR₁b
      (affineTorsorCoord_mem_adjoinCoords Ab Q.s z hs b (hratio b Ab hAbeq) i)
    have hchg := affineTorsorCoord_eq_mul_div Q.s z hs i b i
    have hqU : IsUnitIn (comapBase R₁) (Q.s i / Q.s b) := by
      refine ⟨hd.1 hq, hq0, ?_⟩
      show algebraMap K K₁ (Q.s i / Q.s b)⁻¹ ∈ R₁
      have : algebraMap K K₁ (Q.s i / Q.s b)⁻¹ = affineTorsorCoord Q.s z i b * (affineTorsorCoord Q.s z i i)⁻¹ := by
        rw [hchg, map_inv₀]
        have h1 : affineTorsorCoord Q.s z i b ≠ 0 := affineTorsorCoord_ne_zero Q.s z hs hz i b
        have h2 : algebraMap K K₁ (Q.s i / Q.s b) ≠ 0 := (map_ne_zero _).2 hq0
        field_simp
      rw [this]; exact R₁.mul_mem hfib hU.2.2
    have hqRU : (Q.s i / Q.s b)⁻¹ ∈ R := by
      by_contra hn
      have hnu : Q.s i / Q.s b ∈ nonUnitsIn R := ⟨hq, fun h => hn h.2.2⟩
      exact (hd.2 hnu).2 hqU
    have hRi : R ∈ spec A := by
      rw [hAeq]
      refine ⟨hRAb.1, fun l => ?_⟩
      have : Q.s l / Q.s i = Q.s l / Q.s b * (Q.s i / Q.s b)⁻¹ := by field_simp [hs i, hs b]
      rw [this]; exact R.mul_mem (hRAb.2 l) hqRU
    exact fun x hx => hd.1 (CubeExtension.le_of_mem_spec hRi hx)
  · rintro ⟨hR₁C, hU⟩
    exact ⟨⟨i, A, hAc, hAeq, hR₁C⟩, hU⟩
end
end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.JouanolouTrick
