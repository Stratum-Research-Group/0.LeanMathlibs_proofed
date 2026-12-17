import Foliation.AllRanks.Local.Slicing.SliceCoordDivisibility
import Foliation.AllRanks.Local.Slicing.BaseEssFiniteType

universe u

namespace Foliation.AllRanks.Local.Slicing

section

open IsLocalRing Statement.RationalCharts Slicing

variable {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]
variable {D : UniformizationData k Ω E} (P : SliceChoices D) {EH : Type u} [Field EH] [Algebra k EH] (jH : P.chart.R →ₐ[k] EH)
variable {n ρ : ℕ}

theorem laurentMonomial_mem_fracIF_scaledBoundaryNormalization (hP : P.IsAdmissible n ρ) (c : Fin P.chart.r ⊕ Fin D.numBoundary → ℤ) :
    laurentMonomial (scaledBoundary P.chart P.boundaryScale) c ∈ fractionIntermediateField (scaledBoundaryNormalization P.chart P.boundaryScale) := by
  unfold laurentMonomial
  refine prod_mem fun b _ => zpow_mem ?_ _
  exact ⟨_, zs_mem_scaledBoundaryNormalization P hP b, 1, (scaledBoundaryNormalization P.chart P.boundaryScale).one_mem, one_ne_zero, by rw [div_one]⟩

theorem mem_fracIF_scaledBoundaryNormalization_of_mem_K (hP : P.IsAdmissible n ρ) {x : E} (hx : x ∈ D.K) : x ∈ fractionIntermediateField (scaledBoundaryNormalization P.chart P.boundaryScale) :=
  exists_div_scaledBoundaryNormalization_of_mem_K P hP x hx

theorem derivation_mem_fracIF_scaledBoundaryNormalization (hP : P.IsAdmissible n ρ) (θ : Derivation k E E) (hθK : ∀ f ∈ D.K, θ f ∈ D.K) {x : E}
    (hx : x ∈ scaledBoundaryNormalization P.chart P.boundaryScale) : θ x ∈ fractionIntermediateField (scaledBoundaryNormalization P.chart P.boundaryScale) := by
  classical
  obtain ⟨s, f, hf, rfl⟩ := hP.2.2.1.2.2.2.2.2.2.1 x hx
  rw [map_sum]
  refine sum_mem fun c hc => ?_
  have hz0 : laurentMonomial (scaledBoundary P.chart P.boundaryScale) c ≠ 0 := laurentMonomial_ne_zero (zs_ne_zero' P hP) c
  have hlog := derivation_laurentMonomial_div_laurentMonomial_mem_K P hP θ hθK c
  have e : θ (f c * laurentMonomial (scaledBoundary P.chart P.boundaryScale) c) =
      (θ (f c) + f c * (θ (laurentMonomial (scaledBoundary P.chart P.boundaryScale) c) / laurentMonomial (scaledBoundary P.chart P.boundaryScale) c)) * laurentMonomial (scaledBoundary P.chart P.boundaryScale) c := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; field_simp; ring
  rw [e]
  exact mul_mem (add_mem (mem_fracIF_scaledBoundaryNormalization_of_mem_K P hP (hθK _ (hf c hc).1))
    (mul_mem (mem_fracIF_scaledBoundaryNormalization_of_mem_K P hP (hf c hc).1) (mem_fracIF_scaledBoundaryNormalization_of_mem_K P hP hlog))) (laurentMonomial_mem_fracIF_scaledBoundaryNormalization P hP c)

theorem exists_smul_isLogDerivation_scaledBoundaryNormalization (hP : P.IsAdmissible n ρ) (θ : Derivation k E E)
    (hθ : ∀ x ∈ scaledBoundaryNormalization P.chart P.boundaryScale, θ x ∈ fractionIntermediateField (scaledBoundaryNormalization P.chart P.boundaryScale)) :
    ∃ d ∈ scaledBoundaryNormalization P.chart P.boundaryScale, d ≠ 0 ∧ IsLogDerivation (scaledBoundaryNormalization P.chart P.boundaryScale) (scaledBoundary P.chart P.boundaryScale) (d • θ) := by
  classical
  let O := scaledBoundaryNormalization P.chart P.boundaryScale
  haveI : Algebra.EssFiniteType k O := scaledBoundaryNormalization_essFiniteType P hP
  let fs := Algebra.EssFiniteType.finset k O
  obtain ⟨d0, hd0, hd00, hd0g⟩ := exists_common_den O (fun g : fs => θ ((g : O) : E)) (fun g => hθ _ (g : O).2)
  have hadj : ∀ a ∈ Algebra.EssFiniteType.subalgebra k O, d0 * θ ((a : O) : E) ∈ O := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem x hx => exact hd0g ⟨x, hx⟩
    | algebraMap c =>
      have : ((algebraMap k O c : O) : E) = algebraMap k E c := rfl
      rw [this, Derivation.map_algebraMap, mul_zero]; exact O.zero_mem
    | add x y _ _ hx hy =>
      rw [Subalgebra.coe_add, map_add, mul_add]; exact add_mem hx hy
    | mul x y _ _ hx hy =>
      rw [Subalgebra.coe_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      have e : d0 * ((x : E) * θ y + (y : E) * θ x) = (x : E) * (d0 * θ y) + (y : E) * (d0 * θ x) := by ring
      rw [e]; exact add_mem (mul_mem x.2 hy) (mul_mem y.2 hx)
  have hloc : ∀ x ∈ O, d0 * θ x ∈ O := by
    intro x hx
    obtain ⟨⟨a, m⟩, hm⟩ := IsLocalization.mk'_surjective (Algebra.EssFiniteType.submonoid k O) (⟨x, hx⟩ : O)
    have hm' : IsLocalization.mk' O a m = ⟨x, hx⟩ := hm
    have hspec := IsLocalization.mk'_spec O a m
    rw [hm'] at hspec
    have hE : x * (((m : Algebra.EssFiniteType.subalgebra k O) : O) : E) =
        (((a : Algebra.EssFiniteType.subalgebra k O) : O) : E) := congrArg Subtype.val hspec
    have hmu : IsUnit (algebraMap (Algebra.EssFiniteType.subalgebra k O) O m) := m.2
    obtain ⟨mu, hmu'⟩ := hmu
    have hmE : ((m : Algebra.EssFiniteType.subalgebra k O) : O) = (mu : O) := hmu'.symm
    have hinv : ((((m : Algebra.EssFiniteType.subalgebra k O) : O) : E))⁻¹ = ((mu⁻¹ : Oˣ) : O) := by
      rw [hmE]
      symm
      apply eq_inv_of_mul_eq_one_left
      rw [← Subalgebra.coe_mul, Units.inv_mul, Subalgebra.coe_one]
    have hm0 : (((m : Algebra.EssFiniteType.subalgebra k O) : O) : E) ≠ 0 := by
      intro h0
      have h1 := congrArg (fun z : O => (z : E)) (Units.mul_inv mu)
      have h2 : ((mu : O) : E) = 0 := by rw [← hmE]; exact h0
      simp only [Subalgebra.coe_mul, Subalgebra.coe_one, h2, zero_mul] at h1
      exact zero_ne_one h1
    have hθE := congrArg θ hE
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at hθE
    have e : d0 * θ x = (d0 * θ (((a : Algebra.EssFiniteType.subalgebra k O) : O) : E) -
        x * (d0 * θ (((m : Algebra.EssFiniteType.subalgebra k O) : O) : E))) *
        (((m : Algebra.EssFiniteType.subalgebra k O) : O) : E)⁻¹ := by
      rw [← hθE]; field_simp; ring
    rw [e, hinv]
    exact mul_mem (sub_mem (hadj a a.2) (mul_mem hx (hadj m m.1.2))) (mu⁻¹ : Oˣ).1.2
  have hzO : ∀ b, scaledBoundary P.chart P.boundaryScale b ∈ O := fun b => zs_mem_scaledBoundaryNormalization P hP b
  have hZ : (∏ b, scaledBoundary P.chart P.boundaryScale b) ∈ O := prod_mem fun b _ => hzO b
  refine ⟨d0 * ∏ b, scaledBoundary P.chart P.boundaryScale b, mul_mem hd0 hZ,
    mul_ne_zero hd00 (Finset.prod_ne_zero_iff.2 fun b _ => zs_ne_zero' P hP b), fun s hs => ?_, fun b => ?_⟩
  · rw [Derivation.smul_apply, smul_eq_mul, mul_comm d0, mul_assoc]
    exact mul_mem hZ (hloc s hs)
  · refine ⟨(∏ b' ∈ Finset.univ.erase b, scaledBoundary P.chart P.boundaryScale b') * (d0 * θ (scaledBoundary P.chart P.boundaryScale b)),
      mul_mem (prod_mem fun b' _ => hzO b') (hloc _ (hzO b)), ?_⟩
    rw [Derivation.smul_apply, smul_eq_mul, ← Finset.prod_erase_mul _ _ (Finset.mem_univ b)]
    ring

theorem exists_smul_sub_smul_mem_sliceTangentDerivations (hP : P.IsAdmissible n ρ) (θ : Derivation k E E) (hFE : θ ∈ extendedFoliation D.K D.F) (hθK : ∀ f ∈ D.K, θ f ∈ D.K) :
    ∃ d ∈ scaledBoundaryNormalization P.chart P.boundaryScale, d ≠ 0 ∧ d • θ - (d • θ) P.sliceElement • P.normalizedDerivation ∈ P.sliceTangentDerivations := by
  obtain ⟨d, hd, hd0, hlam⟩ := exists_smul_isLogDerivation_scaledBoundaryNormalization P hP θ (fun x hx => derivation_mem_fracIF_scaledBoundaryNormalization P hP θ hθK hx)
  have hV := v_mem_foliationLogDerivations P hP
  have hVu : P.normalizedDerivation P.sliceElement = 1 := (v_mem_extendedFoliation_isLogDerivation_apply_ut_eq_one P hP).2.2.1
  have hu : (d • θ) P.sliceElement ∈ scaledBoundaryNormalization P.chart P.boundaryScale := hlam.1 _ (ut_mem_scaledBoundaryNormalization P hP)
  refine ⟨d, hd, hd0, ⟨Submodule.sub_mem _ (Submodule.smul_mem _ _ hFE) (Submodule.smul_mem _ _ hV.1),
    isLogDerivation_sub hlam (isLogDerivation_smul hu hV.2)⟩, ?_⟩
  simp only [Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul, hVu, mul_one, sub_self]

end

end Foliation.AllRanks.Local.Slicing
