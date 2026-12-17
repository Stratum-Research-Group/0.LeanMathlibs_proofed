import Foliation.AllRanks.Local.Slicing.ChartDerivationCommonDenominator
import Foliation.AllRanks.Local.Slicing.TransportDeterminedByImage
import Foliation.AllRanks.Local.Slicing.VectorFieldTransportFormulaProof
import Foliation.AllRanks.Local.Slicing.FreeStronglyGoodTransferIndEtale

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing MvPowerSeries Statement.RationalCharts Slicing

section Gen

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem isAlgebraic_intermediateField_of_subalgebra {S : Subalgebra k E} {T : IntermediateField k E} (hST : ∀ x ∈ S, x ∈ T) {z : E}
    (h : IsAlgebraic S z) : IsAlgebraic T z := by
  obtain ⟨p, hp0, hpz⟩ := h
  let f : S →+* T :=
    { toFun := fun x => ⟨x, hST x x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hf : Function.Injective f := fun a b h => Subtype.ext (congrArg (fun x : T => (x : E)) h)
  refine ⟨p.map f, (Polynomial.map_ne_zero_iff hf).2 hp0, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  exact hpz

end Gen

variable {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E] {D : UniformizationData k Ω E} {P : SliceChoices D} (Q : SliceLiftChoices P)

set_option maxHeartbeats 4000000 in

set_option synthInstance.maxHeartbeats 400000 in
theorem transportedField_eq_inv_smul_extension {n ρ : ℕ} (hQ : Q.IsAdmissible n ρ) {newF : Q.LiftedChartVars → Q.ExtendedFractionField} {ttF : Fin Q.sliceChart.d → Q.ExtendedFractionField}
    {κ' : IntermediateField k E} {A : Subalgebra k E} {ι : A →ₐ[k] SliceCompletionWithVariable Q.sliceChart} {yv : Q.LiftedChartVars → A}
    {tE : Fin Q.sliceChart.d → A} (hNC : Q.IsLiftedChart newF ttF κ' A ι yv tE) {J : Type*} [Fintype J] (bd : J → A)
    (hbd : ∀ b, (bd b : E) ≠ 0) (ext : Derivation k A A → Derivation k (SliceCompletionWithVariable Q.sliceChart) (SliceCompletionWithVariable Q.sliceChart))
    (hext : ∀ X a, ext X (ι a) = ι (X a)) (θ : Derivation k E E) (hθ : θ ∈ P.chartFoliationLogDerivations)
    (θb : Derivation k (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField) (hθb : Q.IsMeromorphicContinuous θb) (hI : ∀ z : A, Q.IsLiftedChartFractionImage ι (θ z) (θb (ι z))) :
    ∃ a : A, a ≠ 0 ∧ ∃ X ∈ logFoliationOn D.K D.F A bd, (∀ z : A, ((X z : A) : E) = (a : E) * θ z) ∧
      θb = (algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (ι a))⁻¹ • (Algebra.linearMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField).compDer (ext X) := by
  obtain ⟨hP, -, -, -, -, -, -, -, -, -, -, -⟩ := postHolds_components Q hQ
  have hv := hP.1.satisfiesConditionsWithoutDensity
  haveI : Algebra.IsAlgebraic D.K E := hv.isAlgebraic
  have hRat := hP.1.isOfRationalType
  obtain ⟨hRle, hιinj, -, -, -, -, hκm, halg, -, hH, -, -, -⟩ := id hNC
  have hθR : ∀ s ∈ P.chart.R, θ s ∈ P.chart.R := hθ.2.1

  set K0 := IntermediateField.adjoin k (P.chart.R : Set E) with hK0
  have hK0A : K0 ≤ IntermediateField.adjoin k (A : Set E) :=
    IntermediateField.adjoin_le_iff.2 fun x hx => IntermediateField.subset_adjoin k _ (hRle hx)
  have hθK0 : ∀ x ∈ K0, θ x ∈ K0 := by
    have hLL : ∀ x ∈ K0, x ∈ K0.toSubalgebra := fun x hx => hx
    have h : K0 ≤ derivationPreimageSubfield θ K0 K0.toSubalgebra hLL :=
      IntermediateField.adjoin_le_iff.2 fun x hx =>
        ⟨IntermediateField.subset_adjoin k _ hx, IntermediateField.subset_adjoin k _ (hθR x hx)⟩
    intro x hx; exact (h hx).2
  have hKK0 : ∀ x ∈ D.K, x ∈ K0 := by
    intro x hx
    obtain ⟨a, ha, b, hb, -, rfl⟩ := hv.K_eq_fractions x hx
    exact K0.div_mem (IntermediateField.subset_adjoin k _ (hRat.1.A_subset_R ⟨a, ha⟩))
      (IntermediateField.subset_adjoin k _ (hRat.1.A_subset_R ⟨b, hb⟩))
  have halgA : ∀ z ∈ A, IsAlgebraic K0 z := fun z _ =>
    isAlgebraic_intermediateField_of_subalgebra (S := D.K.toSubalgebra) hKK0 (Algebra.IsAlgebraic.isAlgebraic (R := D.K) z)
  have hθA := derivation_mem_fractionField_of_algebraic A K0 hK0A θ hθK0 halgA

  have htt : ∀ j, ((tE j : A) : E) ∈ κ' := fun j => (halg (tE j)).2
    (isAlgebraic_algebraMap (R := Algebra.adjoin k (Set.range fun j => ((tE j : A) : E)))
      ⟨_, Algebra.subset_adjoin ⟨j, rfl⟩⟩)
  have halgκ : ∀ c ∈ κ', IsAlgebraic (IntermediateField.adjoin k (Set.range fun j => ((tE j : A) : E))) c := by
    intro c hc
    exact isAlgebraic_intermediateField_of_subalgebra (fun x hx => IntermediateField.algebra_adjoin_le_adjoin k _ hx)
      ((halg ⟨c, hκm c hc⟩).1 hc)
  obtain ⟨c, hcA, hc0, hcA', hclog⟩ := exists_common_denominator_derivation κ' A yv hH (fun j => ((tE j : A) : E)) htt halgκ θ hθA bd hbd
  let X : Derivation k A A := derivationRestrict A (c • θ) hcA'
  have hX : X ∈ logFoliationOn D.K D.F A bd := by
    rw [logFoliationOn, Submodule.mem_inf]
    refine ⟨fun b => ?_, ⟨c • θ, Submodule.smul_mem _ _ hθ.1, fun s => rfl⟩⟩
    obtain ⟨w, hw, hwe⟩ := hclog b
    refine Ideal.mem_span_singleton'.2 ⟨⟨w, hw⟩, Subtype.ext ?_⟩
    show w * (bd b : E) = (c • θ) (bd b)
    rw [hwe, mul_comm]
  refine ⟨⟨c, hcA⟩, fun h => hc0 (congrArg Subtype.val h), X, hX, fun z => rfl, ?_⟩
  have hι0 : algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (ι ⟨c, hcA⟩) ≠ 0 := by
    intro h
    have h1 : ι ⟨c, hcA⟩ = 0 := IsFractionRing.injective (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (by rw [h, map_zero])
    have h2 : (⟨c, hcA⟩ : A) = 0 := hιinj (by rw [h1, map_zero])
    exact hc0 (congrArg Subtype.val h2)
  have hM : HasCommonDenominator ((Algebra.linearMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField).compDer (ext X)) :=
    ⟨1, one_ne_zero, fun x => ⟨ext X x, by simp⟩⟩
  refine derivation_eq_of_isLiftedChartFractionImage Q hNC (fun z => θ z) _ _ (hasCommonDenominator_of_isMeromorphicContinuous Q hθb) (hM.smul _) hI ?_
  · intro z
    refine ⟨X z, ⟨c, hcA⟩, hc0, ?_, ?_⟩
    · show θ z = (c • θ) z / c
      rw [Derivation.smul_apply, smul_eq_mul, mul_div_cancel_left₀ _ hc0]
    · rw [Derivation.smul_apply, smul_eq_mul]
      show algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (ι (X z)) = algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (ι ⟨c, hcA⟩) *
        ((algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (ι ⟨c, hcA⟩))⁻¹ * algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (ext X (ι z)))
      rw [hext, ← _root_.mul_assoc, mul_inv_cancel₀ hι0, _root_.one_mul]

end Foliation.AllRanks.Local.Slicing
