import Foliation.AllRanks.Global.Stages.TangentBasisLocalToGlobal
import Foliation.AllRanks.Global.Stages.NextChartFractionsAtPrimeFrame

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Desingularization.LogRegularModels Compat.Torification
open Statement.RationalCharts

universe u

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem lmu_subset_derivationSpan_foliationLogDerivationExtensions_of_chart_le [CharZero k] [IsAlgClosed k] [IsAlgClosed E] (K : IntermediateField k E)
    (hK : Algebra.IsAlgebraic K E) (F : Submodule K (Derivation k K K)) (C C' : Subalgebra k E) (P : Set E)
    (hCC' : C ≤ C') (hfg : C.FG) (hnorm : ∀ x ∈ InvariantIdeals.fractionFieldIn C, IsIntegral C x → x ∈ C)
    (hKC : K ≤ InvariantIdeals.fractionFieldIn C) (hP : P ⊆ C) (hPG2 : InvariantIdeals.LatticesInValuationSpans K F C P) :
    ∀ μ : AddValuation (InvariantIdeals.fractionFieldIn C') (WithTop ℤ), InvariantIdeals.IsDivisorialCenteredOver (InvariantIdeals.fractionFieldIn C') C' P μ →
      InvariantIdeals.foliationValuationLattice K F (InvariantIdeals.fractionFieldIn C') μ ⊆
        InvariantIdeals.derivationSpan (InvariantIdeals.valuationRingIn (InvariantIdeals.fractionFieldIn C') μ) (InvariantIdeals.foliationLogDerivationExtensions K F C P) := by
  intro μ hμ
  have hfr : InvariantIdeals.fractionFieldIn C ≤ InvariantIdeals.fractionFieldIn C' := InvariantIdeals.fractionFieldIn_le_of_le hCC'
  have hμdiv := hμ.1
  letI : Algebra (InvariantIdeals.fractionFieldIn C) (InvariantIdeals.fractionFieldIn C') := (IntermediateField.inclusion hfr).toRingHom.toAlgebra
  haveI : IsScalarTower k (InvariantIdeals.fractionFieldIn C) (InvariantIdeals.fractionFieldIn C') := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : FiniteDimensional (InvariantIdeals.fractionFieldIn C) (InvariantIdeals.fractionFieldIn C') := by
    obtain ⟨A'', ⟨t'', ht''⟩, _, hfr'', -⟩ := hμdiv.2.2
    let ι : InvariantIdeals.fractionFieldIn C' →ₐ[InvariantIdeals.fractionFieldIn C] E :=
      { toRingHom := ((InvariantIdeals.fractionFieldIn C').val : InvariantIdeals.fractionFieldIn C' →+* E)
        commutes' := fun _ => rfl }
    have hint : ∀ x ∈ (t'' : Set (InvariantIdeals.fractionFieldIn C')), IsIntegral (InvariantIdeals.fractionFieldIn C) x := by
      intro x _
      have h1 : IsIntegral (InvariantIdeals.fractionFieldIn C) (ι x) := InvariantIdeals.isIntegral_of_isAlgebraic_of_le K (InvariantIdeals.fractionFieldIn C) hK hKC (x : E)
      exact (isIntegral_algHom_iff ι (fun u v huv => Subtype.ext huv)).1 h1
    haveI : FiniteDimensional (InvariantIdeals.fractionFieldIn C)
        (IntermediateField.adjoin (InvariantIdeals.fractionFieldIn C) (t'' : Set (InvariantIdeals.fractionFieldIn C'))) :=
      IntermediateField.finiteDimensional_adjoin hint
    have htop : IntermediateField.adjoin (InvariantIdeals.fractionFieldIn C) (t'' : Set (InvariantIdeals.fractionFieldIn C')) = ⊤ := by
      refine eq_top_iff.2 (fun x _ => ?_)
      obtain ⟨p, hp, q, hq, _, rfl⟩ := hfr'' x
      have hle : A'' ≤ (IntermediateField.adjoin (InvariantIdeals.fractionFieldIn C)
          (t'' : Set (InvariantIdeals.fractionFieldIn C'))).toSubalgebra.restrictScalars k := by
        rw [← ht'', Algebra.adjoin_le_iff]
        intro z hz
        exact IntermediateField.subset_adjoin (InvariantIdeals.fractionFieldIn C) _ hz
      exact (IntermediateField.adjoin (InvariantIdeals.fractionFieldIn C) (t'' : Set (InvariantIdeals.fractionFieldIn C'))).div_mem (hle hp) (hle hq)
    rw [htop] at this
    exact (IntermediateField.topEquiv (F := InvariantIdeals.fractionFieldIn C) (E := InvariantIdeals.fractionFieldIn C')).toLinearEquiv.finiteDimensional
  have hKfg := InvariantIdeals.top_fg_fractionFieldIn C hfg hnorm
  obtain ⟨e, he, ν₀, hdiv₀, hspec⟩ := Curves.GaloisCharts.exists_divisorial_restrict_eq_nsmul hKfg μ hμdiv
  have hval : ∀ (w : E) (hw1 : w ∈ InvariantIdeals.fractionFieldIn C) (hw2 : w ∈ InvariantIdeals.fractionFieldIn C'), μ ⟨w, hw2⟩ = e • ν₀ ⟨w, hw1⟩ :=
    fun w hw1 _ => hspec ⟨w, hw1⟩
  have hO : InvariantIdeals.valuationRingIn (InvariantIdeals.fractionFieldIn C) ν₀ ⊆ InvariantIdeals.valuationRingIn (InvariantIdeals.fractionFieldIn C') μ := by
    rintro w ⟨hw, hv⟩
    refine ⟨hfr hw, ?_⟩
    rw [hval w hw (hfr hw)]
    exact nsmul_nonneg hv e
  have hcent : InvariantIdeals.IsDivisorialCenteredOver (InvariantIdeals.fractionFieldIn C) C P ν₀ := by
    refine ⟨hdiv₀, fun x hx => ?_, fun x hx => ?_⟩
    · obtain ⟨h2, hv⟩ := hμ.2.1 x (hCC' hx)
      have h1 : x ∈ InvariantIdeals.fractionFieldIn C := InvariantIdeals.mem_fractionFieldIn_of_mem C hx
      refine ⟨h1, InvariantIdeals.nonneg_of_nsmul_nonneg_withTop he ?_⟩
      rw [← hval x h1 h2]; exact hv
    · obtain ⟨h2, hv⟩ := hμ.2.2 x hx
      have h1 : x ∈ InvariantIdeals.fractionFieldIn C := InvariantIdeals.mem_fractionFieldIn_of_mem C (hP hx)
      refine ⟨h1, InvariantIdeals.pos_of_nsmul_pos_withTop he ?_⟩
      rw [← hval x h1 h2]; exact hv
  have hL := (InvariantIdeals.lmu_finiteExtension k E K hK F (InvariantIdeals.fractionFieldIn C) (InvariantIdeals.fractionFieldIn C') hKC hfr ν₀ μ hdiv₀ hμdiv
    ⟨e, he, fun x => hspec x⟩).1
  intro θ hθ
  rw [hL] at hθ
  exact InvariantIdeals.derivationSpan_derivationSpan_subset _ _ _ _ hO (InvariantIdeals.mul_mem_valuationRingIn (InvariantIdeals.fractionFieldIn C') μ) (subset_refl _)
    (InvariantIdeals.derivationSpan_mono _ (hPG2 ν₀ hcent) hθ)

theorem idealOnChart_subset_of_le' (K : IntermediateField k E) (X : Model k K) (π : IdealSheaf k K) {A B : Subalgebra k E} (hAB : A ≤ B) :
    idealOnChart K X π A ⊆ idealOnChart K X π B := by
  rintro b ⟨hbA, hb⟩
  refine ⟨hAB hbA, fun Q hQ => ?_⟩
  have hdom := dominates_locE_comap hAB Q hQ
  have h1 := hb (Q.comap (Subalgebra.inclusion hAB)) (Ideal.IsPrime.comap _)
  have h2 := InvariantIdeals.spanIn_mono_ring hdom.1 h1
  refine (Submodule.span_mono ?_ : _ ≤ _) h2
  rintro _ ⟨f, ⟨R, hR, hlo, hf⟩, rfl⟩
  exact ⟨f, ⟨R, hR, ⟨hlo.1.trans hdom.1, hlo.2.trans hdom.2⟩, hf⟩, rfl⟩

theorem foliationLogDerivationExtensions_mem_derivationSpan_localizationAt_of_prime_over_centre [CharZero k] [IsAlgClosed k] [IsAlgClosed E] (K : IntermediateField k E)
    (hK : Algebra.IsAlgebraic K E) (F : Submodule K (Derivation k K K)) (A B : Subalgebra k E) (PA PB : Set E)
    (hAB : A ≤ B) (hfgA : A.FG) (hnormA : ∀ x ∈ InvariantIdeals.fractionFieldIn A, IsIntegral A x → x ∈ A)
    (hKA : K ≤ InvariantIdeals.fractionFieldIn A) (hPA : PA ⊆ A) (hPG2 : InvariantIdeals.LatticesInValuationSpans K F A PA) (hfgB : B.FG) (hPB : PB ⊆ B)
    (hP0 : ∃ f ∈ PB, f ≠ 0) (hPAB : PA ⊆ PB) (Q : Ideal B) (hQ : Q.IsPrime)
    (hPQ : ∀ f (hf : f ∈ B), f ∈ PB → (⟨f, hf⟩ : B) ∈ Q) (ν : AddValuation (InvariantIdeals.fractionFieldIn B) (WithTop ℤ))
    (hdiv : Statement.CompleteModels.IsDivisorial k ν) (hO : InvariantIdeals.valuationRingIn (InvariantIdeals.fractionFieldIn B) ν = (Desingularization.LogRegularModels.localizationAt B Q : Set E))
    (θ : Derivation k E E) (hθ : θ ∈ InvariantIdeals.foliationLogDerivationExtensions K F B PB) :
    θ ∈ InvariantIdeals.derivationSpan (Desingularization.LogRegularModels.localizationAt B Q : Set E) (InvariantIdeals.foliationLogDerivationExtensions K F A PA) := by
  have hLam := InvariantIdeals.foliationLogDerivationExtensions_subset_valuationLogDerivations K F B hfgB PB hPB hP0 Q hQ hPQ ν hdiv hO hθ
  have hθF := ((InvariantIdeals.mem_foliationLogDerivationExtensions_iff K F B PB θ).1 hθ).1
  have hcent : InvariantIdeals.IsDivisorialCenteredOver (InvariantIdeals.fractionFieldIn B) B PA ν := by
    refine ⟨hdiv, fun x hx => ?_, fun x hx => ?_⟩
    · rw [hO]; exact Presentation.le_locE B Q hx
    · exact ⟨InvariantIdeals.mem_fractionFieldIn_of_mem B (hAB (hPA hx)),
        InvariantIdeals.pos_of_mem_prime B Q hQ ν hO ⟨x, hAB (hPA hx)⟩ (hPQ x _ (hPAB hx))⟩
  rw [← hO]
  exact lmu_subset_derivationSpan_foliationLogDerivationExtensions_of_chart_le K hK F A B PA hAB hfgA hnormA hKA hPA hPG2 ν hcent ⟨hθF, hLam⟩

end Foliation.AllRanks.Global.Stages
