import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosureUnderRingMaps.IntegralClosureUnderRingMaps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralDependenceOverIdeals.IntegralDependenceOverIdeals
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.ReesAlgebraIntegrality.BaseChange
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.ReesAlgebraIntegrality.CoefficientSubmodule
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.TruncatedBigradedPresentation.BigradedFiltration
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.NormalizedBlowupBaseChange
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.NormalizedBlowupBaseChangeSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.IntrinsicSections
universe u

open Polynomial
open scoped nonZeroDivisors

section

section

variable {A : Type u} [CommRing A] (K : Type u) [CommRing K] [Algebra A K]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.integralClosureSubmodule (J : Ideal A) : Submodule A K := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.ReesAlgebraIntegrality.integralClosureFiltration (K := K) J ⊤).piece (1, 0)

variable {K}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.mem_integralClosureSubmodule_iff {J : Ideal A} {x : K} : x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.integralClosureSubmodule K J ↔ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralDependenceOverIdeals.IsIntegralOverIdealInAlgebra J x := by
  have h := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.ReesAlgebraIntegrality.integralClosureFiltration_isIntegralClosureReesFiltration (K := K) J ⊤).2 (1, 0)
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.integralClosureSubmodule, ← SetLike.mem_coe, h]
  simp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.isIntegral_of_isIntegralOverIdealInAlgebra {J : Ideal A} {x : K} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralDependenceOverIdeals.IsIntegralOverIdealInAlgebra J x) : IsIntegral A x := by
  obtain ⟨n, a, -, h⟩ := h
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.ReesAlgebraIntegrality.isIntegral_of_monic_equation a h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.mul_mem_integralClosureSubmodule {J : Ideal A} {b x : K} (hb : IsIntegral A b) (hx : x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.integralClosureSubmodule K J) : b * x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.integralClosureSubmodule K J := by
  have hb0 : b ∈ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.ReesAlgebraIntegrality.integralClosureFiltration (K := K) J ⊤).piece (0, 0) := by
    show IsIntegral _ (AddMonoidAlgebra.single (0, 0) b)
    exact (hb.map (AddMonoidAlgebra.singleZeroAlgHom : K →ₐ[A] AddMonoidAlgebra K (ℕ × ℕ))).tower_top
  exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.ReesAlgebraIntegrality.integralClosureFiltration (K := K) J ⊤).mul_mem (0, 0) (1, 0) b x hb0 hx

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.mul_mem_smul_integralClosureSubmodule {I J : Ideal A} {b x : K} (hb : IsIntegral A b) (hx : x ∈ I • _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.integralClosureSubmodule K J) :
    b * x ∈ I • _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.integralClosureSubmodule K J := by
  refine Submodule.smul_induction_on hx (fun a ha m hm => ?_) (fun x y hx hy => ?_)
  · rw [mul_smul_comm]
    exact Submodule.smul_mem_smul ha (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.mul_mem_integralClosureSubmodule hb hm)
  · rw [mul_add]; exact Submodule.add_mem _ hx hy

end

section

variable {A : Type u} [CommRing A]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.isIntegral_reesAlgebra_of_mem (J : Ideal A) {F : AddMonoidAlgebra (FractionRing A) (ℕ × ℕ)}
    (hF : F ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.ReesAlgebraIntegrality.bigradedReesAlgebra (A := integralClosure A (FractionRing A)) (FractionRing A)
      (J.map (algebraMap A (integralClosure A (FractionRing A)))) ⊤) :
    IsIntegral (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.ReesAlgebraIntegrality.bigradedReesAlgebra (A := A) (FractionRing A) J ⊤) F := by
  classical
  set Ab := integralClosure A (FractionRing A)
  set R := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.ReesAlgebraIntegrality.bigradedReesAlgebra (A := A) (FractionRing A) J ⊤
  have hsingle : ∀ (ν : ℕ × ℕ) (z : Ab), z ∈ (J ^ ν.1).map (algebraMap A Ab) →
      IsIntegral R (AddMonoidAlgebra.single ν (z : FractionRing A)) := by
    intro ν z hz
    induction hz using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨a, ha, rfl⟩ := hw
      have hmem : AddMonoidAlgebra.single ν (algebraMap A (FractionRing A) a) ∈ R := by
        intro μ
        rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
        split_ifs with h
        · subst h
          rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.ReesAlgebraIntegrality.mem_coefficientSubmodule]
          exact ⟨a, by rw [Ideal.top_pow, Ideal.mul_top]; exact ha, rfl⟩
        · exact Submodule.zero_mem _
      have : ((algebraMap A Ab a : Ab) : FractionRing A) = algebraMap A (FractionRing A) a := rfl
      rw [this]
      exact isIntegral_algebraMap (x := (⟨_, hmem⟩ : R))
    | zero => simpa using (isIntegral_zero : IsIntegral R (0 : AddMonoidAlgebra (FractionRing A) (ℕ × ℕ)))
    | add x y _ _ hx hy =>
      rw [Subalgebra.coe_add, AddMonoidAlgebra.single_add]; exact hx.add hy
    | smul c x _ hx =>
      rw [smul_eq_mul, Subalgebra.coe_mul]
      have hc : IsIntegral R (AddMonoidAlgebra.single (0 : ℕ × ℕ) (c : FractionRing A)) :=
        (c.2.map
          (AddMonoidAlgebra.singleZeroAlgHom : FractionRing A →ₐ[A] AddMonoidAlgebra (FractionRing A) (ℕ × ℕ))).tower_top
      have := hc.mul hx
      rwa [AddMonoidAlgebra.single_mul_single, zero_add] at this
  rw [← AddMonoidAlgebra.sum_coeff_single F]
  unfold Finsupp.sum
  refine Subalgebra.sum_mem (integralClosure R _) fun ν _ => ?_
  obtain ⟨z, hz, hzF⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.ReesAlgebraIntegrality.mem_coefficientSubmodule.1 (hF ν)
  rw [← hzF]
  refine hsingle ν z ?_
  rw [Ideal.top_pow, Ideal.mul_top, ← Ideal.map_pow] at hz
  exact hz

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.mem_idealIntegralClosure_map_iff (J : Ideal A) (y : integralClosure A (FractionRing A)) :
    y ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealBaseChange.idealIntegralClosure (J.map (algebraMap A (integralClosure A (FractionRing A)))) ↔
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralDependenceOverIdeals.IsIntegralOverIdealInAlgebra J (y : FractionRing A) := by
  constructor
  · intro hy
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.ReesAlgebraIntegrality.isIntegralOverIdealInAlgebra_self_iff] at hy
    obtain ⟨n, a, ha, h⟩ := hy
    have h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralDependenceOverIdeals.IsIntegralOverIdealInAlgebra (A := (integralClosure A (FractionRing A))) (K := FractionRing A) (J.map (algebraMap A (integralClosure A (FractionRing A)))) (y : FractionRing A) := by
      refine ⟨n, a, ha, ?_⟩
      have := congrArg (fun z : (integralClosure A (FractionRing A)) => (z : FractionRing A)) h
      simpa using this
    have h2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralDependenceOverIdeals.IsIntegralOverIdealInAlgebra (A := (integralClosure A (FractionRing A))) (K := FractionRing A)
        ((J.map (algebraMap A (integralClosure A (FractionRing A)))) ^ (1, 0).1 * (⊤ : Ideal (integralClosure A (FractionRing A))) ^ (1, 0).2) (y : FractionRing A) := by
      simpa using h1
    have h3 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.ReesAlgebraIntegrality.isIntegralOverIdealInAlgebra_iff_isIntegral_single.1 h2
    have h4 : IsIntegral (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.ReesAlgebraIntegrality.bigradedReesAlgebra (A := A) (FractionRing A) J ⊤)
        (AddMonoidAlgebra.single (1, 0) (y : FractionRing A)) :=
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.ReesAlgebraIntegrality.isIntegral_of_isIntegral_of_forall_isIntegral (S := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.ReesAlgebraIntegrality.bigradedReesAlgebra (A := (integralClosure A (FractionRing A))) (FractionRing A) (J.map (algebraMap A (integralClosure A (FractionRing A)))) ⊤).restrictScalars A)
        (fun F hF => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.isIntegral_reesAlgebra_of_mem J hF) h3
    have h5 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.ReesAlgebraIntegrality.isIntegralOverIdealInAlgebra_iff_isIntegral_single.2 h4
    simpa using h5
  · intro hy
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.ReesAlgebraIntegrality.isIntegralOverIdealInAlgebra_self_iff]
    obtain ⟨n, a, ha, h⟩ := hy
    refine ⟨n, fun i => algebraMap A (integralClosure A (FractionRing A)) (a i), fun i => ?_, ?_⟩
    · rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ (ha i)
    · apply Subtype.val_injective
      simpa using h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.mem_intrinsicSections_iff (I₀ K : Ideal A) (s d : ℕ) (x : A) :
    x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealBaseChange.intrinsicSections I₀ K s d ↔
      algebraMap A (FractionRing A) x ∈ (I₀ ^ s) • _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.integralClosureSubmodule (FractionRing A) (K ^ d) := by
  set Ab := integralClosure A (FractionRing A)
  set N := (I₀ ^ s) • _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.integralClosureSubmodule (FractionRing A) (K ^ d) with hN
  have hicl : ∀ y : Ab, y ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealBaseChange.idealIntegralClosure ((K.map (algebraMap A Ab)) ^ d) ↔ (y : FractionRing A) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.integralClosureSubmodule _ (K ^ d) := by
    intro y; rw [← Ideal.map_pow, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.mem_idealIntegralClosure_map_iff, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.mem_integralClosureSubmodule_iff]
  have hx : ((algebraMap A Ab x : Ab) : FractionRing A) = algebraMap A (FractionRing A) x := rfl
  let N' : Ideal Ab :=
    { carrier := {z | (z : FractionRing A) ∈ N}
      add_mem' := fun {a b} ha hb => by
        show ((a + b : Ab) : FractionRing A) ∈ N
        rw [Subalgebra.coe_add]; exact N.add_mem ha hb
      zero_mem' := by
        show ((0 : Ab) : FractionRing A) ∈ N
        rw [Subalgebra.coe_zero]; exact N.zero_mem
      smul_mem' := fun c z hz => by
        show ((c * z : Ab) : FractionRing A) ∈ N
        rw [Subalgebra.coe_mul]
        exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.mul_mem_smul_integralClosureSubmodule c.2 hz }
  have hmemN' : ∀ z : Ab, z ∈ N' ↔ (z : FractionRing A) ∈ N := fun z => Iff.rfl
  show algebraMap A Ab x ∈ (I₀.map (algebraMap A Ab)) ^ s * Ideal.span (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealBaseChange.idealIntegralClosure ((K.map (algebraMap A Ab)) ^ d)) ↔ _
  constructor
  · intro h
    have hle : (I₀.map (algebraMap A Ab)) ^ s * Ideal.span (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealBaseChange.idealIntegralClosure ((K.map (algebraMap A Ab)) ^ d)) ≤ N' := by
      rw [← Ideal.map_pow]
      refine Ideal.mul_le.2 fun r hr p hp => ?_
      have hpm : (p : FractionRing A) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.integralClosureSubmodule _ (K ^ d) := by
        induction hp using Submodule.span_induction with
        | mem z hz => exact (hicl z).1 hz
        | zero => simp
        | add a b _ _ ha hb => rw [Subalgebra.coe_add]; exact Submodule.add_mem _ ha hb
        | smul c z _ hz =>
          rw [smul_eq_mul, Subalgebra.coe_mul]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.mul_mem_integralClosureSubmodule c.2 hz
      induction hr using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨a, ha, rfl⟩ := hw
        rw [hmemN', Subalgebra.coe_mul]
        have : ((algebraMap A Ab a : Ab) : FractionRing A) = algebraMap A (FractionRing A) a := rfl
        rw [this, ← Algebra.smul_def]
        exact Submodule.smul_mem_smul ha hpm
      | zero => rw [zero_mul]; exact N'.zero_mem
      | add a b _ _ ha hb => rw [add_mul]; exact N'.add_mem ha hb
      | smul c z _ hz => rw [smul_eq_mul, mul_assoc]; exact N'.mul_mem_left c hz
    have := (hmemN' _).1 (hle h)
    rwa [hx] at this
  · intro h
    have key : ∀ q ∈ N, ∃ z ∈ (I₀.map (algebraMap A Ab)) ^ s * Ideal.span (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealBaseChange.idealIntegralClosure ((K.map (algebraMap A Ab)) ^ d)),
        (z : FractionRing A) = q := by
      intro q hq
      refine Submodule.smul_induction_on hq (fun a ha m hm => ?_) (fun a b ha hb => ?_)
      · have hmi : IsIntegral A m := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.isIntegral_of_isIntegralOverIdealInAlgebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.mem_integralClosureSubmodule_iff.1 hm)
        let mb : Ab := ⟨m, hmi⟩
        have hmb : mb ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealBaseChange.idealIntegralClosure ((K.map (algebraMap A Ab)) ^ d) := (hicl mb).2 hm
        refine ⟨algebraMap A Ab a * mb, Ideal.mul_mem_mul ?_ (Ideal.subset_span hmb), ?_⟩
        · rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ ha
        · rw [Subalgebra.coe_mul, Algebra.smul_def]; rfl
      · obtain ⟨z₁, hz₁, e₁⟩ := ha
        obtain ⟨z₂, hz₂, e₂⟩ := hb
        exact ⟨z₁ + z₂, Ideal.add_mem _ hz₁ hz₂, by rw [Subalgebra.coe_add, e₁, e₂]⟩
    obtain ⟨z, hz, e⟩ := key _ h
    have : z = algebraMap A Ab x := Subtype.val_injective (by rw [e, ← hx])
    rwa [← this]

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.IntrinsicSections
