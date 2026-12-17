import Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroParts
import Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.Components
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodesAndSteps
import Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.TauTwist
import Desingularization.FunctorialResolution.LocalCanonicalChains
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroTransfer.NormalizedBlowupTransfer
universe u

section

open AddMonoidAlgebra

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}

noncomputable def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroTransfer.augmentation (K : Type u) [Field K] (r : ℕ) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r →ₐ[K] K :=
  AddMonoidAlgebra.lift K K (Fin r → ℤ) 1

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroTransfer.augmentation_single (n : Fin r → ℤ) (c : K) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroTransfer.augmentation K r (single n c) = c := by
  simp [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroTransfer.augmentation]

end

section

open AddMonoidAlgebra

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.image_normalizedBlowup_eq_degreeZeroPart_of_mem (k : Type u) [Field k] (A : Type u) [CommRing A] [IsDomain A] [Algebra k (FractionRing A)]
    (r : ℕ) (X : Subalgebra A (FractionRing A)) (G : Set (FractionRing A)) (g : FractionRing A)
    (hk : ∀ c : k, algebraMap k (FractionRing A) c ∈ X) :
    (fun x => (AddMonoidAlgebra.single 0 x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) '' (_root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra (X : Set (FractionRing A)) G g : Set _) =
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.integralClosureInLaurent (Algebra.adjoin k ((fun x => (AddMonoidAlgebra.single 0 x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) ''
        ((X : Set (FractionRing A)) ∪ (fun y => y * g⁻¹) '' G)))) := by
  set S : Set (FractionRing A) := (X : Set (FractionRing A)) ∪ (fun y => y * g⁻¹) '' G with hSdef
  have hnbl : _root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra (X : Set (FractionRing A)) G g = _root_.Desingularization.FunctorialResolution.integralClosureSubalgebra S := by
    unfold _root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra
    rw [Ring.inverse_eq_inv']
  rw [hnbl]
  set B : Subalgebra A (FractionRing A) := Algebra.adjoin A S with hBdef
  set S' : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) :=
    Algebra.adjoin k ((fun x => (single 0 x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) '' S) with hS'def
  let ι0 : FractionRing A →+* _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r := AddMonoidAlgebra.singleZeroRingHom
  have hι0 : ∀ x, ι0 x = single 0 x := fun _ => rfl
  let ε : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r →+* FractionRing A := (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroTransfer.augmentation (FractionRing A) r).toRingHom
  have hε : ∀ x, ε (single 0 x) = x := fun x => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroTransfer.augmentation_single 0 x
  have hB : ∀ b ∈ B, ι0 b ∈ S' := by
    intro b hb
    induction hb using Algebra.adjoin_induction with
    | mem x hx => exact Algebra.subset_adjoin ⟨x, hx, rfl⟩
    | algebraMap a =>
      exact Algebra.subset_adjoin ⟨_, Or.inl (X.algebraMap_mem a), rfl⟩
    | add x y _ _ hx hy => rw [map_add]; exact S'.add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact S'.mul_mem hx hy
  have hS' : ∀ y ∈ S', ε y ∈ B := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem x hx =>
      refine hx.elim fun z hz => ?_
      rw [← hz.2, hε]
      exact Algebra.subset_adjoin hz.1
    | algebraMap c =>
      have e : ε (algebraMap k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) c) = algebraMap k (FractionRing A) c := by
        rw [AddMonoidAlgebra.coe_algebraMap]
        exact hε _
      rw [e]
      exact Algebra.subset_adjoin (Or.inl (hk c))
    | add x y _ _ hx hy => rw [map_add]; exact B.add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact B.mul_mem hx hy
  let φ : B →+* S' := RingHom.codRestrict (ι0.comp B.val.toRingHom) S' (fun b => hB b.1 b.2)
  let ψ : S' →+* B := RingHom.codRestrict (ε.comp S'.val.toRingHom) B (fun y => hS' y.1 y.2)
  ext y
  constructor
  · intro hy
    refine hy.elim fun x hx => ?_
    rw [← hx.2]
    have hxi : IsIntegral B x := hx.1
    have hyi : IsIntegral S' (ι0 x) :=
      IsIntegral.map_of_comp_eq φ ι0 (RingHom.ext fun _ => rfl) hxi
    exact Algebra.mem_inf.2 ⟨hyi, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.single_zero_mem_constants x⟩
  · intro hy
    have hy2 := Algebra.mem_inf.1 hy
    have hyi : IsIntegral S' y := hy2.1
    have hy0 : y = single 0 (ε y) := by
      have h := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.eq_component_of_homogeneous y 0 (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.homogeneous_zero_of_mem_constants hy2.2)
      have h2 : ε y = y.coeff 0 := by
        conv_lhs => rw [h]
        exact hε _
      rw [h2]; exact h
    have hxi : IsIntegral B (ε y) :=
      IsIntegral.map_of_comp_eq ψ ε (RingHom.ext fun _ => rfl) hyi
    exact ⟨ε y, hxi, hy0.symm⟩

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.image_normalizedBlowup_eq_degreeZeroPart : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupTransfer.{u} := by
  intro k _ A _ _ _ r hkA X G g _
  refine _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.image_normalizedBlowup_eq_degreeZeroPart_of_mem k A r X G g fun c => ?_
  refine (hkA c).elim fun a ha => ?_
  rw [← ha]
  exact X.algebraMap_mem a

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroTransfer.NormalizedBlowupTransfer
