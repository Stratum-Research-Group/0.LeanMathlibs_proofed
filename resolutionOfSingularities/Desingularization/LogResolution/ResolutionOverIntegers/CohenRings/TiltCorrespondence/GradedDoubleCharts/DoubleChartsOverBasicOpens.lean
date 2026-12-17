import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.GradedDoubleChart
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.HomogeneousPrincipalOpensBasis
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.SpecOfAwayChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalizationAtPoint
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.TorsorProductCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltedDoubleChart

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (PresentationRing monomialX torusWeight extendWeight IsBoundaryConnected HasHomogeneousPrincipalNeighbourhoods adjoinInverse)

universe u

section

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem adjoinInverse_eq_away (A : Subalgebra k K) (h : K) : adjoinInverse A h = Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away A h := rfl

theorem away_eq_adjoinInverse (A : Subalgebra k K) (h : K) : Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.adjoinInverse A h = Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away A h := rfl

theorem mem_spec_of_le_of_spec_subset {A' AA R : Subalgebra k K} (hsub : spec A' ⊆ spec AA) (hR : R ∈ spec AA) (hle : A' ≤ R) :
    R ∈ spec A' := by
  have hloc : IsLocalSubalgebra R := (NormalAffineChart.mem_spec_iff.1 hR).1
  obtain ⟨R₀, ⟨hR₀, hdom⟩, -⟩ := NormalAffineChart.existsUnique_mem_spec_dominates hloc hle
  have hR₀AA := hsub hR₀
  have e : R = R₀ := by
    refine NormalAffineChart.eq_of_mem_spec_of_isUnitIn_iff hR hR₀AA fun a => ⟨fun hu => ?_, fun hu => ?_⟩
    · by_contra hn
      have hn' : (a : K) ∈ nonUnitsIn R₀ := ⟨NormalAffineChart.le_of_mem_spec hR₀AA a.2, hn⟩
      exact (hdom.2 hn').2 hu
    · exact ⟨hdom.1 hu.1, hu.2.1, hdom.1 hu.2.2⟩
  rw [e]
  exact hR₀

theorem adjoinInverse_le_mul_right {A : Subalgebra k K} {h g : K} (hg : g ∈ A) (h0 : h * g ≠ 0) :
    adjoinInverse A h ≤ adjoinInverse A (h * g) := by
  rw [adjoinInverse, Algebra.adjoin_le_iff]
  rintro x (hx | hx)
  · exact Algebra.subset_adjoin (Or.inl hx)
  · rw [Set.mem_singleton_iff] at hx
    have hg0 : g ≠ 0 := right_ne_zero_of_mul h0
    have e : h⁻¹ = g * (h * g)⁻¹ := by
      rw [mul_inv, mul_left_comm, mul_inv_cancel₀ hg0, mul_one]
    rw [hx, e]
    exact mul_mem (Algebra.subset_adjoin (Or.inl hg)) (Algebra.subset_adjoin (Or.inr rfl))

theorem adjoinInverse_le_mul_left {A : Subalgebra k K} {h g : K} (hg : g ∈ A) (h0 : g * h ≠ 0) :
    adjoinInverse A h ≤ adjoinInverse A (g * h) := by
  rw [mul_comm] at h0 ⊢
  exact adjoinInverse_le_mul_right hg h0

theorem one_mem_spanIn_of_isUnitIn {R : Subalgebra k K} {x : K} (hu : IsUnitIn R x) : (1 : K) ∈ spanIn R {x} := by
  show (1 : K) ∈ Submodule.span R {x}
  have := Submodule.smul_mem (Submodule.span R {x}) (⟨x⁻¹, hu.2.2⟩ : R) (Submodule.subset_span (Set.mem_singleton x))
  simp only [Subalgebra.smul_def, smul_eq_mul] at this
  rwa [inv_mul_cancel₀ hu.2.1] at this

theorem isUnitIn_of_one_mem_spanIn {R : Subalgebra k K} {x : K} (hx : x ∈ R) (h1 : (1 : K) ∈ spanIn R {x}) : IsUnitIn R x := by
  have h1' : (1 : K) ∈ Submodule.span R {x} := h1
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h1'
  simp only [Subalgebra.smul_def, smul_eq_mul] at ha
  have hx0 : x ≠ 0 := by rintro rfl; simp at ha
  refine ⟨hx, hx0, ?_⟩
  rw [← eq_inv_of_mul_eq_one_left ha]
  exact a.2

theorem quotient_mk_ne_zero_of_isUnitIn {A R : Subalgebra k K} (hAR : A ≤ R) {x a : A} (hu : IsUnitIn R (a : K))
    (hbd : (1 : K) ∉ spanIn R {(x : K)}) : Ideal.Quotient.mk (Ideal.span {x}) a ≠ 0 := by
  intro h0
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton'] at h0
  obtain ⟨c, hc⟩ := h0
  apply hbd
  have hmem : (a : K)⁻¹ * (c : K) ∈ R := mul_mem hu.2.2 (hAR c.2)
  have hac : (c : K) * (x : K) = a := by rw [← hc]; rfl
  have e : (1 : K) = ((a : K)⁻¹ * c) * x := by rw [mul_assoc, hac, inv_mul_cancel₀ hu.2.1]
  show (1 : K) ∈ Submodule.span R {(x : K)}
  have := Submodule.smul_mem (Submodule.span R {(x : K)}) (⟨_, hmem⟩ : R)
    (Submodule.subset_span (Set.mem_singleton (x : K)))
  simp only [Subalgebra.smul_def, smul_eq_mul] at this
  rwa [← e] at this

end

section

variable {p : ℕ} [Fact p.Prime]

def IsTiltedAffinePair {Λ : Type u} [CommRing Λ] {κ : Type u} [Field κ] (red : Λ →+* κ) {m : ℕ} (t : Fin m → Λ)
    {K₃ Kb : Type u} [Field K₃] [Algebra Λ K₃] [Field Kb] [Algebra κ Kb] {jj r : ℕ}
    (F₃ : EquivariantBoundaryVariety Λ K₃ (jj + r)) (Fb : EquivariantBoundaryVariety κ Kb (jj + r)) (AA : Subalgebra Λ K₃)
    (AAb : Subalgebra κ Kb) (α : Fin r → ℕ) (X : Fin r → AA) (Xb : Fin r → AAb)
    (eκ : AA ⧸ Ideal.span {∏ i, X i ^ α i} ≃+* AAb ⧸ Ideal.span {∏ i, Xb i ^ α i}) : Prop :=
  Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart AA ∧ F₃.X = spec AA ∧ F₃.p = p ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundaryContainsParameters F₃ t ∧ F₃.G.IsHomogeneous AA ∧
  (∀ R ∈ F₃.X, IsStrictNormalCrossingsPrincipal (pullback F₃.X F₃.π) R) ∧ (∀ i, 1 ≤ α i) ∧
  (∀ R ∈ F₃.X, pullback F₃.X F₃.π R = spanIn R {∏ i, ((X i : AA) : K₃) ^ α i}) ∧
  (∀ i, ((X i : AA) : K₃) ∈ F₃.G.pc (torusWeight jj r i)) ∧
  Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart AAb ∧ Fb.X = spec AAb ∧ Fb.p = p ∧ Fb.G.IsHomogeneous AAb ∧ (∀ R ∈ Fb.X, IsStrictNormalCrossingsPrincipal (pullback Fb.X Fb.π) R) ∧
  (∀ R ∈ Fb.X, pullback Fb.X Fb.π R = spanIn R {∏ i, ((Xb i : AAb) : Kb) ^ α i}) ∧
  (∀ i, ((Xb i : AAb) : Kb) ∈ Fb.G.pc (torusWeight jj r i)) ∧
  (∀ i, eκ (Ideal.Quotient.mk _ (X i)) = Ideal.Quotient.mk _ (Xb i)) ∧
  (∀ c : Λ, eκ (Ideal.Quotient.mk _ (algebraMap Λ AA c)) = Ideal.Quotient.mk _ (algebraMap κ AAb (red c))) ∧
  (∀ (g : Fin (jj + r) → ℤ) (a : AA), (a : K₃) ∈ F₃.G.pc g →
    ∃ b : AAb, (b : Kb) ∈ Fb.G.pc g ∧ eκ (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ b) ∧
  (∀ (g : Fin (jj + r) → ℤ) (b : AAb), (b : Kb) ∈ Fb.G.pc g →
    ∃ a : AA, (a : K₃) ∈ F₃.G.pc g ∧ eκ (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ b)

def IsDoubleChartOverBasicOpen {Λ K₃ κ Kb : Type u} [CommRing Λ] [Field K₃] [Algebra Λ K₃] [Field κ] [Field Kb] [Algebra κ Kb] {n r : ℕ}
    (F₃ : EquivariantBoundaryVariety Λ K₃ n) (Fb : EquivariantBoundaryVariety κ Kb n) (AA : Subalgebra Λ K₃) (AAb : Subalgebra κ Kb) (α : Fin r → ℕ)
    (X : Fin r → AA) (Xb : Fin r → AAb)
    (eκ : AA ⧸ Ideal.span {∏ i, X i ^ α i} ≃+* AAb ⧸ Ideal.span {∏ i, Xb i ^ α i}) (g : AA) (hb : AAb)
    (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K₃ κ Kb) : Prop :=
  IsDoubleChartOfTilt AA AAb α X Xb eκ D ∧ D.R = adjoinInverse AA (g : K₃) ∧ D.Rb = adjoinInverse AAb (hb : Kb) ∧
  F₃.G.IsHomogeneous D.R ∧ Fb.G.IsHomogeneous D.Rb ∧
  ∃ 𝒢 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GradedChart (p := p) D.C n, IsGradedChartMap 𝒢 F₃.G D.R (D.C.definingEquation p) D.ι ∧
    ∃ xb : Fin D.n → D.Rb, (∀ l, D.ιb (xb l) = Ideal.Quotient.mk _ (D.C.coord l)) ∧
      ∀ l, ((xb l : D.Rb) : Kb) ∈ Fb.G.pc (𝒢.wt l)

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltedDoubleChart
