import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MonomialGeneratorsAtBoundary.OrbitNaturalData
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TorusOrbitGenerators.OrbitGrading

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses NNReal
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (FrameOverBase IsBase weightIdeal)

universe u

variable {Λ K K' : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field K'] [Algebra Λ K'] [Algebra K K']
  [IsScalarTower Λ K K']
variable (p : ℕ) [Fact p.Prime] {m : ℕ} {t : Fin m → Λ}
variable {F₀ : InvertibleBoundaryVariety Λ K 0 p t} {N l : ℕ} {X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K'} {V : PointSpace Λ K'} {R : Subalgebra Λ K'}
  (D : NaturalChartAtPoint p F₀ N X' V R)

theorem natCast_mem_span_monomial_naturalEquation : (p : D.S₁) ∈ Ideal.span {D.G.ι₁ D.c.C.monomial, D.G.FFn} := by
  have hx : D.G.ι₁ D.c.C.monomial ∈ Ideal.span ({D.G.ι₁ D.c.C.monomial, D.G.FFn} : Set D.S₁) :=
    Ideal.subset_span (by simp)
  have hF : D.G.FFn ∈ Ideal.span ({D.G.ι₁ D.c.C.monomial, D.G.FFn} : Set D.S₁) :=
    Ideal.subset_span (by simp)
  have hd : D.G.FFn - D.G.ι₁ (D.c.C.definingEquation p) ∈
      Ideal.span ({D.G.ι₁ D.c.C.monomial, D.G.FFn} : Set D.S₁) := by
    refine (Ideal.span_le.2 ?_) D.G.hFFmod
    rintro _ ⟨i, rfl⟩
    exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ hx)
  have e : (p : D.S₁) = D.G.FFn - (D.G.FFn - D.G.ι₁ (D.c.C.definingEquation p)) +
      D.G.ι₁ D.c.C.monomial * D.G.ι₁ D.c.C.g := by
    unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.definingEquation
    rw [map_sub, map_mul, map_natCast]
    ring
  rw [e]
  exact Ideal.add_mem _ (Ideal.sub_mem _ hF hd) (Ideal.mul_mem_right _ _ hx)

theorem span_natCast_monomial_pow_le_truncationIdeal (M₀ : ℕ) : Ideal.span {(p : D.S₁), D.G.ι₁ D.c.C.monomial} ^ M₀ ≤ truncationIdeal p D M₀ := by
  have h1 : Ideal.span {(p : D.S₁), D.G.ι₁ D.c.C.monomial} ≤ Ideal.span {D.G.ι₁ D.c.C.monomial, D.G.FFn} := by
    rw [Ideal.span_le]
    rintro _ (rfl | rfl)
    · exact natCast_mem_span_monomial_naturalEquation p D
    · exact Ideal.subset_span (by simp)
  refine (Ideal.pow_right_mono h1 M₀).trans ?_
  unfold truncationIdeal
  induction M₀ with
  | zero =>
    rw [pow_zero, pow_zero, Ideal.one_eq_top, top_le_iff]
    exact Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (by simp)) isUnit_one
  | succ M ih =>
    rw [pow_succ]
    refine Ideal.mul_le.2 fun x hx y hy => ?_
    obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.1 (ih hx)
    obtain ⟨a', b', rfl⟩ := Ideal.mem_span_pair.1 hy
    refine Ideal.mem_span_pair.2 ⟨a * a', a * D.G.ι₁ D.c.C.monomial ^ M * b' +
      b * (a' * D.G.ι₁ D.c.C.monomial + b' * D.G.FFn), ?_⟩
    rw [pow_succ]
    ring

theorem exists_mem_homogeneous_mul_sub_mem_truncationIdeal {w : Fin l → ℤ} {a : D.c.S} {z : D.S₁} {k₀ M₀ : ℕ} (ha : a ∈ D.𝒢.𝒜 w)
    (h : D.G.tS a * D.G.φ (Ideal.Quotient.mk (Ideal.span {D.G.FFn}) D.G.g) ^ k₀ -
      D.G.φ (Ideal.Quotient.mk (Ideal.span {D.G.FFn}) z) ∈ (adicIdeal p D.G.toNaturalPolydiscAlgebra).map D.G.φ ^ M₀) :
    ∃ z' ∈ D.𝒢₁.𝒜 w, ∃ m' k : ℕ, D.G.g ^ k * (z * D.G.g ^ m' - z' * D.G.g ^ k₀) ∈ truncationIdeal p D M₀ := by
  obtain ⟨z', hz', m', h'⟩ := D.htS w a ha M₀
  have h2 : D.G.φ (Ideal.Quotient.mk (Ideal.span {D.G.FFn}) (z * D.G.g ^ m' - z' * D.G.g ^ k₀)) ∈
      (adicIdeal p D.G.toNaturalPolydiscAlgebra).map D.G.φ ^ M₀ := by
    have h3 := Ideal.sub_mem _
      (Ideal.mul_mem_right (D.G.φ (Ideal.Quotient.mk (Ideal.span {D.G.FFn}) D.G.g) ^ k₀) _ h')
      (Ideal.mul_mem_right (D.G.φ (Ideal.Quotient.mk (Ideal.span {D.G.FFn}) D.G.g) ^ m') _ h)
    simp only [map_sub, map_mul, map_pow]
    convert h3 using 1
    ring
  obtain ⟨k, hk⟩ := D.G.loc.inj M₀ _ h2
  have hcc : adicIdeal p D.G.toNaturalPolydiscAlgebra = (Ideal.span ({(p : D.S₁), D.G.ι₁ D.c.C.monomial} : Set D.S₁)).map
      (Ideal.Quotient.mk (Ideal.span {D.G.FFn})) := by
    rw [Ideal.map_span, Set.image_pair, map_natCast]
    rfl
  rw [hcc, ← Ideal.map_pow, ← map_pow, ← map_mul] at hk
  obtain ⟨y, hy, hye⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 hk
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq.1 hye)
  refine ⟨z', hz', m', k, ?_⟩
  have e : D.G.g ^ k * (z * D.G.g ^ m' - z' * D.G.g ^ k₀) = y - c * D.G.FFn := by
    rw [hc]
    ring
  rw [e]
  exact Ideal.sub_mem _ (span_natCast_monomial_pow_le_truncationIdeal p D M₀ hy) (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TorusOrbitGenerators.OrbitGrading
