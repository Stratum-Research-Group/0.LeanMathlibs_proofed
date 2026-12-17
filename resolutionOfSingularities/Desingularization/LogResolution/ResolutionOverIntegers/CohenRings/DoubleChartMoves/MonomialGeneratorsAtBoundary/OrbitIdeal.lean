import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MonomialGeneratorsAtBoundary.TruncationIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.CompletionIdealRefinement
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.BaseElementsUnitDenominator
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TorusOrbitGenerators.OrbitIdeal

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses NNReal DirectSum
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (FrameOverBase IsBase weightIdeal)

universe u

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] {p : ℕ} [Fact p.Prime]

theorem isUnitIn_localization_iff_not_mem {A : Subalgebra Λ K} {q : Ideal A} (hq : q.IsPrime) (a : A) : IsUnitIn (localizationAt A q) (a : K) ↔ a ∉ q := by
  constructor
  · rintro ⟨-, h0, hi⟩ ha
    obtain ⟨c, b, hb, e⟩ := (Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TrivialSeminorm.mem_localizationAt_iff hq).1 hi
    have hb0 : (b : K) ≠ 0 := fun h => hb (by rw [show b = 0 from Subtype.ext h]; exact q.zero_mem)
    have : b = a * c := Subtype.ext (by
      rw [Subalgebra.coe_mul]
      rw [eq_div_iff hb0] at e
      rw [← e, ← mul_assoc, mul_inv_cancel₀ h0, one_mul])
    exact hb (this ▸ q.mul_mem_right _ ha)
  · intro ha
    exact ⟨Algebra.subset_adjoin (Or.inl a.2), fun h => ha (by rw [show a = 0 from Subtype.ext h]; exact q.zero_mem),
      Algebra.subset_adjoin (Or.inr ⟨a, ha, rfl⟩)⟩

variable {π : IdealSheaf Λ K} {U : PointSpace Λ K} (c : ZariskiChart p π U) (Io : Finset (Fin c.n))

def orbitIdeal : Ideal c.A := Ideal.span ((fun i => c.xA i) '' (Io : Set (Fin c.n)))

noncomputable def orbitIdealAmbient : Ideal c.S := Ideal.span ((fun i => c.C.coord i) '' (Io : Set (Fin c.n)))

noncomputable def orbitIdealQuotient : Ideal (c.S ⧸ Ideal.span {c.C.definingEquation p}) := (orbitIdealAmbient c Io).map (Ideal.Quotient.mk _)

theorem exists_sub_toQuotient_eq_mk_monomial_mul (y : c.S ⧸ Ideal.span {c.C.definingEquation p}) :
    ∃ (r : c.A) (z : c.S), y - c.fch.ι r = Ideal.Quotient.mk _ (c.C.monomial * z) := by
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨r, z, h⟩ := (c.fch.modπ 1).1 s
  exact ⟨r, z, by rw [h, pow_one]⟩

variable {Io}

theorem prod_pow_exponent_mem_span_image {B : Type*} [CommRing B] (hxs : c.C.xs ⊆ Io) (f : Fin c.n → B) :
    ∏ i, f i ^ c.C.α i ∈ Ideal.span (f '' (Io : Set (Fin c.n))) := by
  obtain ⟨i, hi⟩ := c.C.xs_ne
  obtain ⟨w, hw⟩ : f i ∣ ∏ i, f i ^ c.C.α i := (dvd_pow_self _ (Nat.one_le_iff_ne_zero.1 (c.C.α_pos i hi))).trans
    (Finset.dvd_prod_of_mem (fun i => f i ^ c.C.α i) (Finset.mem_univ i))
  rw [hw]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, hxs hi, rfl⟩)

theorem mk_monomial_mul_mem_orbitIdealQuotient (hxs : c.C.xs ⊆ Io) (z : c.S) : Ideal.Quotient.mk _ (c.C.monomial * z) ∈ orbitIdealQuotient c Io :=
  Ideal.mem_map_of_mem _ (Ideal.mul_mem_right _ _ (prod_pow_exponent_mem_span_image c hxs c.C.coord))

theorem toQuotient_mem_orbitIdealQuotient {r : c.A} (hr : r ∈ orbitIdeal c Io) : c.fch.ι r ∈ orbitIdealQuotient c Io := by
  have : orbitIdeal c Io ≤ (orbitIdealQuotient c Io).comap c.fch.ι := by
    unfold orbitIdeal
    rw [Ideal.span_le]
    rintro _ ⟨i, hi, rfl⟩
    show c.fch.ι (c.xA i) ∈ orbitIdealQuotient c Io
    rw [c.hx]
    exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨i, hi, rfl⟩)
  exact this hr

theorem mem_of_toQuotient_mem_orbitIdealQuotient (hxs : c.C.xs ⊆ Io) {r : c.A} (hr : c.fch.ι r ∈ orbitIdealQuotient c Io) : r ∈ orbitIdeal c Io := by
  have key : ∀ s ∈ orbitIdealAmbient c Io, ∃ r' ∈ orbitIdeal c Io, ∃ z : c.S,
      Ideal.Quotient.mk (Ideal.span {c.C.definingEquation p}) s - c.fch.ι r' = Ideal.Quotient.mk _ (c.C.monomial * z) := by
    intro s hs
    induction hs using Submodule.span_induction with
    | mem s hs =>
      obtain ⟨i, hi, rfl⟩ := hs
      exact ⟨c.xA i, Ideal.subset_span ⟨i, hi, rfl⟩, 0, by rw [c.hx, mul_zero, map_zero, sub_self]⟩
    | zero => exact ⟨0, Ideal.zero_mem _, 0, by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨r₁, h₁, z₁, e₁⟩ := ha
      obtain ⟨r₂, h₂, z₂, e₂⟩ := hb
      exact ⟨r₁ + r₂, Ideal.add_mem _ h₁ h₂, z₁ + z₂, by
        rw [mul_add, map_add, map_add, map_add, ← e₁, ← e₂]; ring⟩
    | smul a b _ hb =>
      obtain ⟨r₁, h₁, z₁, e₁⟩ := hb
      obtain ⟨r₂, z₂, e₂⟩ := exists_sub_toQuotient_eq_mk_monomial_mul c (Ideal.Quotient.mk _ a)
      obtain ⟨s₁, hs₁⟩ := Ideal.Quotient.mk_surjective (c.fch.ι r₁)
      refine ⟨r₂ * r₁, Ideal.mul_mem_left _ _ h₁, a * z₁ + z₂ * s₁, ?_⟩
      simp only [smul_eq_mul, map_mul, map_add] at e₁ e₂ ⊢
      rw [hs₁]
      linear_combination (Ideal.Quotient.mk (Ideal.span {c.C.definingEquation p}) a) * e₁ + c.fch.ι r₁ * e₂
  obtain ⟨s, hs, e⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 hr
  obtain ⟨r', hr', z, e'⟩ := key s hs
  have h1 : r - r' ∈ Ideal.span {∏ i, c.xA i ^ c.C.α i} ^ 1 :=
    (c.fch.modπ 1).2 _ ⟨z, by rw [map_sub, ← e, e', pow_one]⟩
  rw [pow_one] at h1
  have h2 : r - r' ∈ orbitIdeal c Io := (Ideal.span_le.2 (Set.singleton_subset_iff.2 (prod_pow_exponent_mem_span_image c hxs c.xA))) h1
  simpa using Ideal.add_mem _ h2 hr'

theorem exists_not_mem_sub_toQuotient_eq_of_sub_unit_pow_mem (hxs : c.C.xs ⊆ Io) {q : Ideal c.A} (hq : q.IsPrime) (hI : orbitIdeal c Io ≤ q)
    {u y : c.S ⧸ Ideal.span {c.C.definingEquation p}} (hu : IsUnit u) (n : ℕ) (h : y - u ^ n ∈ orbitIdealQuotient c Io) :
    ∃ a : c.A, a ∉ q ∧ ∃ z : c.S, y - c.fch.ι a = Ideal.Quotient.mk _ (c.C.monomial * z) := by
  obtain ⟨a, z, e⟩ := exists_sub_toQuotient_eq_mk_monomial_mul c y
  obtain ⟨v, hv⟩ := (hu.pow n).exists_right_inv
  obtain ⟨b, z', e'⟩ := exists_sub_toQuotient_eq_mk_monomial_mul c v
  refine ⟨a, fun ha => ?_, z, e⟩
  have h1 : c.fch.ι (a * b - 1) ∈ orbitIdealQuotient c Io := by
    have e1 : c.fch.ι (a * b - 1) = (y - u ^ n) * v - (y - c.fch.ι a) * v - c.fch.ι a * (v - c.fch.ι b) := by
      rw [map_sub, map_mul, map_one]; linear_combination hv
    rw [e1, e, e']
    exact Ideal.sub_mem _ (Ideal.sub_mem _ (Ideal.mul_mem_right _ _ h) (Ideal.mul_mem_right _ _ (mk_monomial_mul_mem_orbitIdealQuotient c hxs z)))
      (Ideal.mul_mem_left _ _ (mk_monomial_mul_mem_orbitIdealQuotient c hxs z'))
  have h2 := q.sub_mem (q.mul_mem_right b ha) (hI (mem_of_toQuotient_mem_orbitIdealQuotient c hxs h1))
  rw [sub_sub_cancel] at h2
  exact hq.ne_top ((Ideal.eq_top_iff_one q).2 h2)

end

section
variable {Λ K K' : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field K'] [Algebra Λ K'] [Algebra K K']
  [IsScalarTower Λ K K']
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {t : Fin m → Λ}
variable {F₀ : InvertibleBoundaryVariety Λ K 0 p t} {N l : ℕ} {X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K'} {V : PointSpace Λ K'} {R : Subalgebra Λ K'}
  (D : NaturalChartAtPoint p F₀ N X' V R)

theorem one_mem_homogeneous_zero : (1 : D.c.S) ∈ D.𝒢.𝒜 0 := D.𝒢.closed _ _ fun M => by
  obtain ⟨s, hs, h⟩ := (D.𝒢.graded M).toGradedMonoid.toGradedOne.one_mem
  exact ⟨s, hs, Ideal.Quotient.eq.1 (by simpa using h.symm)⟩

theorem exists_homogeneous_sub_chartMap_mem (w : Fin l → ℤ) (z : D.S₁) (hz : z ∈ D.𝒢₁.𝒜 w) : ∃ s ∈ D.𝒢.𝒜 w,
    z - D.G.ι₁ s ∈ Ideal.span (Set.range D.G.bv) ⊔ Ideal.span {(p : D.S₁), D.G.ι₁ D.c.C.monomial} := by
  obtain ⟨y, hy⟩ := D.G.c3 1 z
  have hb : ∀ y : MvPolynomial (Fin D.cB.n) D.c.S, MvPolynomial.eval₂Hom D.G.ι₁ D.G.bv y -
      D.G.ι₁ (MvPolynomial.constantCoeff y) ∈ Ideal.span (Set.range D.G.bv) := by
    intro y
    induction y using MvPolynomial.induction_on with
    | C a => simp
    | add a b ha hb =>
      have := Ideal.add_mem _ ha hb
      simp only [map_add]
      convert this using 1
      ring
    | mul_X a i _ =>
      simp only [map_mul, MvPolynomial.constantCoeff_X, MvPolynomial.eval₂Hom_X', map_zero, mul_zero, sub_zero]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
  set I₁ : Ideal D.S₁ := Ideal.span {(p : D.S₁), D.G.ι₁ D.c.C.monomial} with hI₁
  have hle : D.c.C.completionIdeal ^ 1 ≤ (I₁ ^ 1).comap D.G.ι₁ := by
    rw [pow_one, pow_one]
    unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.completionIdeal
    rw [Ideal.span_le]
    rintro _ (rfl | rfl)
    · show D.G.ι₁ _ ∈ I₁
      rw [map_natCast]; exact Ideal.subset_span (by simp)
    · exact Ideal.subset_span (by simp)
  let 𝒜 := fun l => (D.𝒢.𝒜 l).map (Ideal.Quotient.mk (D.c.C.completionIdeal ^ 1)).toAddMonoidHom
  let ℬ := fun l => (D.𝒢₁.𝒜 l).map (Ideal.Quotient.mk (I₁ ^ 1)).toAddMonoidHom
  letI : GradedRing 𝒜 := D.𝒢.graded 1
  letI : GradedRing ℬ := D.𝒢₁.graded 1
  let ib := Ideal.quotientMap (I₁ ^ 1) D.G.ι₁ hle
  have hcomp : ∀ x, ∃ s ∈ D.𝒢.𝒜 w, (decompose ℬ (ib x) w : D.S₁ ⧸ I₁ ^ 1) = Ideal.Quotient.mk _ (D.G.ι₁ s) := by
    intro x
    refine DirectSum.Decomposition.inductionOn 𝒜 (motive := fun x => ∃ s ∈ D.𝒢.𝒜 w,
      (decompose ℬ (ib x) w : D.S₁ ⧸ I₁ ^ 1) = Ideal.Quotient.mk _ (D.G.ι₁ s)) ⟨0, zero_mem _, by simp⟩ ?_ ?_ x
    · rintro d ⟨_, s, hs, rfl⟩
      have hm : Ideal.Quotient.mk (I₁ ^ 1) (D.G.ι₁ s) ∈ ℬ d := ⟨_, D.hι₁ d s hs, rfl⟩
      change ∃ s' ∈ D.𝒢.𝒜 w, (decompose ℬ (Ideal.Quotient.mk (I₁ ^ 1) (D.G.ι₁ s)) w : D.S₁ ⧸ I₁ ^ 1) = _
      by_cases e : d = w
      · subst e; exact ⟨s, hs, decompose_of_mem_same ℬ hm⟩
      · exact ⟨0, zero_mem _, by rw [decompose_of_mem_ne ℬ hm e, map_zero, map_zero]⟩
    · rintro a b ⟨s₁, h₁, e₁⟩ ⟨s₂, h₂, e₂⟩
      exact ⟨s₁ + s₂, add_mem h₁ h₂, by
        rw [map_add, decompose_add, DirectSum.add_apply, AddSubgroup.coe_add, e₁, e₂, map_add, map_add]⟩
  obtain ⟨s, hs, es⟩ := hcomp (Ideal.Quotient.mk _ (MvPolynomial.constantCoeff y))
  have hB : ((Ideal.span (Set.range D.G.bv)).map (Ideal.Quotient.mk (I₁ ^ 1))).IsHomogeneous ℬ := by
    rw [Ideal.map_span]
    refine Ideal.homogeneous_span ℬ _ ?_
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨0, _, D.hb0 i, rfl⟩
  have hm : Ideal.Quotient.mk (I₁ ^ 1) z - ib (Ideal.Quotient.mk _ (MvPolynomial.constantCoeff y)) ∈
      (Ideal.span (Set.range D.G.bv)).map (Ideal.Quotient.mk (I₁ ^ 1)) := by
    rw [Ideal.Quotient.eq.2 hy]
    exact (map_sub (Ideal.Quotient.mk (I₁ ^ 1)) _ _) ▸ Ideal.mem_map_of_mem _ (hb y)
  have h2 := hB w hm
  have hzm : Ideal.Quotient.mk (I₁ ^ 1) z ∈ ℬ w := ⟨_, hz, rfl⟩
  rw [decompose_sub, DirectSum.sub_apply, AddSubgroup.coe_sub, decompose_of_mem_same ℬ hzm, es, ← map_sub] at h2
  obtain ⟨y', hy', e'⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 h2
  have h3 := Ideal.Quotient.eq.1 e'
  rw [pow_one] at h3
  refine ⟨s, hs, ?_⟩
  have := Ideal.sub_mem _ (Ideal.mem_sup_left (T := I₁) hy') (Ideal.mem_sup_right h3)
  rwa [sub_sub_cancel] at this

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TorusOrbitGenerators.OrbitIdeal
