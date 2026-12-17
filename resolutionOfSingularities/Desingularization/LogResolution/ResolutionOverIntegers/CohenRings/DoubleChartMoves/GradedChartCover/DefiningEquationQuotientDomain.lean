import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.GradedChartCover.FractionRingAway
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.GradedChartCovers
universe u
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.AwayPullback
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity

variable {Λ K K' : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field K'] [Algebra Λ K'] [Algebra K K']
  [IsScalarTower Λ K K'] {p : ℕ} [Fact p.Prime] {m : ℕ} {t : Fin m → Λ} {F₀ : InvertibleBoundaryVariety Λ K 0 p t} {l : ℕ}
  {X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l K'} {V : PointSpace Λ K'} {R : Subalgebra Λ K'}

theorem span_insert_coord_ne_top (D : GradedChartAtPoint p F₀ X' V R) : Ideal.span (insert (p : D.c.S) (D.c.C.coord '' D.c.C.xs)) ≠ ⊤ := by
  obtain ⟨P, hP, hR⟩ := D.mem
  have hX : ∀ i ∈ D.c.C.xs, D.c.xA i ∈ P := fun i hi => by
    by_contra h
    have h0 : ((D.c.xA i : D.c.A) : K') ≠ 0 := fun e => h (by rw [show D.c.xA i = 0 from Subtype.ext e]; exact P.zero_mem)
    refine (D.xsR i hi).2 ⟨(D.xsR i hi).1, h0, ?_⟩
    exact hR.ge (Algebra.subset_adjoin (Or.inr ⟨_, h, rfl⟩))
  obtain ⟨i₀, hi₀⟩ := D.c.C.xs_ne
  have hπ : Ideal.span {∏ i, D.c.xA i ^ D.c.C.α i} ≤ P := by
    rw [Ideal.span_singleton_le_iff_mem]
    exact Ideal.mem_of_dvd _ ((dvd_pow_self _ (Nat.one_le_iff_ne_zero.1 (D.c.C.α_pos i₀ hi₀))).trans
      (Finset.dvd_prod_of_mem (fun k => D.c.xA k ^ D.c.C.α k) (Finset.mem_univ i₀))) (hX i₀ hi₀)
  have key : ∀ s ∈ Ideal.span (insert (p : D.c.S) (D.c.C.coord '' D.c.C.xs)), ∃ r ∈ P, ∃ y : D.c.S,
      Ideal.Quotient.mk (Ideal.span {D.c.C.definingEquation p}) s - D.c.fch.ι r = Ideal.Quotient.mk _ (D.c.C.monomial * y) := fun s hs => by
    induction hs using Submodule.span_induction with
    | mem x hx =>
      rcases hx with rfl | ⟨i, hi, rfl⟩
      · exact ⟨0, P.zero_mem, D.c.C.g, by
          rw [map_zero, sub_zero, Ideal.Quotient.eq]; exact Ideal.mem_span_singleton_self _⟩
      · exact ⟨_, hX i hi, 0, by rw [D.c.hx]; simp⟩
    | zero => exact ⟨0, P.zero_mem, 0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨r, hr, a, ha⟩ := hx
      obtain ⟨r', hr', a', ha'⟩ := hy
      exact ⟨r + r', add_mem hr hr', a + a', by simp only [map_add, mul_add, ← ha, ← ha']; ring⟩
    | smul c x _ hx =>
      obtain ⟨r, hr, a, ha⟩ := hx
      obtain ⟨r', a', ha'⟩ := (D.c.fch.modπ 1).1 c
      obtain ⟨s', hs'⟩ := Ideal.Quotient.mk_surjective (D.c.fch.ι r)
      refine ⟨r' * r, P.mul_mem_left _ hr, c * a + a' * s', ?_⟩
      rw [pow_one] at ha'
      simp only [smul_eq_mul, map_mul, map_add, hs'] at ha ha' ⊢
      linear_combination (Ideal.Quotient.mk (Ideal.span {D.c.C.definingEquation p}) c) * ha + D.c.fch.ι r * ha'
  intro h
  obtain ⟨r, hr, y, hy⟩ := key 1 (h ▸ trivial)
  have := (D.c.fch.modπ 1).2 (1 - r) ⟨y, by rw [map_sub, map_one, pow_one, ← hy, map_one]⟩
  rw [pow_one] at this
  exact hP.ne_top ((Ideal.eq_top_iff_one _).2 (by simpa using add_mem (hπ this) hr))

theorem isDomain_chartRing_quotient_span_definingEquation (D : GradedChartAtPoint p F₀ X' V R) : IsDomain (D.c.S ⧸ Ideal.span {D.c.C.definingEquation p}) :=
  isDomain_quotient_definingEquation D.c.C D.domx (span_insert_coord_ne_top D)

theorem exists_var_mem_homogeneous_single [IsNoetherianRing Λ] (D : GradedChartAtPoint p F₀ X' V R) :
    ∃ D' : GradedChartAtPoint p F₀ X' V R, ∀ a, D'.B.v a ∈ D'.𝒢.𝒜 (Pi.single a 1) := by
  classical
  have := isDomain_chartRing_quotient_span_definingEquation D
  have : Nontrivial D.c.S := (Ideal.Quotient.mk (Ideal.span {D.c.C.definingEquation p})).domain_nontrivial
  have hinj := ZeroSectionFraction.toQuotient_injective D.c
  haveI : SetLike.GradedMonoid D.𝒢.𝒜 := gradedMonoid_homogeneous ⟨D.𝒢.𝒜, D.𝒢.graded, D.𝒢.closed⟩
  have key : ∀ a, ∃ u' : D.c.S, IsUnit u' ∧ (∏ i, D.c.C.coord i ^ D.B.av a i) * u' ∈ D.𝒢.𝒜 (Pi.single a 1) ∧
      Ideal.Quotient.mk (Ideal.span {D.c.C.definingEquation p}) ((∏ i, D.c.C.coord i ^ D.B.av a i) * u') = Ideal.Quotient.mk _ (D.B.v a) := fun a => by
    obtain ⟨a', ha1, ha2⟩ := D.hv a
    set Xa : D.c.A := ∏ i, D.c.xA i ^ D.B.av a i with hXa
    have hι : D.c.fch.ι Xa = Ideal.Quotient.mk _ (∏ i, D.c.C.coord i ^ D.B.av a i) := by simp [hXa, D.c.hx]
    have hne : a' ≠ 0 := fun h => X'.indep.ne_zero a (by rw [← ha1, h]; rfl)
    set M := ∑ i, D.B.av a i
    have hdvd : Xa ∣ (∏ i, D.c.xA i ^ D.c.C.α i) ^ M := by
      rw [← Finset.prod_pow]
      refine Finset.prod_dvd_prod_of_dvd _ _ fun i _ => ?_
      rw [← pow_mul]
      refine pow_dvd_pow _ ?_
      by_cases hi : i ∈ D.c.C.xs
      · exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
          (Nat.le_mul_of_pos_left _ (D.c.C.α_pos i hi))
      · rw [D.mono a i hi]; exact Nat.zero_le _
    obtain ⟨r, y, hy⟩ := (D.c.fch.modπ M).1 (D.B.uv a)
    have h1 := (D.c.fch.modπ M).2 (a' - Xa * r) ⟨(∏ i, D.c.C.coord i ^ D.B.av a i) * y, by
      rw [map_sub, map_mul, ha2, hι, D.B.hv, map_mul, ← mul_sub, hy, ← map_mul]; congr 1; ring⟩
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h1
    obtain ⟨w, hw⟩ := hdvd.trans h1
    have ha' : a' = Xa * (r + w) := by linear_combination hw
    have hX0 : Xa ≠ 0 := fun h => hne (by rw [ha', h, zero_mul])
    have hwt : ∀ s : Finset (Fin D.c.n), ((∏ i ∈ s, D.c.xA i ^ D.B.av a i : D.c.A) : K') ∈
        X'.F.G.pc (∑ i ∈ s, D.B.av a i • D.𝒢.wt i) := fun s => by
      induction s using Finset.induction_on with
      | empty => simpa using X'.F.G.one
      | insert i s hi ih =>
        rw [Finset.prod_insert hi, Finset.sum_insert hi, Subalgebra.coe_mul]
        refine X'.F.G.mul _ _ _ _ ?_ ih
        by_cases h : i ∈ D.c.C.xs
        · induction D.B.av a i with
          | zero => simpa using X'.F.G.one
          | succ k ih => rw [pow_succ, succ_nsmul, Subalgebra.coe_mul]; exact X'.F.G.mul _ _ _ _ ih (D.hwt i h)
        · rw [D.mono a i h]; simpa using X'.F.G.one
    have hw0 : ((r + w : D.c.A) : K') ∈ X'.F.G.pc (Pi.single a 1 + -∑ i, D.B.av a i • D.𝒢.wt i) := by
      have := X'.F.G.mul _ _ _ _ (X'.degv a) (X'.F.G.inv _ _ (hwt Finset.univ))
      rwa [← ha1, ha', Subalgebra.coe_mul, mul_right_comm, ← hXa,
        mul_inv_cancel₀ (fun h => hX0 (Subtype.ext h)), one_mul] at this
    obtain ⟨u', hu1, hu2⟩ := D.hσ.1 _ _ hw0
    have h2 : Ideal.Quotient.mk (Ideal.span {D.c.C.definingEquation p}) u' = Ideal.Quotient.mk _ (D.B.uv a) := by
      refine mul_left_cancel₀ (fun h => hX0 (hinj (h.trans (map_zero _).symm))) ?_
      rw [hu2, ← map_mul, ← ha', ha2, hι, ← map_mul, D.B.hv]
    refine ⟨u', ?_, ?_, by rw [map_mul, h2, ← map_mul, D.B.hv]⟩
    · have hc := D.c.C.complete
      have hF : D.c.C.definingEquation p ∈ Ideal.span {(p : D.c.S), ∏ i, D.c.C.τ (MvPolynomial.X i) ^ D.c.C.α i} :=
        sub_mem (Ideal.subset_span (Set.mem_insert _ _))
          (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
      have hj : u' - D.B.uv a ∈ Ideal.jacobson ⊥ := IsAdicComplete.le_jacobson_bot _
        ((Ideal.span_singleton_le_iff_mem _).2 hF (Ideal.Quotient.eq.1 h2))
      obtain ⟨v, hv⟩ := (D.B.uv_unit a).exists_right_inv
      have := Ideal.mem_jacobson_bot.1 hj v
      rw [sub_mul, hv, sub_add_cancel] at this
      exact isUnit_of_mul_isUnit_left this
    · have h3 : (∏ i, D.c.C.coord i ^ D.B.av a i) ∈ D.𝒢.𝒜 (∑ i, D.B.av a i • D.𝒢.wt i) :=
        SetLike.prod_mem_graded _ _ _ fun i _ => SetLike.pow_mem_graded _ (D.𝒢.ht i)
      have := SetLike.mul_mem_graded h3 hu1
      rwa [add_comm, neg_add_cancel_right] at this
  choose u' h1 h2 h3 using key
  refine ⟨{ D with
    B := { D.B with v := fun a => (∏ i, D.c.C.coord i ^ D.B.av a i) * u' a, uv := u', uv_unit := h1, hv := fun _ => rfl }
    hv := fun a => ?_ }, h2⟩
  obtain ⟨a', ha1, ha2⟩ := D.hv a
  exact ⟨a', ha1, ha2.trans (h3 a).symm⟩
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.AwayPullback
