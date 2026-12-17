import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MonomialGeneratorsAtBoundary.WeightIdealNormPredicates
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.MonomialChartLift
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.UntiltFields.WeightIdealNormBound
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MonomialGeneratorsAtBoundary.MonomialGeneratorsOfOrbitGrading
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TorusOrbitGenerators

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity NNReal
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (FrameOverBase IsBase weightIdeal)

universe u w

namespace WeightIdealNormBound

theorem le_of_forall_le_max_pow {a b c : ℝ} (hb : 0 ≤ b) (hc0 : 0 ≤ c) (hc : c < 1)
    (h : ∀ n : ℕ, a ≤ max b (c ^ (n + 1))) : a ≤ b := by
  by_contra hab
  rw [not_le] at hab
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (lt_of_le_of_lt hb hab) hc
  have hle : c ^ (n + 1) ≤ c ^ n := pow_le_pow_of_le_one hc0 hc.le (Nat.le_succ n)
  rcases le_max_iff.1 (h n) with h1 | h1
  · exact absurd h1 (not_le.2 hab)
  · exact absurd (h1.trans hle) (not_le.2 hn)

theorem apply_pow_of_apply_mul {S₁ : Type*} [CommRing S₁] (ν : S₁ → ℝ) (hmul : ∀ x y, ν (x * y) = ν x * ν y) (h1 : ν 1 = 1)
    (x : S₁) (n : ℕ) : ν (x ^ n) = ν x ^ n := by
  induction n with
  | zero => simp [h1]
  | succ n ih => rw [pow_succ, hmul, ih, pow_succ]

section
variable {Λ K' : Type u} [CommRing Λ] [Field K'] [Algebra Λ K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → Λ}

theorem seminorm_nonneg (P : UntiltPoint Vp Λ K' t) (x : K') : 0 ≤ P.seminorm x := by
  unfold UntiltPoint.seminorm; split_ifs <;> simp

theorem seminorm_mul (hCy : UntiltFieldIsValued Vp) (P : UntiltPoint Vp Λ K' t) {x y : K'} (hx : x ∈ P.R) (hy : y ∈ P.R) :
    P.seminorm (x * y) = P.seminorm x * P.seminorm y := by
  unfold UntiltPoint.seminorm
  rw [dif_pos (P.R.mul_mem hx hy), dif_pos hx, dif_pos hy]
  have : (⟨x * y, P.R.mul_mem hx hy⟩ : P.R) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
  rw [this, map_mul, (hCy P.ξ P.dist).2.2.1]
  push_cast; rfl

theorem seminorm_add_le_max (hCy : UntiltFieldIsValued Vp) (P : UntiltPoint Vp Λ K' t) {x y : K'} (hx : x ∈ P.R) (hy : y ∈ P.R) :
    P.seminorm (x + y) ≤ max (P.seminorm x) (P.seminorm y) := by
  unfold UntiltPoint.seminorm
  rw [dif_pos (P.R.add_mem hx hy), dif_pos hx, dif_pos hy]
  have : (⟨x + y, P.R.add_mem hx hy⟩ : P.R) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
  rw [this, map_add]
  have h := (hCy P.ξ P.dist).2.2.2.1 (P.η ⟨x, hx⟩) (P.η ⟨y, hy⟩)
  have h' : ((untiltFieldNorm Vp P.ξ (P.η ⟨x, hx⟩ + P.η ⟨y, hy⟩) : NNReal) : ℝ) ≤
      ((max (untiltFieldNorm Vp P.ξ (P.η ⟨x, hx⟩)) (untiltFieldNorm Vp P.ξ (P.η ⟨y, hy⟩)) : NNReal) : ℝ) := by exact_mod_cast h
  simpa using h'

theorem seminorm_zero (hCy : UntiltFieldIsValued Vp) (P : UntiltPoint Vp Λ K' t) : P.seminorm 0 = 0 := by
  unfold UntiltPoint.seminorm
  rw [dif_pos P.R.zero_mem]
  have : (⟨0, P.R.zero_mem⟩ : P.R) = 0 := rfl
  rw [this, map_zero, ((hCy P.ξ P.dist).2.2.2.2.1 0).2 rfl]; rfl

theorem seminorm_one (hCy : UntiltFieldIsValued Vp) (P : UntiltPoint Vp Λ K' t) : P.seminorm 1 = 1 := by
  have h1 : P.seminorm 1 = P.seminorm 1 * P.seminorm 1 := by rw [← seminorm_mul hCy P P.R.one_mem P.R.one_mem, one_mul]
  have h0 : P.seminorm 1 ≠ 0 := by
    unfold UntiltPoint.seminorm
    rw [dif_pos P.R.one_mem]
    have : (⟨1, P.R.one_mem⟩ : P.R) = 1 := rfl
    rw [this, map_one]
    intro h
    have h2 : untiltFieldNorm Vp P.ξ 1 = 0 := by exact_mod_cast h
    have h3 : P.η 1 = 0 := by rw [map_one]; exact ((hCy P.ξ P.dist).2.2.2.2.1 1).1 h2
    exact (P.ker 1).1 h3 (by
      rw [show ((1 : P.R) : K') = 1 from rfl]
      exact ⟨P.R.one_mem, one_ne_zero, by rw [inv_one]; exact P.R.one_mem⟩)
  have := mul_left_cancel₀ h0 (h1.symm.trans (mul_one _).symm).symm
  linarith [this]

theorem seminorm_pow (hCy : UntiltFieldIsValued Vp) (P : UntiltPoint Vp Λ K' t) {x : K'} (hx : x ∈ P.R) (n : ℕ) :
    P.seminorm (x ^ n) = P.seminorm x ^ n := by
  induction n with
  | zero => simp [seminorm_one hCy P]
  | succ n ih => rw [pow_succ, seminorm_mul hCy P (P.R.pow_mem hx n) hx, ih, pow_succ]

theorem seminorm_eq_one_of_isUnitIn {Q : UntiltPoint Vp Λ K' t} {R : Subalgebra Λ K'} (hc : IsCenter Q R) {s : K'} (hs : IsUnitIn R s) : Q.seminorm s = 1 :=
  le_antisymm (hc.2 s hs.1).1 (not_lt.1 fun h => (hc.2 s hs.1).2.1 h hs)

theorem one_not_mem_pullback_of_isCenter [FaithfulSMul Λ K'] (hCy : UntiltFieldIsValued Vp) {j : ℕ} (F : EquivariantBoundaryVariety Λ K' j) {P : UntiltPoint Vp Λ K' t}
    {R : Subalgebra Λ K'} (hc : IsCenter P R) (hlt : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm F.X F.π P < 1) : (1 : K') ∉ pullback F.X F.π R := fun h => by
  have := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedUnitBallRing.seminorm_lt_one_of_mem_pullback hCy F hc hlt 1 h).2
  rw [seminorm_one hCy] at this
  exact lt_irrefl _ this

theorem seminorm_le_of_mem_spanIn (hCy : UntiltFieldIsValued Vp) {Q : UntiltPoint Vp Λ K' t} {R : Subalgebra Λ K'} (hc : IsCenter Q R) {S : Set K'}
    {M : ℝ} (hM : 0 ≤ M) (hS : ∀ y ∈ S, y ∈ R ∧ Q.seminorm y ≤ M) {x : K'} (hx : x ∈ spanIn R S) : Q.seminorm x ≤ M := by
  suffices h : x ∈ R ∧ Q.seminorm x ≤ M from h.2
  unfold spanIn at hx
  change x ∈ Submodule.span R S at hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact hS y hy
  | zero => exact ⟨R.zero_mem, by rw [seminorm_zero hCy]; exact hM⟩
  | add x y _ _ hx hy =>
    exact ⟨R.add_mem hx.1 hy.1, (seminorm_add_le_max hCy Q (hc.1 hx.1) (hc.1 hy.1)).trans (max_le hx.2 hy.2)⟩
  | smul r x _ hx =>
    have e : r • x = (r : K') * x := Subalgebra.smul_def r x
    rw [e]
    refine ⟨R.mul_mem r.2 hx.1, ?_⟩
    rw [seminorm_mul hCy Q (hc.1 r.2) (hc.1 hx.1)]
    calc Q.seminorm r * Q.seminorm x ≤ 1 * M := mul_le_mul (hc.2 r r.2).1 hx.2 (seminorm_nonneg _ _) zero_le_one
      _ = M := one_mul M

theorem untiltIdealNorm_nonneg (W : PointSpace Λ K') (J : IdealSheaf Λ K') (P : UntiltPoint Vp Λ K' t) : 0 ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm W J P := by
  unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm
  exact Real.sSup_nonneg (by rintro r ⟨_, _, _, f, _, rfl⟩; exact seminorm_nonneg _ _)

theorem seminorm_le_untiltIdealNorm_weightIdeal_of_mem {j : ℕ} (G : TorusGrading Λ K' (j + 1)) (lw : ℤ) {W : PointSpace Λ K'} {P : UntiltPoint Vp Λ K' t}
    {R : Subalgebra Λ K'} (hR : R ∈ W) (hc : IsCenter P R) {f : K'} (hf : f ∈ weightIdeal G lw R) :
    P.seminorm f ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm W (weightIdeal G lw) P := by
  refine le_csSup ⟨1, ?_⟩ ⟨R, hR, hc, f, hf, rfl⟩
  rintro r ⟨R', _, hc', f', hf', rfl⟩
  exact (hc'.2 f' (Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TorsorLiftUniqueness.WeightIdealNormBound.mem_of_mem_spanIn (by intro y hy; exact hy.1) hf')).1

theorem seminorm_div_of_isUnitIn (hCy : UntiltFieldIsValued Vp) {P : UntiltPoint Vp Λ K' t} {R : Subalgebra Λ K'} (hc : IsCenter P R) {x s : K'}
    (hx : x ∈ R) (hs : IsUnitIn R s) : P.seminorm (x / s) = P.seminorm x := by
  rw [div_eq_mul_inv, seminorm_mul hCy P (hc.1 hx) (hc.1 hs.2.2), seminorm_eq_one_of_isUnitIn hc (Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TorsorLiftUniqueness.WeightIdealNormBound.isUnitIn_inv hs), mul_one]

end

section
variable {p : ℕ} {n J : ℕ} {S : Type w} [CommRing S] {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S}

theorem mem_homogeneous_of_forall_mk_mem (𝒢 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GradedChart (p := p) C J) (l : Fin J → ℤ) (x : S)
    (h : ∀ M : ℕ, Ideal.Quotient.mk (C.completionIdeal ^ M) x ∈ (𝒢.𝒜 l).map (Ideal.Quotient.mk (C.completionIdeal ^ M)).toAddMonoidHom) :
    x ∈ 𝒢.𝒜 l := by
  refine 𝒢.closed l x fun M => ?_
  obtain ⟨s', hs', he⟩ := AddSubgroup.mem_map.1 (h M)
  exact ⟨s', hs', Ideal.Quotient.eq.1 he.symm⟩

theorem monomial_mul_mem_homogeneous (𝒢 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GradedChart (p := p) C J) (a : Fin n → ℕ) (w : Fin J → ℤ) (v : S)
    (hv : v ∈ 𝒢.𝒜 w) : (∏ i, C.coord i ^ a i) * v ∈ 𝒢.𝒜 (∑ i, (a i : ℤ) • 𝒢.wt i + w) := by
  refine mem_homogeneous_of_forall_mk_mem 𝒢 _ _ fun M => ?_
  let 𝒜M : (Fin J → ℤ) → AddSubgroup (S ⧸ C.completionIdeal ^ M) :=
    fun l => (𝒢.𝒜 l).map (Ideal.Quotient.mk (C.completionIdeal ^ M)).toAddMonoidHom
  let _ : GradedRing 𝒜M := 𝒢.graded M
  have hm : ∀ (s : S) l, s ∈ 𝒢.𝒜 l → Ideal.Quotient.mk (C.completionIdeal ^ M) s ∈ 𝒜M l :=
    fun s l hs => AddSubgroup.mem_map_of_mem _ hs
  have h1 : ∏ i, Ideal.Quotient.mk (C.completionIdeal ^ M) (C.coord i) ^ a i ∈ 𝒜M (∑ i, a i • 𝒢.wt i) :=
    SetLike.prod_mem_graded 𝒜M (fun i => a i • 𝒢.wt i) (fun i => Ideal.Quotient.mk (C.completionIdeal ^ M) (C.coord i) ^ a i)
      (fun i _ => SetLike.pow_mem_graded _ (hm _ _ (𝒢.ht i)))
  have h2 : (∏ i, Ideal.Quotient.mk (C.completionIdeal ^ M) (C.coord i) ^ a i) * Ideal.Quotient.mk (C.completionIdeal ^ M) v ∈
      𝒜M (∑ i, a i • 𝒢.wt i + w) := SetLike.mul_mem_graded h1 (hm _ _ hv)
  simp_rw [natCast_zsmul]
  rw [map_mul, map_prod]
  simp_rw [map_pow]
  exact h2

end

section
variable {Λ K K' : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field K'] [Algebra Λ K'] [Algebra K K']
  [IsScalarTower Λ K K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → Λ}
variable {F₀ : InvertibleBoundaryVariety Λ K 0 p t} {l : ℕ} {X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K'} {V : PointSpace Λ K'} {R : Subalgebra Λ K'}

theorem coe_chart_subalgebra_mem (D : GradedChartAtPoint p F₀ X' V R) (a : D.c.A) : ((a : D.c.A) : K') ∈ R :=
  Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TorsorLiftUniqueness.WeightIdealNormBound.mem_of_mem_spec D.mem a.2

theorem toQuotient_prod_coordinate_pow (D : GradedChartAtPoint p F₀ X' V R) (a : Fin D.c.n → ℕ) :
    D.c.fch.ι (∏ i, D.c.xA i ^ a i) = Ideal.Quotient.mk _ (∏ i, D.c.C.coord i ^ a i) := by
  simp only [map_prod, map_pow, D.c.hx]

theorem exists_eq_monomial_pow_mul_of_toQuotient_eq (D : GradedChartAtPoint p F₀ X' V R) (r : D.c.A) (M : ℕ)
    (hr : ∃ y : D.c.S, D.c.fch.ι r = Ideal.Quotient.mk _ (D.c.C.monomial ^ M * y)) :
    ∃ c : D.c.A, r = (∏ i, D.c.xA i ^ D.c.C.α i) ^ M * c := by
  have h := (D.c.fch.modπ M).2 r hr
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at h
  obtain ⟨c, hc⟩ := h
  exact ⟨c, by rw [← hc, mul_comm]⟩

theorem seminorm_monomial_pow_mul_le (hCy : UntiltFieldIsValued Vp) (D : GradedChartAtPoint p F₀ X' V R) {P : UntiltPoint Vp Λ K' t} (hc : IsCenter P R) (M : ℕ)
    (c : D.c.A) : P.seminorm ((((∏ i, D.c.xA i ^ D.c.C.α i) ^ M * c : D.c.A)) : K') ≤
      P.seminorm ((∏ i, D.c.xA i ^ D.c.C.α i : D.c.A) : K') ^ M := by
  have hx := coe_chart_subalgebra_mem D (∏ i, D.c.xA i ^ D.c.C.α i)
  have hcR := coe_chart_subalgebra_mem D c
  rw [Subalgebra.coe_mul, Subalgebra.coe_pow, seminorm_mul hCy P (P.R.pow_mem (hc.1 hx) M) (hc.1 hcR),
    seminorm_pow hCy P (hc.1 hx)]
  exact mul_le_of_le_one_right (pow_nonneg (seminorm_nonneg _ _) _) (hc.2 _ hcR).1

theorem isUnitAtPointInChartRing_one (D : GradedChartAtPoint p F₀ X' V R) : IsUnitAtPointInChartRing p D 1 :=
  ⟨1, by
    rw [show ((1 : D.c.A) : K') = 1 from rfl]
    exact ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩, 0, by simp⟩

end

section
variable {Λ K K' : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field K'] [Algebra Λ K'] [Algebra K K']
  [IsScalarTower Λ K K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → Λ}
variable {F₀ : InvertibleBoundaryVariety Λ K 0 p t} {N j : ℕ} {X' : FrameOverBase F₀.toEquivariantBoundaryVariety (j + 1) K'} {V : PointSpace Λ K'} {R : Subalgebra Λ K'}

theorem le_untiltIdealNorm_of_mem_lastWeightGenerators (hCy : UntiltFieldIsValued Vp) (D : NaturalChartAtPoint p F₀ N X' V R) {P : UntiltPoint Vp Λ K' t} (hRV : R ∈ V) (hcP : IsCenter P R)
    (hxlt : P.seminorm ((∏ i, D.c.xA i ^ D.c.C.α i : D.c.A) : K') < 1)
    (lw : ℤ) (w' : Fin (j + 1) → ℤ) (b : K') (hb : b ∈ X'.F.G.pc w') (hbU : IsUnitIn R b) (ν : D.S₁ → ℝ)
    (hgen : ∀ (a : Fin D.c.n → ℕ) (v : D.c.S), IsUnitAtPointInChartRing p D.toGradedChartAtPoint v →
        ν (D.G.ι₁ ((∏ i, D.c.C.coord i ^ a i) * v)) = P.seminorm ((∏ i, D.c.xA i ^ a i : D.c.A) : K'))
    (kk : ℤ) (hkk : kk = lw + w' (Fin.last j)) (y : D.S₁) (hy : y ∈ lastWeightGenerators p D kk) :
    ν y ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V (weightIdeal X'.F.G lw) P := by
  obtain ⟨a, wv, v, hv, ⟨v', hv'w, hv'U, y₀, hy₀⟩, ⟨w'', u, hu, huU, hwt⟩, rfl⟩ := hy
  rw [hgen a v ⟨v', hv'U, y₀, hy₀⟩]
  have hM := untiltIdealNorm_nonneg V (weightIdeal X'.F.G lw) P
  refine le_of_forall_le_max_pow hM (seminorm_nonneg _ _) hxlt fun M => ?_
  obtain ⟨vM, hvMw, y₁, hy₁⟩ := D.hσ.2 wv v hv (M + 1)
  obtain ⟨aM, haMw, y₂, hy₂⟩ := D.hσ.2 _ _ (monomial_mul_mem_homogeneous D.𝒢 a wv v hv) (M + 1)
  obtain ⟨c₁, hc₁⟩ := exists_eq_monomial_pow_mul_of_toQuotient_eq D.toGradedChartAtPoint (vM - v') 1 ⟨y₀ - D.c.C.monomial ^ M * y₁, by
    simp only [map_sub, map_mul, map_pow] at hy₀ hy₁ ⊢
    linear_combination hy₀ - hy₁⟩
  have hvMR := coe_chart_subalgebra_mem D.toGradedChartAtPoint vM
  have hv'1 : P.seminorm ((v' : D.c.A) : K') = 1 := seminorm_eq_one_of_isUnitIn hcP hv'U
  have hvM1 : P.seminorm ((vM : D.c.A) : K') = 1 := by
    refine le_antisymm (hcP.2 _ hvMR).1 ?_
    have e : v' = vM + (∏ i, D.c.xA i ^ D.c.C.α i) ^ 1 * (-c₁) := by
      rw [mul_neg, ← sub_eq_add_neg, ← hc₁]; ring
    have h := seminorm_add_le_max hCy P (hcP.1 hvMR) (hcP.1 (coe_chart_subalgebra_mem D.toGradedChartAtPoint ((∏ i, D.c.xA i ^ D.c.C.α i) ^ 1 * (-c₁))))
    rw [← Subalgebra.coe_add, ← e, hv'1] at h
    have h2 : P.seminorm (((∏ i, D.c.xA i ^ D.c.C.α i) ^ 1 * (-c₁) : D.c.A) : K') < 1 :=
      lt_of_le_of_lt (seminorm_monomial_pow_mul_le hCy D.toGradedChartAtPoint hcP 1 (-c₁)) (by rwa [pow_one])
    by_contra hlt
    rw [not_le] at hlt
    exact absurd h (not_le.2 (max_lt hlt h2))
  obtain ⟨c₂, hc₂⟩ := exists_eq_monomial_pow_mul_of_toQuotient_eq D.toGradedChartAtPoint ((∏ i, D.c.xA i ^ a i) * vM - aM) (M + 1)
    ⟨y₂ - (∏ i, D.c.C.coord i ^ a i) * y₁, by
      rw [map_sub, map_mul, toQuotient_prod_coordinate_pow]
      simp only [map_sub, map_mul, map_pow] at hy₁ hy₂ ⊢
      linear_combination hy₂ - (Ideal.Quotient.mk (Ideal.span {D.c.C.definingEquation p}) (∏ i, D.c.C.coord i ^ a i)) * hy₁⟩
  have hxR := coe_chart_subalgebra_mem D.toGradedChartAtPoint (∏ i, D.c.xA i ^ a i)
  have haMR := coe_chart_subalgebra_mem D.toGradedChartAtPoint aM
  have e1 : P.seminorm ((∏ i, D.c.xA i ^ a i : D.c.A) : K') =
      P.seminorm (((aM + (∏ i, D.c.xA i ^ D.c.C.α i) ^ (M + 1) * c₂ : D.c.A)) : K') := by
    rw [← hc₂, show aM + ((∏ i, D.c.xA i ^ a i) * vM - aM) = (∏ i, D.c.xA i ^ a i) * vM by ring,
      Subalgebra.coe_mul, seminorm_mul hCy P (hcP.1 hxR) (hcP.1 hvMR), hvM1, mul_one]
  rw [e1, Subalgebra.coe_add]
  refine (seminorm_add_le_max hCy P (hcP.1 haMR) (hcP.1 (coe_chart_subalgebra_mem D.toGradedChartAtPoint _))).trans
    (max_le_max ?_ (seminorm_monomial_pow_mul_le hCy D.toGradedChartAtPoint hcP (M + 1) c₂))
  have hB2 : ((aM : D.c.A) : K') / b ∈ R := by
    rw [div_eq_mul_inv]; exact R.mul_mem haMR (Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TorsorLiftUniqueness.WeightIdealNormBound.isUnitIn_inv hbU).1
  rw [← seminorm_div_of_isUnitIn hCy hcP haMR hbU, ← seminorm_div_of_isUnitIn hCy hcP hB2 huU]
  apply seminorm_le_untiltIdealNorm_weightIdeal_of_mem _ _ hRV hcP
  have hmem : ((aM : D.c.A) : K') / b / u ∈
      X'.F.G.pc (((∑ i, (a i : ℤ) • D.𝒢.wt i + wv) + -w') + -w'') := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact X'.F.G.mul _ _ _ _ (X'.F.G.mul _ _ _ _ haMw (X'.F.G.inv _ _ hb)) (X'.F.G.inv _ _ hu)
  have hul : (((∑ i, (a i : ℤ) • D.𝒢.wt i + wv) + -w') + -w'') (Fin.last j) = lw := by
    show (∑ i, (a i : ℤ) • D.𝒢.wt i + wv) (Fin.last j) + -w' (Fin.last j) + -w'' (Fin.last j) = lw
    rw [hwt, hkk]; ring
  unfold weightIdeal spanIn
  apply Submodule.subset_span
  refine ⟨by rw [div_eq_mul_inv]; exact R.mul_mem hB2 (Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TorsorLiftUniqueness.WeightIdealNormBound.isUnitIn_inv huU).1,
    Fin.init (((∑ i, (a i : ℤ) • D.𝒢.wt i + wv) + -w') + -w''), ?_⟩
  rw [← hul, Fin.snoc_init_self]; exact hmem

theorem seminorm_le_max_untiltIdealNorm_monomial_pow (hCy : UntiltFieldIsValued Vp) (D : NaturalChartAtPoint p F₀ N X' V R) (hG : HasMonomialGeneratorsModAdicPower p D) {P Q : UntiltPoint Vp Λ K' t}
    (hRV : R ∈ V) (hcP : IsCenter P R) (hxlt : P.seminorm ((∏ i, D.c.xA i ^ D.c.C.α i : D.c.A) : K') < 1)
    (ν : D.S₁ → ℝ) (h01 : ∀ x, 0 ≤ ν x ∧ ν x ≤ 1) (hmul : ∀ x y, ν (x * y) = ν x * ν y)
    (hadd : ∀ x y, ν (x + y) ≤ max (ν x) (ν y)) (h0 : ν 0 = 0) (hE : ∀ f, IsZeroSectionUnitAt p D f → ν f = 1)
    (hgen : ∀ (a : Fin D.c.n → ℕ) (v : D.c.S), IsUnitAtPointInChartRing p D.toGradedChartAtPoint v →
        ν (D.G.ι₁ ((∏ i, D.c.C.coord i ^ a i) * v)) = P.seminorm ((∏ i, D.c.xA i ^ a i : D.c.A) : K'))
    (hread : ∀ (w : Fin (j + 1) → ℤ) (s : D.c.S) (a : D.c.A) (z : D.S₁) (m M : ℕ), s ∈ D.𝒢.𝒜 w →
        ((a : D.c.A) : K') ∈ X'.F.G.pc w → Ideal.Quotient.mk _ s = D.c.fch.ι a →
        D.G.tS s * D.G.φ (Ideal.Quotient.mk (Ideal.span {D.G.FFn}) D.G.g) ^ m -
          D.G.φ (Ideal.Quotient.mk (Ideal.span {D.G.FFn}) z) ∈ (adicIdeal p D.G.toNaturalPolydiscAlgebra).map D.G.φ ^ M →
        Q.seminorm ((a : D.c.A) : K') ≤ max (ν z) (ν (D.G.ι₁ D.c.C.monomial) ^ M) ∧
          ν z ≤ max (Q.seminorm ((a : D.c.A) : K')) (ν (D.G.ι₁ D.c.C.monomial) ^ M))
    (d : Fin j → ℤ) (lw : ℤ) (w' : Fin (j + 1) → ℤ) (a : D.c.A) (b : K')
    (ha : ((a : D.c.A) : K') ∈ X'.F.G.pc (Fin.snoc d lw + w')) (hb : b ∈ X'.F.G.pc w') (hbU : IsUnitIn R b) (M₀ : ℕ) :
    Q.seminorm ((a : D.c.A) : K') ≤
      max (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V (weightIdeal X'.F.G lw) P) (P.seminorm ((∏ i, D.c.xA i ^ D.c.C.α i : D.c.A) : K') ^ M₀) := by
  obtain ⟨s, hs, hsa⟩ := D.hσ.1 _ a ha
  obtain ⟨z, -, m, hzm⟩ := D.htS _ s hs M₀
  have hπ : ν (D.G.ι₁ D.c.C.monomial) = P.seminorm ((∏ i, D.c.xA i ^ D.c.C.α i : D.c.A) : K') := by
    have hx := hgen D.c.C.α 1 (isUnitAtPointInChartRing_one D.toGradedChartAtPoint)
    rw [mul_one] at hx
    exact hx
  have hQ0 : Q.seminorm ((0 : D.c.A) : K') = 0 := by simpa using seminorm_zero hCy Q
  have hM := untiltIdealNorm_nonneg V (weightIdeal X'.F.G lw) P
  have hQa := (hread _ s a z m M₀ hs ha hsa hzm).1
  rw [hπ] at hQa
  refine le_trans hQa (max_le ?_ (le_max_right _ _))
  obtain ⟨f₀, hf₀, hmem⟩ := hG M₀ _ s z m hs hzm
  have e : ν z = ν (z * f₀) := by rw [hmul, hE f₀ hf₀, mul_one]
  rw [e]
  rw [← Ideal.span_union] at hmem
  refine Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TorsorLiftUniqueness.WeightIdealNormBound.apply_le_of_mem_ideal_span ν h01 hmul hadd h0 (le_max_of_le_left hM) (fun y hy => ?_) hmem
  rcases hy with hy | hy
  · refine le_max_of_le_left (le_untiltIdealNorm_of_mem_lastWeightGenerators hCy D hRV hcP hxlt lw w' b hb hbU ν hgen _ ?_ y hy)
    rw [Pi.add_apply, Fin.snoc_last]
  · rcases hy with rfl | hy
    · have h1 : ν 1 = 1 := by
        have := hgen 0 1 (isUnitAtPointInChartRing_one D.toGradedChartAtPoint)
        simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one, map_one, OneMemClass.coe_one] at this
        rw [this, seminorm_one hCy P]
      have hx := hgen D.c.C.α 1 (isUnitAtPointInChartRing_one D.toGradedChartAtPoint)
      rw [mul_one] at hx
      rw [apply_pow_of_apply_mul ν hmul h1, show D.c.C.monomial = ∏ i, D.c.C.coord i ^ D.c.C.α i from rfl, hx]
      exact le_max_right _ _
    · rw [Set.mem_singleton_iff] at hy
      subst hy
      have hF := (hread 0 0 0 D.G.FFn 0 M₀ (zero_mem _) (by simp) (by simp) (by
        rw [Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)]; simp)).2
      rw [hQ0, hπ] at hF
      exact le_trans hF (max_le (le_max_of_le_left hM) (le_max_right _ _))

end

end WeightIdealNormBound

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TorusOrbitGenerators.WeightIdealNormBound

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

theorem weightIdealNormLeAlongMoves_of_valuationComparison (hR : HasOpenMoveValuationComparison Λ p κ red s t φ) (hC : OpenMovePreservesTubeAndCenter Λ p κ red s t φ)
    (hH : ExistsHomogeneousFraction Λ p κ red s t φ) : WeightIdealNormLeAlongMoves Λ p κ red s t φ := by
  intro hB K K' _ _ _ _ _ _ _ _ F₀ N j X' V hT hGen O _ _ _ Vp hAC hCy hStd lw P Q hP hQ
  have hM := untiltIdealNorm_nonneg V (weightIdeal X'.F.G lw) P
  refine Real.sSup_le ?_ hM
  rintro r ⟨R', hR'V, hcQ, f, hf, rfl⟩
  have hcP := (hC hB K K' F₀ N X' V hT O Vp hAC hCy hStd P Q hP hQ).2 R' hR'V hcQ
  obtain ⟨D, hG⟩ := hGen R' hR'V (one_not_mem_pullback_of_isCenter hCy X'.F hcP hP.2.2.2)
  obtain ⟨ν, h01, hmul, hadd, hE, hgen, hread⟩ :=
    hR hB K K' F₀ N X' V hT O Vp hAC hCy hStd R' D P Q hR'V hP hcP hQ
  have hxlt : P.seminorm ((∏ i, D.c.xA i ^ D.c.C.α i : D.c.A) : K') < 1 := by
    refine (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedUnitBallRing.seminorm_lt_one_of_mem_pullback hCy X'.F hcP hP.2.2.2 _ ?_).2
    rw [D.c.pi R' D.mem]
    exact Submodule.subset_span rfl
  have h0 : ν 0 = 0 := by
    have hπ : ν (D.G.ι₁ D.c.C.monomial) = P.seminorm ((∏ i, D.c.xA i ^ D.c.C.α i : D.c.A) : K') := by
      have hx := hgen D.c.C.α 1 (isUnitAtPointInChartRing_one D.toGradedChartAtPoint)
      rw [mul_one] at hx
      exact hx
    have hQ0 : Q.seminorm ((0 : D.c.A) : K') = 0 := by simpa using seminorm_zero hCy Q
    refine le_antisymm (le_of_forall_le_max_pow le_rfl (seminorm_nonneg _ _) hxlt fun n => ?_) (h01 0).1
    have := (hread 0 0 0 0 0 (n + 1) (zero_mem _) (by simp) (by simp) (by simp)).2
    rwa [hQ0, hπ] at this
  refine seminorm_le_of_mem_spanIn hCy hcQ hM ?_ hf
  rintro h ⟨hhR, d, hhw⟩
  obtain ⟨w', a, b, ha, hb, hbU, rfl⟩ := hH hB K K' F₀ X' V R' D.toGradedChartAtPoint (Fin.snoc d lw) h hhR hhw
  refine ⟨hhR, ?_⟩
  rw [seminorm_div_of_isUnitIn hCy hcQ (coe_chart_subalgebra_mem D.toGradedChartAtPoint a) hbU]
  exact le_of_forall_le_max_pow hM (seminorm_nonneg _ _) hxlt fun M₀ =>
    seminorm_le_max_untiltIdealNorm_monomial_pow hCy D hG hR'V hcP hxlt ν h01 hmul hadd h0 hE hgen hread d lw w' a _ ha hb hbU (M₀ + 1)

theorem weightIdealNormConstantAlongMoves_of_orbitGradedAtBoundary (hR : HasOpenMoveValuationComparison Λ p κ red s t φ) (hC : OpenMovePreservesTubeAndCenter Λ p κ red s t φ)
    (hH : ExistsHomogeneousFraction Λ p κ red s t φ) (hS : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenMoveSymm Λ) (hO : ExistsOrbitGradedAtBoundary Λ p κ red s t φ) :
    WeightIdealNormConstantAlongMoves Λ p κ red s t φ :=
  weightIdealNormConstantAlongMoves_of_le Λ p κ red s t φ (weightIdealNormLeAlongMoves_of_valuationComparison Λ p κ red s t φ hR hC hH) hC hS hO

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TorusOrbitGenerators
