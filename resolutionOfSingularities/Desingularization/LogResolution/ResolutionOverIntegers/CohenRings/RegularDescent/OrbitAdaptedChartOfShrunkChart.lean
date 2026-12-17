import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.MonomialParamsAdaptedToLastWeight
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
namespace HomogeneousChartData
namespace HomogeneousOrbitCharts

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent IsLocalRing Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.StrictNormalCrossingsMonomialGenerator Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GradedEtalePresentation Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CompletedCoordinateChart
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CompletedCoordinateChart.PBasisLocalization

theorem exists_orbitAdaptedChart_of_shrunkMonomialChart {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ]
    [CharP κ p] {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ} (hb : ChartAxioms Λ) (hg : GradingProperties Λ)
    (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ) {K : Type u} [Field K] [Algebra Λ K] [FaithfulSMul Λ K] {j : ℕ}
    (F : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K (j + 1) p t) {V : PointSpace Λ K} {R x y : Subalgebra Λ K} {T : Finset K}
    (hZx : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.IsClosedBoundaryPoint F.toEquivariantBoundaryVariety V x) (hxR : x ≤ R) (hRx : R ∈ spec x) (hIntx : IsIntegralResidueField x)
    (hmΛx : ∀ c ∈ maximalIdeal Λ, algebraMap Λ K c ∈ nonUnitsIn x) (E : ShrunkMonomialChart F.toEquivariantBoundaryVariety p V R x y T) {d : ℕ} (hd0 : 0 < d)
    {ν : K} {wν : Fin (j + 1) → ℤ} (hνB : ν ∈ E.A) (hν0 : ν ≠ 0) (hνi : ν⁻¹ ∈ E.A) (hνw : ν ∈ F.G.pc wν)
    (hνd : wν (Fin.last j) = d)
    (hdiv : ∀ (l : Fin (j + 1) → ℤ) (a : K), a ∈ E.A → a ∈ F.G.pc l → IsUnitIn x a → (d : ℤ) ∣ l (Fin.last j))
    (qB : Ideal E.A) (hqBU : ∀ a : E.A, a ∈ qB ↔ ¬ IsUnitIn y a) (xB : Fin E.nr → E.A)
    (hxB : xB = fun i => ⟨E.xp i, E.xpA i⟩) (g1B : E.A) (hg1B : g1B = ⟨E.g1, E.g1A⟩)
    (hpB : (p : E.A) = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CompletedCoordinateChart.monomial xB E.α * g1B) {D' : ℕ} (c : Fin D' → E.A) (lc : Fin D' → Fin (j + 1) → ℤ) (iν : Fin D')
    (hciν : c iν = ⟨ν, hνB⟩) (hlciν : lc iν = wν) (hclc : ∀ i, c i ∈ subalgebraPiece F.G E.A (lc i))
    (hlast : ∀ i, i ≠ iν → lc i (Fin.last j) = 0) (h : E.A) (dh : Fin (j + 1) → ℤ) (hh𝒜 : h ∈ subalgebraPiece F.G E.A dh)
    (hhq : h ∉ qB)
    (hBall : ∀ (B : Type u) [CommRing B] [Algebra E.A B] [IsLocalization.Away h B],
      ∃ (Rb : Type u) (_ : CommRing Rb) (_ : CharP Rb p) (_ : IsNoetherianRing Rb) (tb : Fin (E.nr + D') → Rb)
        (eb : Rb ⧸ Ideal.span {Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CompletedCoordinateChart.monomial tb (Fin.append E.α (fun _ => 0))} ≃+*
          B ⧸ Ideal.span {algebraMap E.A B (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CompletedCoordinateChart.monomial (Fin.append xB c) (Fin.append E.α (fun _ => 0)))}),
        IsSMulRegular B (algebraMap E.A B (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CompletedCoordinateChart.monomial (Fin.append xB c) (Fin.append E.α (fun _ => 0)))) ∧
        IsPBasisOfRing p tb ∧
        ∀ i, eb (Ideal.Quotient.mk _ (tb i)) = Ideal.Quotient.mk _ (algebraMap E.A B (Fin.append xB c i))) :
    ∃ (x : Subalgebra Λ K) (A : Subalgebra Λ K) (n : ℕ) (xs : Finset (Fin n)) (α : Fin n → ℕ) (tA : Fin n → A) (g : A)
      (Rb : Type u) (_ : CommRing Rb) (_ : CharP Rb p) (_ : IsNoetherianRing Rb) (tb : Fin n → Rb)
      (eb : Rb ⧸ Ideal.span {Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CompletedCoordinateChart.monomial tb α} ≃+* A ⧸ Ideal.span {Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CompletedCoordinateChart.monomial tA α}) (wt : Fin n → Fin (j + 1) → ℤ)
      (gw : Fin (j + 1) → ℤ),
      Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A ∧ spec A ⊆ V ∧ R ∈ spec A ∧ xs.Nonempty ∧ (∀ i ∈ xs, 1 ≤ α i) ∧ (∀ i ∉ xs, α i = 0) ∧
      (p : A) = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CompletedCoordinateChart.monomial tA α * g ∧ IsSMulRegular A (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CompletedCoordinateChart.monomial tA α) ∧
      (∀ R' ∈ spec A, pullback F.X F.π R' = spanIn R' {((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CompletedCoordinateChart.monomial tA α : A) : K)}) ∧
      IsPBasisOfRing p tb ∧ (∀ i, eb (Ideal.Quotient.mk _ (tb i)) = Ideal.Quotient.mk _ (tA i)) ∧
      F.G.IsHomogeneous A ∧ (∀ i, ((tA i : A) : K) ∈ F.G.pc (wt i)) ∧ ((g : A) : K) ∈ F.G.pc gw ∧ gw + ∑ i, α i • wt i = 0 ∧
      (∀ i ∈ xs, ((tA i : A) : K) ∈ nonUnitsIn R) ∧ (∀ f ∈ T, f ∈ A) ∧
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.IsClosedBoundaryPoint F.toEquivariantBoundaryVariety V x ∧ x ≤ R ∧ x ∈ spec A ∧
      ∃ (iν : Fin n) (Io : Finset (Fin n)),
        iν ∉ Io ∧ xs ⊆ Io ∧ (∀ i ∈ Io, ((tA i : A) : K) ∈ nonUnitsIn x) ∧
        ∃ ν : Aˣ, (ν : A) = tA iν ∧ 1 ≤ wt iν (Fin.last j) ∧
        (∀ i, i ∉ Io → i ≠ iν → wt i (Fin.last j) = 0) ∧
        (∀ (l : Fin (j + 1) → ℤ) (a : A), (a : K) ∈ F.G.pc l → ∃ (k : ℤ) (l₀ : Fin (j + 1) → ℤ) (c₀ : A),
          l₀ (Fin.last j) = 0 ∧ (c₀ : K) ∈ F.G.pc l₀ ∧
          a - c₀ * ((ν ^ k : Aˣ) : A) ∈ Ideal.span ((fun i => tA i) '' (Io : Set (Fin n)))) ∧
        ∀ (l : Fin (j + 1) → ℤ) (a : A), l (Fin.last j) = 0 → (a : K) ∈ F.G.pc l →
          a ∉ Ideal.span ((fun i => tA i) '' (Io : Set (Fin n))) →
          ∃ b : A, a * b - 1 ∈ Ideal.span ((fun i => tA i) '' (Io : Set (Fin n))) := by
  classical
  subst hxB hg1B
  have hxl : IsLocalSubalgebra x := (hb.spec_iff.1 E.xA).1
  have hBx : E.A ≤ x := (hb.spec_iff.1 E.xA).2.1
  have hhd : (h : K) ∈ F.G.pc dh := mem_subalgebraPiece_iff.1 hh𝒜
  have hhy : IsUnitIn y (h : K) := by by_contra hn; exact hhq ((hqBU h).2 hn)
  have hhx : IsUnitIn x (h : K) := (E.iso dh h h.2 hhd).1 hhy
  have hhR : IsUnitIn R (h : K) := ⟨hxR hhx.1, hhx.2.1, hxR hhx.2.2⟩
  have h0 : (h : K) ≠ 0 := hhx.2.1
  have hleA : E.A ≤ away E.A (h : K) := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.le_away E.A (h : K)
  obtain ⟨hA'c, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.isNormalAffineChart_away E.chart h.2 h0
  have hA'i : F.G.IsHomogeneous (away E.A (h : K)) := by
    have hhi : IsHomogeneous F.G (h : K)⁻¹ := ⟨-dh, F.G.inv _ _ hhd⟩
    have := hg.adjoin (G := F.G) (S := {(h : K)⁻¹}) E.inv
      (by intro z hz; rw [Set.mem_singleton_iff.1 hz]; exact hhi)
    have h' : F.G.IsHomogeneous (away E.A (h : K)) := by simpa [away] using this
    exact h'
  have hspA' : ∀ R' ∈ spec (away E.A (h : K)), R' ∈ spec E.A := fun R' hR' =>
    (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.mem_spec_and_isUnitIn_of_mem_spec_away h.2 h0 hR').1
  have hA'V : spec (away E.A (h : K)) ⊆ V := fun R' hR' => E.sub (hspA' R' hR')
  have hRA' : R ∈ spec (away E.A (h : K)) := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.mem_spec_away_of_isUnitIn h.2 h0 (hb.trans E.xA hRx) hhR
  have hxA' : x ∈ spec (away E.A (h : K)) := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.mem_spec_away_of_isUnitIn h.2 h0 E.xA hhx
  have hA'x : away E.A (h : K) ≤ x := (hb.spec_iff.1 hxA').2.1
  letI : Algebra E.A (away E.A (h : K)) := (Subalgebra.inclusion hleA).toRingHom.toAlgebra
  haveI : IsLocalization.Away h (away E.A (h : K)) := isLocalization_away h.2 h0
  obtain ⟨Rb, i1, i2, i3, tb, eb, hreg, htb, heb⟩ := hBall (away E.A (h : K))
  have e1 : ∀ a : E.A, ((algebraMap E.A (away E.A (h : K)) a : away E.A (h : K)) : K) = (a : K) := fun a =>
    coe_algebraMap_inclusion hleA a
  let tA' : Fin (E.nr + D') → away E.A (h : K) := fun i => algebraMap E.A _ (Fin.append (fun i => ⟨E.xp i, E.xpA i⟩) c i)
  let α' : Fin (E.nr + D') → ℕ := Fin.append E.α (fun _ => 0)
  let wt : Fin (E.nr + D') → Fin (j + 1) → ℤ := Fin.append E.dx lc
  have hxmK : ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CompletedCoordinateChart.monomial (fun i => (⟨E.xp i, E.xpA i⟩ : E.A)) E.α : E.A) : K) = ∏ i, E.xp i ^ E.α i := by
    unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CompletedCoordinateChart.monomial; push_cast; rfl
  have hxm' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CompletedCoordinateChart.monomial tA' α' = algebraMap E.A (away E.A (h : K)) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CompletedCoordinateChart.monomial (fun i => (⟨E.xp i, E.xpA i⟩ : E.A)) E.α) := by
    show Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CompletedCoordinateChart.monomial (fun i => algebraMap E.A _ (Fin.append (fun i => ⟨E.xp i, E.xpA i⟩) c i)) (Fin.append E.α fun _ => 0) = _
    rw [← map_monomial, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CompletedCoordinateChart.PBasisLocalization.monomial_append_zero]
  have hcoe : ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CompletedCoordinateChart.monomial tA' α' : away E.A (h : K)) : K) = ∏ i, E.xp i ^ E.α i := by rw [hxm', e1, hxmK]
  have hp0K : (p : K) ≠ 0 := fun h' =>
    hB.p_ne_zero (FaithfulSMul.algebraMap_injective Λ K (by rw [map_natCast, map_zero]; exact h'))
  have hm0ne : (∏ i, E.xp i ^ E.α i) ≠ 0 := fun h' => hp0K (by rw [E.hpg, h', zero_mul])
  have hpA'' : (p : away E.A (h : K)) = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CompletedCoordinateChart.monomial tA' α' * algebraMap E.A _ ⟨E.g1, E.g1A⟩ := by
    rw [hxm', ← map_mul, ← hpB, map_natCast]
  have htA'K : ∀ i, ((tA' i : away E.A (h : K)) : K) ∈ F.G.pc (wt i) := by
    intro i
    refine Fin.addCases (fun k => ?_) (fun k => ?_) i
    · show ((algebraMap E.A _ (Fin.append (fun i => (⟨E.xp i, E.xpA i⟩ : E.A)) c (Fin.castAdd D' k)) :
        away E.A (h : K)) : K) ∈ F.G.pc (Fin.append E.dx lc (Fin.castAdd D' k))
      rw [e1, Fin.append_left, Fin.append_left]; exact E.xpd k
    · show ((algebraMap E.A _ (Fin.append (fun i => (⟨E.xp i, E.xpA i⟩ : E.A)) c (Fin.natAdd E.nr k)) :
        away E.A (h : K)) : K) ∈ F.G.pc (Fin.append E.dx lc (Fin.natAdd E.nr k))
      rw [e1, Fin.append_right, Fin.append_right]; exact mem_subalgebraPiece_iff.1 (hclc k)
  have hm1 : ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CompletedCoordinateChart.monomial tA' α' : away E.A (h : K)) : K) ∈ F.G.pc (∑ i, α' i • wt i) := by
    unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CompletedCoordinateChart.monomial; push_cast
    exact prod_mem_piece F.G _ _ _ (fun i _ => pow_mem_piece F.G (htA'K i) (α' i))
  have hgK : ((algebraMap E.A (away E.A (h : K)) ⟨E.g1, E.g1A⟩ : away E.A (h : K)) : K) ∈
      F.G.pc (-∑ i, α' i • wt i) := by
    have hne0 : ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CompletedCoordinateChart.monomial tA' α' : away E.A (h : K)) : K) ≠ 0 := by rw [hcoe]; exact hm0ne
    have hcast : (p : K) = ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CompletedCoordinateChart.monomial tA' α' : away E.A (h : K)) : K) *
        ((algebraMap E.A (away E.A (h : K)) ⟨E.g1, E.g1A⟩ : away E.A (h : K)) : K) := by
      have := congrArg (fun z : away E.A (h : K) => (z : K)) hpA''
      exact this
    have e : ((algebraMap E.A (away E.A (h : K)) ⟨E.g1, E.g1A⟩ : away E.A (h : K)) : K) =
        (p : K) * ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CompletedCoordinateChart.monomial tA' α' : away E.A (h : K)) : K)⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq₀ hne0, hcast, mul_comm]
    rw [e]
    have := F.G.mul _ _ _ _ (natCast_mem_piece_zero F.G p) (F.G.inv _ _ hm1)
    rwa [zero_add] at this
  have hxs : ∀ i ∈ Finset.univ.filter (fun i => α' i ≠ 0), (i : ℕ) < E.nr := by
    intro i hi
    have hi' := (Finset.mem_filter.1 hi).2
    revert hi'
    refine Fin.addCases (fun k _ => by simp) (fun k hk => ?_) i
    exact absurd (by simp [α']) hk
  let νA' : (away E.A (h : K))ˣ := ⟨algebraMap E.A _ ⟨ν, hνB⟩, algebraMap E.A _ ⟨ν⁻¹, hνi⟩,
    by rw [← map_mul, show (⟨ν, hνB⟩ : E.A) * ⟨ν⁻¹, hνi⟩ = 1 from Subtype.ext (mul_inv_cancel₀ hν0)]; exact map_one _,
    by rw [← map_mul, show (⟨ν⁻¹, hνi⟩ : E.A) * ⟨ν, hνB⟩ = 1 from Subtype.ext (inv_mul_cancel₀ hν0)]; exact map_one _⟩
  have hνtail := exists_monomial_params_adapted_to_last_weight hb hA'x hxl (hasUnitOfEachUnitWeight_away E.units h.2 ⟨dh, hhd⟩ hhx) E.xp
    (homogeneousNonUnitsMemSpan_away E.nak h.2 ⟨dh, hhd⟩ hhx hA'x) hIntx hmΛx hd0 (dvd_last_weight_of_away hdiv h.2 ⟨dh, hhd⟩ hhx) tA' wt
    (fun k => by show ((algebraMap E.A _ (Fin.append _ c (Fin.castAdd D' k)) : away E.A (h : K)) : K) = _
                 rw [e1, Fin.append_left])
    (fun k => ⟨hBx (E.xpA k), fun hu => E.xpy k ((E.iso (E.dx k) _ (E.xpA k) (E.xpd k)).2 hu)⟩) iν νA'
    (by show algebraMap E.A _ ⟨ν, hνB⟩ = algebraMap E.A _ (Fin.append _ c (Fin.natAdd E.nr iν))
        rw [Fin.append_right, hciν])
    (by show ((algebraMap E.A _ ⟨ν⁻¹, hνi⟩ : away E.A (h : K)) : K) =
          ((algebraMap E.A _ ⟨ν, hνB⟩ : away E.A (h : K)) : K)⁻¹
        rw [e1, e1])
    (by show ((algebraMap E.A _ ⟨ν, hνB⟩ : away E.A (h : K)) : K) ∈ F.G.pc (Fin.append E.dx lc (Fin.natAdd E.nr iν))
        rw [e1, Fin.append_right, hlciν]; exact hνw)
    (by show Fin.append E.dx lc (Fin.natAdd E.nr iν) (Fin.last j) = d
        rw [Fin.append_right, hlciν, hνd])
    (fun k hk => by show Fin.append E.dx lc (Fin.natAdd E.nr k) (Fin.last j) = 0
                    rw [Fin.append_right]; exact hlast k hk)
    _ hxs
  refine ⟨x, away E.A (h : K), E.nr + D', Finset.univ.filter (fun i => α' i ≠ 0), α', tA',
    algebraMap E.A _ ⟨E.g1, E.g1A⟩, Rb, i1, i2, i3, tb,
    eb.trans (Ideal.quotEquivOfEq (by rw [← map_monomial])), wt, -∑ i, α' i • wt i, hA'c, hA'V, hRA', ?_,
    fun i hi => Nat.one_le_iff_ne_zero.2 (Finset.mem_filter.1 hi).2, fun i hi => by simpa using hi, hpA'', ?_,
    fun R' hR' => by rw [hcoe]; exact E.hpi R' (hspA' R' hR'), htb, ?_, hA'i, htA'K, hgK, neg_add_cancel _, ?_,
    fun f hf => hleA (E.memT f hf), hZx, hxR, hxA', hνtail⟩
  · obtain ⟨i0, hi0⟩ := E.hα
    exact ⟨Fin.castAdd D' i0, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa [α'] using hi0⟩⟩
  · show IsSMulRegular _ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CompletedCoordinateChart.monomial (fun i => algebraMap E.A (away E.A (h : K)) (Fin.append _ c i)) α')
    rw [← map_monomial]; exact hreg
  · intro i
    rw [RingEquiv.trans_apply, heb i, Ideal.quotEquivOfEq_mk]
  · intro i hi
    have hi' := (Finset.mem_filter.1 hi).2
    revert hi'
    refine Fin.addCases (fun k hk => ?_) (fun k hk => ?_) i
    · show ((algebraMap E.A _ (Fin.append _ c (Fin.castAdd D' k)) : away E.A (h : K)) : K) ∈ nonUnitsIn R
      rw [e1, Fin.append_left]
      exact E.xsR k (by simpa [α'] using hk)
    · exact absurd (by simp [α']) hk

end HomogeneousOrbitCharts
end HomogeneousChartData
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
