import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MonomialGeneratorsAtBoundary.WittVectorResidue
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TorusOrbitGenerators.WittVectorResidue
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity NNReal

universe u w w'

theorem untiltNorm_le_pow_of_mem_adicIdeal_pow {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
    (Vp : PerfectCompleteValuation p O) {n nB l : ℕ} {S : Type w} [CommRing S] {SB : Type w'} [CommRing SB]
    {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S} {CB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p nB SB} {B : BaseLogLift p CB l C} {N : ℕ} {S₁ : Type w}
    [CommRing S₁] (G : NaturalPolydiscChart p B N S₁) (J : S₁ →+* WittVector p O) (hJd : IsDistinguished Vp (J G.FFn))
    (hg : untiltNorm Vp (J G.FFn) (J G.g) = 1) (M : ℕ) (r : S₁)
    (hr : G.φ (Ideal.Quotient.mk (Ideal.span {G.FFn}) r) ∈ (adicIdeal p G.toNaturalPolydiscAlgebra).map G.φ ^ M) :
    (untiltNorm Vp (J G.FFn) (J r) : ℝ) ≤ (untiltNorm Vp (J G.FFn) (J (G.ι₁ C.monomial)) : ℝ) ^ M := by
  obtain ⟨-, hNmul, hNadd, -, hN0, hNle, hNc, -, -, hNu, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp _ hJd
  have h01 : ∀ x, 0 ≤ (untiltNorm Vp (J G.FFn) (J x) : ℝ) ∧ (untiltNorm Vp (J G.FFn) (J x) : ℝ) ≤ 1 :=
    fun x => ⟨NNReal.coe_nonneg _, by exact_mod_cast hNle _⟩
  have hmul : ∀ x y, (untiltNorm Vp (J G.FFn) (J (x * y)) : ℝ) =
      (untiltNorm Vp (J G.FFn) (J x) : ℝ) * (untiltNorm Vp (J G.FFn) (J y) : ℝ) :=
    fun x y => by simp only [map_mul, hNmul, NNReal.coe_mul]
  have hadd : ∀ x y, (untiltNorm Vp (J G.FFn) (J (x + y)) : ℝ) ≤
      max (untiltNorm Vp (J G.FFn) (J x) : ℝ) (untiltNorm Vp (J G.FFn) (J y) : ℝ) := fun x y => by
    rw [map_add]; exact_mod_cast hNadd _ _
  have hFF0 : (untiltNorm Vp (J G.FFn) (J G.FFn) : ℝ) = 0 := by
    rw [(hN0 _).2 (Ideal.subset_span rfl)]; rfl
  have h00 : (untiltNorm Vp (J G.FFn) (J 0) : ℝ) = 0 := by
    rw [map_zero, (hN0 _).2 (Ideal.zero_mem _)]; rfl
  have hp : (untiltNorm Vp (J G.FFn) (J (p : S₁)) : ℝ) ≤ (untiltNorm Vp (J G.FFn) (J (G.ι₁ C.monomial)) : ℝ) := by
    have hx : G.ι₁ C.monomial ∈ Ideal.span ({G.FFn, G.ι₁ C.monomial} : Set S₁) := Ideal.subset_span (by simp)
    have hF : G.FFn ∈ Ideal.span ({G.FFn, G.ι₁ C.monomial} : Set S₁) := Ideal.subset_span (by simp)
    have hd : G.FFn - G.ι₁ (C.definingEquation p) ∈ Ideal.span ({G.FFn, G.ι₁ C.monomial} : Set S₁) := by
      refine (Ideal.span_le.2 ?_) G.hFFmod
      rintro _ ⟨i, rfl⟩
      exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ hx)
    have e : (p : S₁) = G.FFn - (G.FFn - G.ι₁ (C.definingEquation p)) + G.ι₁ C.monomial * G.ι₁ C.g := by
      unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.definingEquation
      rw [map_sub, map_mul, map_natCast]; ring
    refine apply_le_of_mem_span (fun x => (untiltNorm Vp (J G.FFn) (J x) : ℝ)) h01 hmul hadd h00
      (T := {G.FFn, G.ι₁ C.monomial}) (h01 _).1 ?_ ?_
    · rintro g (rfl | rfl)
      · exact hFF0.le.trans (h01 _).1
      · exact le_rfl
    · rw [e]; exact Ideal.add_mem _ (Ideal.sub_mem _ hF hd) (Ideal.mul_mem_right _ _ hx)
  obtain ⟨k, hk⟩ := G.loc.inj M _ hr
  have hcc : adicIdeal p G.toNaturalPolydiscAlgebra =
      (Ideal.span ({(p : S₁), G.ι₁ C.monomial} : Set S₁)).map (Ideal.Quotient.mk (Ideal.span {G.FFn})) := by
    rw [Ideal.map_span, Set.image_pair, map_natCast]; rfl
  rw [hcc, ← Ideal.map_pow, ← map_pow, ← map_mul] at hk
  obtain ⟨y, hy, hye⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 hk
  have hyb := apply_le_pow_of_mem_span_pow (fun x => (untiltNorm Vp (J G.FFn) (J x) : ℝ)) h01 hmul hadd h00
    (T := {(p : S₁), G.ι₁ C.monomial}) (h01 (G.ι₁ C.monomial)).1 (by rintro g (rfl | rfl); exacts [hp, le_rfl]) M hy
  have hc : untiltNorm Vp (J G.FFn) (J y) = untiltNorm Vp (J G.FFn) (J (G.g ^ k * r)) := by
    apply hNc
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq.1 hye)
    rw [← map_sub, ← hc, map_mul]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  have hgk : ∀ k : ℕ, untiltNorm Vp (J G.FFn) (J (G.g ^ k)) = 1 := fun k => by
    induction k with
    | zero => rw [pow_zero, map_one]; exact hNu _ isUnit_one
    | succ k ih => rw [pow_succ, map_mul, hNmul, ih, hg, one_mul]
  rw [map_mul, hNmul, hgk, one_mul] at hc
  rw [← hc]; exact hyb

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TorusOrbitGenerators.WittVectorResidue
