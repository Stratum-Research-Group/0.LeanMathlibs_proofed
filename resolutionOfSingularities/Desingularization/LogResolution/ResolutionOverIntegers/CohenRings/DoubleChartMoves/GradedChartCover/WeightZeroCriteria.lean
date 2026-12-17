import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.GradedChartCover.NaturalPolydiscHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.GroupAlgebraCoaction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FormalEtaleLifts.FormalEtaleLiftCriteria
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.GradedAdicCompletion
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity

universe u

namespace GradingModPowers
variable {J : ℕ} {S : Type u} [CommRing S] {I : Ideal S} (𝒢 : GradedModPowers S I J)

abbrev pieceModPow (M : ℕ) : (Fin J → ℤ) → AddSubgroup (S ⧸ I ^ M) :=
  fun l => (𝒢.𝒜 l).map (Ideal.Quotient.mk (I ^ M)).toAddMonoidHom

theorem mk_mem_pieceModPow (M : ℕ) {l : Fin J → ℤ} {s : S} (h : s ∈ 𝒢.𝒜 l) :
    Ideal.Quotient.mk (I ^ M) s ∈ pieceModPow 𝒢 M l :=
  ⟨s, h, rfl⟩

theorem mem_homogeneous_of_forall_mk_mem_pieceModPow {l : Fin J → ℤ} {s : S} (h : ∀ M, Ideal.Quotient.mk (I ^ M) s ∈ pieceModPow 𝒢 M l) :
    s ∈ 𝒢.𝒜 l :=
  𝒢.closed l s fun M => by
    obtain ⟨s', hs', e⟩ := h M
    exact ⟨s', hs', Ideal.Quotient.eq.1 e.symm⟩

theorem one_mem_homogeneous_zero : (1 : S) ∈ 𝒢.𝒜 0 := mem_homogeneous_of_forall_mk_mem_pieceModPow 𝒢 fun M => by
  letI := 𝒢.graded M
  rw [map_one]
  exact SetLike.GradedOne.one_mem (A := pieceModPow 𝒢 M)

theorem mul_mem_homogeneous {l l' : Fin J → ℤ} {a b : S} (ha : a ∈ 𝒢.𝒜 l) (hb : b ∈ 𝒢.𝒜 l') :
    a * b ∈ 𝒢.𝒜 (l + l') :=
  mem_homogeneous_of_forall_mk_mem_pieceModPow 𝒢 fun M => by
    letI := 𝒢.graded M
    rw [map_mul]
    exact SetLike.GradedMul.mul_mem (A := pieceModPow 𝒢 M) (mk_mem_pieceModPow 𝒢 M ha) (mk_mem_pieceModPow 𝒢 M hb)

theorem mul_mem_homogeneous_zero {a b : S} (ha : a ∈ 𝒢.𝒜 0) (hb : b ∈ 𝒢.𝒜 0) : a * b ∈ 𝒢.𝒜 0 := by
  simpa using mul_mem_homogeneous 𝒢 ha hb

theorem coaction_coeff {R : Type u} [CommRing R] (𝒜 : (Fin J → ℤ) → AddSubgroup R) [GradedRing 𝒜]
    (a : R) (k : Fin J → ℤ) :
    (HomogeneousChartData.coaction 𝒜 a).coeff k = (DirectSum.decompose 𝒜 a k : R) := by
  induction a using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | @homogeneous i m =>
    rw [HomogeneousChartData.coaction_of_mem 𝒜 m.2, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with h
    · subst h
      rw [DirectSum.decompose_of_mem_same 𝒜 m.2]
    · rw [DirectSum.decompose_of_mem_ne 𝒜 m.2 h]
  | add m m' hm hm' =>
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hm, hm', DirectSum.decompose_add,
      DirectSum.add_apply, AddSubgroup.coe_add]

end GradingModPowers

theorem weightZeroOfMulEqWeightZero : WeightZeroOfMulEqWeightZero.{u} := by
  intro J S _ _ I 𝒢 a b v ha hb hreg hab
  obtain ⟨k, hk⟩ := Ideal.exists_pow_inf_eq_pow_smul I (Ideal.span {b} : Submodule S S)
  refine 𝒢.closed 0 v fun M => ?_
  letI := 𝒢.graded (M + k)
  obtain ⟨s₀, hs₀, e₀⟩ :=
    (DirectSum.decompose (GradingModPowers.pieceModPow 𝒢 (M + k)) (Ideal.Quotient.mk (I ^ (M + k)) v) 0).2
  refine ⟨s₀, hs₀, ?_⟩
  have e1 := DirectSum.coe_decompose_mul_add_of_right_mem (GradingModPowers.pieceModPow 𝒢 (M + k)) (i := 0) (j := 0)
    (a := Ideal.Quotient.mk (I ^ (M + k)) v) (GradingModPowers.mk_mem_pieceModPow 𝒢 (M + k) hb)
  rw [add_zero, ← map_mul, ← hab, DirectSum.decompose_of_mem_same _ (GradingModPowers.mk_mem_pieceModPow 𝒢 (M + k) ha),
    ← e₀] at e1
  have e2 : (v - s₀) * b ∈ I ^ (M + k) := by
    rw [sub_mul, ← hab]
    exact Ideal.Quotient.eq.1 (by rw [map_mul]; exact e1)
  have e3 : (v - s₀) * b ∈ (I ^ (M + k) • ⊤ ⊓ Ideal.span {b} : Submodule S S) :=
    ⟨by simpa using e2, Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self b)⟩
  rw [hk (M + k) (Nat.le_add_left k M), Nat.add_sub_cancel] at e3
  have e4 : (v - s₀) * b ∈ I ^ M * Ideal.span {b} := Submodule.smul_mono le_rfl inf_le_right e3
  obtain ⟨y, hy, e5⟩ := Ideal.mem_mul_span_singleton.1 e4
  have : y = v - s₀ := hreg (by simp only [smul_eq_mul]; rw [mul_comm b y, e5, mul_comm])
  exact this ▸ hy

theorem map_mem_homogeneous_zero_of_isPBasisPair {p : ℕ} {SB : Type u} [CommRing SB] {d : ℕ} {tB : Fin d → SB}
    (hF : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsPBasisPair p tB) {J : ℕ}
    {S₁ B : Type u} [CommRing S₁] [IsNoetherianRing S₁] [CommRing B]
    (𝒜 : (Fin J → ℤ) → AddSubgroup B) [GradedRing 𝒜]
    (q : S₁ →+* B) (I₀ : Ideal S₁) (M N : ℕ) (hM : ∀ x ∈ I₀ ^ M, q x = 0)
    (hN : (p : S₁) ^ N ∈ I₀) {r : ℕ}
    (gen : Fin r → S₁) (w : Fin r → Fin J → ℤ) (hgen : ∀ i, q (gen i) ∈ 𝒜 (w i))
    (hle : Ideal.span (Set.range gen) ≤ I₀) (f : SB →+* S₁) (g : SB → S₁)
    (hg : ∀ s, q (g s) ∈ 𝒜 0)
    (hft : ∀ i, q (f (tB i)) ∈ 𝒜 0) (hfg : ∀ s, f s - g s ∈ Ideal.span (Set.range gen))
    (s : SB) : q (f s) ∈ 𝒜 0 := by
  obtain ⟨al, hal⟩ : ∃ al : S₁ →+* AddMonoidAlgebra B (Fin J → ℤ),
      ∀ x, al x = AddMonoidAlgebra.single 0 (q x) :=
    ⟨(AddMonoidAlgebra.singleZeroRingHom).comp q, fun _ => rfl⟩
  obtain ⟨co, hco⟩ : ∃ co : S₁ →+* AddMonoidAlgebra B (Fin J → ℤ),
      ∀ x, co x = HomogeneousChartData.coaction 𝒜 (q x) :=
    ⟨(HomogeneousChartData.coaction 𝒜).comp q, fun _ => rfl⟩
  have h0 : ∀ x, q x ∈ 𝒜 0 → co x = al x := fun x hx => by
    rw [hco, hal, HomogeneousChartData.coaction_of_mem 𝒜 hx]
  have hpow : (I₀.map al) ^ M = ⊥ := by
    rw [← Ideal.map_pow, Ideal.map_eq_bot_iff_le_ker]
    intro x hx
    rw [RingHom.mem_ker, hal, hM x hx, AddMonoidAlgebra.single_zero]
  have hpN : ((p : ℕ) : AddMonoidAlgebra B (Fin J → ℤ)) ^ N ∈ I₀.map al := by
    have := Ideal.mem_map_of_mem al hN
    rwa [map_pow, map_natCast] at this
  have hT : FormalEtaleTarget p (I₀.map al) ((Ideal.span (Set.range gen)).map al) :=
    ⟨Ideal.FG.map (IsNoetherian.noetherian I₀) al,
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.UntiltPointConstruction.isAdicComplete_of_pow_eq_bot _ M hpow,
      ⟨N, hpN⟩, Ideal.map_mono hle, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.UntiltPointConstruction.isAdicClosed_of_pow_eq_bot _ M hpow _⟩
  have hcl : (Ideal.span (Set.range gen)).map co ≤ (Ideal.span (Set.range gen)).map al := by
    rw [Ideal.map_span co, Ideal.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    have e : co (gen i) = al (gen i) * AddMonoidAlgebra.single (w i) 1 := by
      rw [hal, AddMonoidAlgebra.single_mul_single, zero_add, mul_one, hco,
        HomogeneousChartData.coaction_of_mem 𝒜 (hgen i)]
    rw [SetLike.mem_coe, e]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨i, rfl⟩))
  have key := FormalEtaleLiftUniqueness.formalEtaleLiftUnique p SB d tB hF _ _ _ hT (co.comp f) (al.comp f)
    (fun i => h0 _ (hft i)) (fun x => by
      have e : (co.comp f) x - (al.comp f) x = co (f x - g x) - al (f x - g x) := by
        rw [RingHom.comp_apply, RingHom.comp_apply, map_sub, map_sub, h0 _ (hg x)]
        ring
      rw [e]
      exact Ideal.sub_mem _ (hcl (Ideal.mem_map_of_mem _ (hfg x))) (Ideal.mem_map_of_mem _ (hfg x)))
  have e : co (f s) = al (f s) := RingHom.congr_fun key s
  have e2 := GradingModPowers.coaction_coeff 𝒜 (q (f s)) 0
  rw [← hco, e, hal, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] at e2
  rw [e2]
  exact (DirectSum.decompose 𝒜 (q (f s)) 0).2

theorem weightZeroOfCongrModHomogeneous (p : ℕ) : WeightZeroOfCongrModHomogeneous.{u} p := by
  intro SB _ d tB hF J S₁ _ _ I₀ ⟨N, hN⟩ 𝒢 r gen w hgen hle f g hg hft hfg s
  refine GradingModPowers.mem_homogeneous_of_forall_mk_mem_pieceModPow 𝒢 fun M => ?_
  exact @map_mem_homogeneous_zero_of_isPBasisPair p SB _ d tB hF J S₁ _ _ _ _ (GradingModPowers.pieceModPow 𝒢 M) (𝒢.graded M)
    (Ideal.Quotient.mk (I₀ ^ M)) I₀ M N
    (fun x hx => Ideal.Quotient.eq_zero_iff_mem.2 hx) hN r gen w
    (fun i => GradingModPowers.mk_mem_pieceModPow 𝒢 M (hgen i)) hle f g
    (fun s => GradingModPowers.mk_mem_pieceModPow 𝒢 M (hg s)) (fun i => GradingModPowers.mk_mem_pieceModPow 𝒢 M (hft i)) hfg s

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.GradedAdicCompletion
