import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.SemistableReductionData.ComparisonShift
open scoped NNReal
open KaehlerDifferential
universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ValuationTransfer

open Desingularization.SemistableReduction.RegularModels.LocalUniformization Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ReductionImplications Desingularization.SemistableReduction.RegularModels.MixedCharacteristic

theorem inductive_bound (hA : HasPreparation.{u}) (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [CharZero k] (Ω : Type u) [Field Ω] [Algebra k Ω]
    [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0) [Tilting.MixedCharValuedField p w]
    (hG : type_of% (let h := _; let _ := TiltOfAlgebraicClosure.tilt_isAlgClosedNontrivialCountableValued (p := p) (k := k) (w := w) h; h))
    (K : IntermediateField k Ω) (n : ℕ) (H : ℝ≥0) (LL Lf : IntermediateField (TiltOfAlgebraicClosure.completedAlgebraicClosureTilt p w k) (Tilting.tiltMaximalIdeal p w))
    (Cf : LocalUniformization.MonomialChart (Tilting.tiltFieldValuation p w) Lf) (hS : ModelWithUniformizer p w (Tilting.tiltFieldValuation p w) (Tilting.untiltField p w) K n H LL Lf Cf)
    (e : Fin n ≃ Cf.Index) (τ₂ : Fin n → Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ReductionImplications.valuationRing w K)
    (hτ₂ : ∀ j, IsNearWithinTwo p w (Tilting.untiltField p w) (τ₂ j : Ω) (tauConstant (Tilting.tiltFieldValuation p w) Cf (e j))) : IsGoodBasis w (H ^ 4) K τ₂ := by
  classical
  have : IsAlgClosed (Tilting.tiltMaximalIdeal p w) := TiltOfAlgebraicClosure.tiltAlgClosure_isAlgClosed
  have : IsAlgClosed k := hG.1
  obtain ⟨E, τ, τf, hgood, hsmE, hsh, hT⟩ := hS.datum
  obtain ⟨hvffL, hthick, hLfLL, hdense, -⟩ := hS.model
  obtain ⟨⟨hH4, -⟩, hH8⟩ := hS.eta
  obtain ⟨hbasis, hτE, d, hdτ, hd⟩ := hgood
  have hH : 1 < H := by
    by_contra h
    exact absurd hH4 (not_lt.2 (pow_le_one' (not_lt.1 h) 4))
  have hc : 4 ≤ goodBasisConstant p n := by
    have h2 : 4 ≤ 4 * p := by have := (Fact.out : p.Prime).pos; omega
    unfold goodBasisConstant baseConstant
    exact Nat.le_add_right_of_le (Nat.le_add_right_of_le (Nat.le_add_right_of_le h2))
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = NNReal.sqrt (w (p : Ω)) := ⟨_, rfl⟩
  have hX : δ * E * E * H ^ 4 < 1 := by rw [hδ]; exact valuation_bounds _ E H (goodBasisConstant p n) hc hsmE.1 hsmE.2 hH hH8
  have hδsq : ∀ x : Ω, w x ^ 2 ≤ w (p : Ω) ↔ w x ≤ δ := fun x => by rw [hδ]; exact NNReal.le_sqrt_iff_sq_le.symm
  have hp1 : w (p : Ω) ≤ 1 := (Tilting.MixedCharValuedField.wp_lt).le
  have hpδ : w (p : Ω) ≤ δ := by
    rw [← hδsq, sq]; exact mul_le_of_le_one_left zero_le hp1
  have hδpos : 0 < δ := lt_of_lt_of_le (Tilting.norm_p_pos (p := p) (w := w)) hpδ
  have hδH : δ * H < 1 := by
    refine lt_of_le_of_lt ?_ hX
    calc δ * H = δ * 1 * 1 * H := by ring
      _ ≤ δ * E * E * H ^ 4 := by
        gcongr
        · exact hsmE.1.le
        · exact hsmE.1.le
        · exact le_self_pow₀ hH.le (by norm_num)
  have hδ1 : δ ≤ 1 := (le_mul_of_one_le_right zero_le hH.le).trans hδH.le
  choose ψ hψ using fun z => exists_function (k := k) hsh hT hLfLL z
  simp only [← hδ] at hψ
  have hshz1 : ∀ z : (restrict (Tilting.tiltFieldValuation p w) Lf).integer, w (Tilting.untiltField p w ((z : Lf) : Tilting.tiltMaximalIdeal p w)) ≤ 1 := fun z => by
    rw [Tilting.norm_fracSharp]; exact z.2
  have hψ1 : ∀ z, restrict w K (ψ z) ≤ 1 := fun z => by
    change w (ψ z : Ω) ≤ 1
    have : (ψ z : Ω) = Tilting.untiltField p w ((z : Lf) : Tilting.tiltMaximalIdeal p w) - (Tilting.untiltField p w ((z : Lf) : Tilting.tiltMaximalIdeal p w) - (ψ z : Ω)) := by ring
    rw [this]
    exact (w.map_sub _ _).trans (max_le (hshz1 z) ((hψ z).trans hδ1))
  have hψ' : ∀ z, w ((ψ z : Ω) - Tilting.untiltField p w ((z : Lf) : Tilting.tiltMaximalIdeal p w)) ≤ δ := fun z => by
    rw [Valuation.map_sub_swap]; exact hψ z
  have hadd : ∀ x y, restrict w K (ψ (x + y) - (ψ x + ψ y)) ≤ δ := fun x y => by
    change w ((ψ (x + y) : Ω) - ((ψ x : Ω) + (ψ y : Ω))) ≤ δ
    refine valuation_sub_lt_trans w (valuation_sub_lt_trans w (hψ' (x + y)) ((shift_add ((x : Lf) : Tilting.tiltMaximalIdeal p w) ((y : Lf) : Tilting.tiltMaximalIdeal p w) x.2 y.2).trans hpδ)) ?_
    have : Tilting.untiltField p w ((x : Lf) : Tilting.tiltMaximalIdeal p w) + Tilting.untiltField p w ((y : Lf) : Tilting.tiltMaximalIdeal p w) - ((ψ x : Ω) + (ψ y : Ω))
        = (Tilting.untiltField p w ((x : Lf) : Tilting.tiltMaximalIdeal p w) - (ψ x : Ω)) + (Tilting.untiltField p w ((y : Lf) : Tilting.tiltMaximalIdeal p w) - (ψ y : Ω)) := by ring
    rw [this]
    exact (w.map_add _ _).trans (max_le (hψ x) (hψ y))
  have hmul : ∀ x y, restrict w K (ψ (x * y) - ψ x * ψ y) ≤ δ := fun x y => by
    change w ((ψ (x * y) : Ω) - (ψ x : Ω) * (ψ y : Ω)) ≤ δ
    refine valuation_sub_lt_trans w (hψ' (x * y)) ?_
    have : Tilting.untiltField p w (((x * y : (restrict (Tilting.tiltFieldValuation p w) Lf).integer) : Lf) : Tilting.tiltMaximalIdeal p w) - (ψ x : Ω) * (ψ y : Ω)
        = Tilting.untiltField p w ((x : Lf) : Tilting.tiltMaximalIdeal p w) * (Tilting.untiltField p w ((y : Lf) : Tilting.tiltMaximalIdeal p w) - (ψ y : Ω))
          + (ψ y : Ω) * (Tilting.untiltField p w ((x : Lf) : Tilting.tiltMaximalIdeal p w) - (ψ x : Ω)) := by
      have e1 : Tilting.untiltField p w (((x * y : (restrict (Tilting.tiltFieldValuation p w) Lf).integer) : Lf) : Tilting.tiltMaximalIdeal p w)
          = Tilting.untiltField p w ((x : Lf) : Tilting.tiltMaximalIdeal p w) * Tilting.untiltField p w ((y : Lf) : Tilting.tiltMaximalIdeal p w) := map_mul _ _ _
      rw [e1]; ring
    rw [this]
    refine (w.map_add _ _).trans (max_le ?_ ?_)
    · rw [map_mul]; exact (mul_le_of_le_one_left zero_le (hshz1 x)).trans (hψ y)
    · rw [map_mul]; exact (mul_le_of_le_one_left zero_le (hψ1 y)).trans (hψ x)
  have hsurj : ∀ h : K, restrict w K h ≤ 1 → ∃ s, restrict w K (ψ s - h) ≤ δ := by
    intro h hh
    have hmem : (h : Ω) ∈ level p (Tilting.untiltField p w) K τf 0 := (le_sup_left : K ≤ _) h.2
    obtain ⟨z, hz, hzh⟩ := hT.onto 0 h hmem hh
    rw [comparison_eq_zero, hδsq] at hzh
    have hzLL : z ∈ LL := (hT.ring z hz.1).2 hz
    obtain ⟨y, hy, hyz⟩ := hdense z hzLL δ hδpos
    have hzy1 : Tilting.tiltFieldValuation p w (z - y) ≤ 1 := hyz.le.trans hδ1
    have hy1 : Tilting.tiltFieldValuation p w y ≤ 1 := by
      have : y = z - (z - y) := by ring
      rw [this]
      exact ((Tilting.tiltFieldValuation p w).map_sub _ _).trans (max_le hz.1 hzy1)
    refine ⟨⟨⟨y, hy⟩, hy1⟩, ?_⟩
    have h2 : w (Tilting.untiltField p w y - Tilting.untiltField p w z) ≤ δ := by
      have h3 := shift_add y (z - y) hy1 hzy1
      rw [add_sub_cancel] at h3
      have : Tilting.untiltField p w y - Tilting.untiltField p w z
          = - ((Tilting.untiltField p w z - (Tilting.untiltField p w y + Tilting.untiltField p w (z - y))) + Tilting.untiltField p w (z - y)) := by ring
      rw [this, Valuation.map_neg]
      refine (w.map_add _ _).trans (max_le (h3.trans hpδ) ?_)
      rw [Tilting.norm_fracSharp]; exact hyz.le
    exact valuation_sub_lt_trans w (valuation_sub_lt_trans w (hψ' _) h2) hzh
  obtain ⟨u, hu⟩ : ∃ u, u = NNReal.sqrt H := ⟨_, rfl⟩
  have huu : u * u = H := by rw [hu]; exact NNReal.mul_self_sqrt H
  have hu1 : 1 < u := by
    by_contra h
    have : u * u ≤ 1 := mul_le_one' (not_lt.1 h) (not_lt.1 h)
    rw [huu] at this
    exact absurd hH (not_lt.2 this)
  have hHpos : 0 < H := lt_trans one_pos hH
  have hupos : 0 < u := lt_trans one_pos hu1
  have hH3pos : 0 < H ^ 3 := pow_pos hHpos 3
  obtain ⟨a₀, -, hlow, hup⟩ := PositiveCharacteristic.CountableValuedDensity.dense_of_isAlgClosedNontrivialCountableValued hG (a := (H ^ 3 * u)⁻¹) (b := (H ^ 3)⁻¹) (inv_pos.2 (mul_pos hH3pos hupos))
    (inv_strictAnti₀ hH3pos (lt_mul_of_one_lt_right hH3pos hu1))
  have haH3 : w (algebraMap k Ω a₀) * H ^ 3 ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hup.le (zero_le (a := H ^ 3))
    rwa [inv_mul_cancel₀ hH3pos.ne'] at this
  have ha1 : w (algebraMap k Ω a₀) ≤ 1 :=
    (le_mul_of_one_le_right zero_le (one_le_pow₀ hH.le)).trans haH3
  have hlow' : 1 < w (algebraMap k Ω a₀) * (H ^ 3 * u) := by
    have := mul_lt_mul_of_pos_right hlow (mul_pos hH3pos hupos)
    rwa [inv_mul_cancel₀ (mul_pos hH3pos hupos).ne'] at this
  obtain ⟨ab, hab, hsab⟩ := TiltOfAlgebraicClosure.exists_sharp_eq_of_mem_tilt (p := p) (w := w) a₀
  have hwab : Tilting.tiltFieldValuation p w ab = w (algebraMap k Ω a₀) := by rw [← Tilting.norm_fracSharp, hsab]
  let aO : LocalUniformization.valuationRing (TiltOfAlgebraicClosure.completedAlgebraicClosureTilt p w k) (Tilting.tiltFieldValuation p w) := ⟨⟨ab, hab⟩, by
    change Tilting.tiltFieldValuation p w ab ≤ 1
    rw [hwab]; exact ha1⟩
  let τ₁ : Fin n → Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ReductionImplications.valuationRing (Tilting.tiltFieldValuation p w) Lf := fun j =>
    ⟨tauConstant (Tilting.tiltFieldValuation p w) Cf (e j), Cf.mem_field (mem_of_isAlgClosedNontrivialCountableValued Cf _), Cf.le_one (mem_of_isAlgClosedNontrivialCountableValued Cf _)⟩
  obtain ⟨-, hkill⟩ := hA p (TiltOfAlgebraicClosure.completedAlgebraicClosureTilt p w k) (Tilting.tiltMaximalIdeal p w) (Tilting.tiltFieldValuation p w) (TiltOfAlgebraicClosure.tilt_isAlgClosedNontrivialCountableValued hG) Lf Cf H hvffL hthick hH hS.eps hS.pi
    n e τ₁ (fun _ => rfl) aO (by
      change Tilting.tiltFieldValuation p w ab * H ^ 3 ≤ 1
      rw [hwab]; exact haH3)
  let _ := FormalSmoothness.integralAlgebra ((Tilting.tiltFieldValuation p w).comap (algebraMap (TiltOfAlgebraicClosure.completedAlgebraicClosureTilt p w k) (Tilting.tiltMaximalIdeal p w))) (restrict (Tilting.tiltFieldValuation p w) Lf) (fun _ => rfl)
  have hconst : ∀ γ : LocalUniformization.valuationRing (TiltOfAlgebraicClosure.completedAlgebraicClosureTilt p w k) (Tilting.tiltFieldValuation p w), ∃ c : k,
      restrict w K (ψ (algebraMap _ (restrict (Tilting.tiltFieldValuation p w) Lf).integer γ) - algebraMap k K c) ≤ δ := by
    intro γ
    have h0 := (TiltOfAlgebraicClosure.mem_tilt.1 γ.1.2) 0
    rw [TiltOfAlgebraicClosure.pthRoot_zero] at h0
    obtain ⟨c, hc, hcl⟩ := h0 δ hδpos
    obtain ⟨c₀, rfl⟩ := IntermediateField.mem_bot.1 hc
    exact ⟨c₀, valuation_sub_lt_trans w (hψ' _) hcl.le⟩
  have hτ : ∀ j, restrict w K (ψ (toValuationRing (τ₁ j)) - toField (τ₂ j)) ≤ δ := fun j =>
    valuation_sub_lt_trans w (hψ' _) ((hδsq _).1 (hτ₂ j))
  have ha : restrict w K (ψ (algebraMap _ (restrict (Tilting.tiltFieldValuation p w) Lf).integer aO) - algebraMap k K a₀) ≤ δ := by
    have := hψ' (algebraMap _ (restrict (Tilting.tiltFieldValuation p w) Lf).integer aO)
    change w ((ψ (algebraMap _ (restrict (Tilting.tiltFieldValuation p w) Lf).integer aO) : Ω) - Tilting.untiltField p w ab) ≤ δ at this
    rw [hsab] at this
    exact this
  have key := of_eq_zero (restrict w K) d (fun j => toField (τ₂ j)) E δ hd (fun i => toValuationRing (τ₁ i)) ψ hψ1 hadd hmul hsurj hconst hτ
    (algebraMap _ (restrict (Tilting.tiltFieldValuation p w) Lf).integer aO) (fun s => hkill _) (algebraMap k K a₀) ha1 ha
  have hpiH : 1 < H * Tilting.tiltFieldValuation p w (algebraMap (TiltOfAlgebraicClosure.completedAlgebraicClosureTilt p w k) (Tilting.tiltMaximalIdeal p w) Cf.π) := by
    have := mul_lt_mul_of_pos_left hS.pi hHpos
    rwa [mul_inv_cancel₀ hHpos.ne'] at this
  have hnorm : ∀ j, w (τ₂ j : Ω) = Tilting.tiltFieldValuation p w (tauConstant (Tilting.tiltFieldValuation p w) Cf (e j)) := by
    intro j
    rw [← Tilting.norm_fracSharp]
    refine valuation_eq_of_valuation_sub_lt w ((hδsq _).1 (hτ₂ j)) ?_
    rw [Tilting.norm_fracSharp]
    have h1 : δ * H < Tilting.tiltFieldValuation p w (tauConstant (Tilting.tiltFieldValuation p w) Cf (e j)) * H := by
      calc δ * H < 1 := hδH
        _ < H * Tilting.tiltFieldValuation p w (algebraMap (TiltOfAlgebraicClosure.completedAlgebraicClosureTilt p w k) (Tilting.tiltMaximalIdeal p w) Cf.π) := hpiH
        _ ≤ H * Tilting.tiltFieldValuation p w (tauConstant (Tilting.tiltFieldValuation p w) Cf (e j)) := by gcongr; exact pi_le_of_isAlgClosedNontrivialCountableValued Cf _
        _ = _ := mul_comm _ _
    exact lt_of_mul_lt_mul_right h1 zero_le
  have hτ₂H : ∀ j, 1 ≤ H * w (τ₂ j : Ω) := fun j => by
    rw [hnorm]
    exact hpiH.le.trans (by gcongr; exact pi_le_of_isAlgClosedNontrivialCountableValued Cf _)
  have hτ₂0 : ∀ j, toField (τ₂ j) ≠ 0 := by
    intro j h0
    have h1 := hτ₂H j
    have h2 : (τ₂ j : Ω) = 0 := congrArg (fun x : K => (x : Ω)) h0
    rw [h2, map_zero, mul_zero] at h1
    exact absurd h1 (not_le.2 one_pos)
  have hsmall : δ * E * E < restrict w K (algebraMap k K a₀) := by
    change δ * E * E < w (algebraMap k Ω a₀)
    have h1 : δ * E * E * (H ^ 3 * u) < w (algebraMap k Ω a₀) * (H ^ 3 * u) := by
      calc δ * E * E * (H ^ 3 * u) ≤ δ * E * E * H ^ 4 := by
            gcongr
            calc H ^ 3 * u ≤ H ^ 3 * (u * u) := by gcongr; exact le_mul_of_one_le_right zero_le hu1.le
              _ = H ^ 4 := by rw [huu]; ring
        _ < 1 := hX
        _ < _ := hlow'
    exact lt_of_mul_lt_mul_right h1 zero_le
  have hF : u ≤ H ^ 4 * restrict w K (algebraMap k K a₀) := by
    change u ≤ H ^ 4 * w (algebraMap k Ω a₀)
    calc u = 1 * u := (one_mul u).symm
      _ ≤ w (algebraMap k Ω a₀) * (H ^ 3 * u) * u := by gcongr
      _ = H ^ 3 * (u * u) * w (algebraMap k Ω a₀) := by ring
      _ = H ^ 4 * w (algebraMap k Ω a₀) := by rw [huu]; ring
  have hscale : ∀ g : K, g ≠ 0 → ∃ c : k, restrict w K (algebraMap k K c * g) ≤ 1 ∧ 1 ≤ u * restrict w K (algebraMap k K c * g) := by
    intro g hg
    have hgpos : 0 < w (g : Ω) := by
      rw [pos_iff_ne_zero, Valuation.ne_zero_iff]
      exact fun h => hg (Subtype.ext h)
    obtain ⟨c, -, hc1, hc2⟩ := PositiveCharacteristic.CountableValuedDensity.dense_of_isAlgClosedNontrivialCountableValued hG (a := (u * w (g : Ω))⁻¹) (b := (w (g : Ω))⁻¹) (inv_pos.2 (mul_pos hupos hgpos))
      (inv_strictAnti₀ hgpos (lt_mul_of_one_lt_left hgpos hu1))
    refine ⟨c, ?_, ?_⟩
    · change w (algebraMap k Ω c * (g : Ω)) ≤ 1
      rw [map_mul]
      have := mul_le_mul_of_nonneg_right hc2.le (zero_le (a := w (g : Ω)))
      rwa [inv_mul_cancel₀ hgpos.ne'] at this
    · change 1 ≤ u * w (algebraMap k Ω c * (g : Ω))
      rw [map_mul]
      have := mul_le_mul_of_nonneg_right hc1.le (zero_le (a := u * w (g : Ω)))
      rw [inv_mul_cancel₀ (mul_pos hupos hgpos).ne'] at this
      calc 1 ≤ w (algebraMap k Ω c) * (u * w (g : Ω)) := this
        _ = _ := by ring
  obtain ⟨hb, d', hd1, hd2⟩ := of_isAlgClosedNontrivialCountableValued (restrict w K) d (fun l => toField (τ l)) (fun j => toField (τ₂ j)) E δ u (H ^ 4)
    (algebraMap k K a₀) hbasis (fun l => (τ l).2.2) hτE hdτ hsmall key hτ₂0 (fun j => (τ₂ j).2.2) hscale hF
  refine ⟨hb, fun i => ?_, d', hd1, hd2⟩
  calc 1 ≤ H * w (τ₂ i : Ω) := hτ₂H i
    _ ≤ H ^ 4 * w (τ₂ i : Ω) := by gcongr; exact le_self_pow₀ hH.le (by norm_num)

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ValuationTransfer
